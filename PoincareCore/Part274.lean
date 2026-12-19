/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Order.Filter.Finite
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Set.Piecewise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PoincareCore.Part271
import PoincareCore.Part272
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => PartialDiffeomorph
local notation:max "Qk" => IsCompact
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => ContMDiffAt
local notation:max "Qo" => MeasurableSpace
local notation:max "Qp" => Continuous
local notation:max "Qq" => TendstoUniformlyOn
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => IntervalIntegrable
local notation:max "Qt" => ConnectedSpace
local notation:max "Qu" => ContDiff
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => ContMDiff
local notation:max "Qx" => TangentBundle
local notation:max "Qy" => IsContinuousRiemannianBundle
local notation:max "Qz" => PreconnectedSpace
local notation:max "Ja" => UniqueDiffWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option autoImplicit true
namespace PoincareMT.Proofs.lT
export PoincareMT.LoopSpace (dxP jgq eIL)
end PoincareMT.Proofs.lT
namespace PoincareMT
alias t1R := nRb
end PoincareMT
namespace PoincareMT.Proofs.M09
export PoincareMT.xT
  (h5a bOK bWa aQr dO8 gsq h6o fd6 h4V jsl)
export PoincareMT.aaE.Variation.Geometry
  (biP bms aUn cP9 eLQ d6j ep9 jsn)
end PoincareMT.Proofs.M09
namespace PoincareMT.M04
export PoincareMT.aaH
  (isSmoothCovariantTensor_ricciEvaluation contMDiff_tensorNorm_sq awa ayW axl ayx bvt cZC caj aIf gtG jt2 eqM tangentNorm_comparison_at_of_curvature_bound)
export PoincareMT.aaH
  (aPt cGn bR2 cey)
end PoincareMT.M04
namespace PoincareMT.M40
export PoincareMT.au6.Transport
  (jtd bzU dxN dxO eID cOO)
end PoincareMT.M40
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem jud (P : oY.ac5 F circumference)
    (t : ℝ) (q : P.charts.Point) (V : Qd (𝓡 (n + 1)) q) :
    (F.metric t).cV q.1 (P.charts.split q V).1 ≤
      (P.flow.metric t).cV q V := by
  unfold RiemannianMetric.cV
  apply Real.sqrt_le_sqrt
  rw [juh]
  exact sub_le_self _ (sq_nonneg _)
theorem oth (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    oc F (fun y r => (c y r).1) t x ^ 2 =
      oc P.flow c t x ^ 2 * (1 - aoD P c t x ^ 2) := by
  let := P.charts.chartedSpace
  have hfst : Qw (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have hchain := mfderiv_comp_apply (f := fun y => c y t)
    (g := (Prod.fst : P.charts.Point → M)) x
    (hfst.mdifferentiableAt (by simp))
    ((hc.wA_regular t ht x).mdifferentiableAt (by norm_num)) (1 : ℝ)
  change jV (n := n) (fun y => (c y t).1) x = _ at hchain
  rw [← P.charts.bmo] at hchain
  change jV (n := n) (fun y => (c y t).1) x =
    (P.charts.split (c x t) (jV (n := n + 1) (fun y => c y t) x)).1 at hchain
  have hpair : (P.flow.metric t).inner (c x t)
      (jV (n := n + 1) (fun y => c y t) x) (P.charts.aWi (c x t)) =
      oc P.flow c t x * aoD P c t x := by
    have hv := (oY.aDl P.flow c hc ht x).ne'
    simp only [aoD, afv, map_smul, smul_apply, smul_eq_mul]
    field_simp
  rw [oY.cr6, hchain, juh, hpair, ← oY.cr6]
  ring
theorem ubB (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    (F.metric t).cV (c x t).1
      (jV (n := n) (fun r => (c x r).1) t) ≤ ah2 P.flow c t x := by
  let := P.charts.chartedSpace
  have hfst : Qw (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have aak : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun r => c x r) t := by
    have hj := hc.aoa.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show (x, t) ∈ univ ×ˢ Ioo a b from
        ⟨mem_univ _, ht⟩))
    exact (hj.mdifferentiableAt (by simp)).comp t
      ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have hchain := mfderiv_comp_apply (f := fun r => c x r)
    (g := (Prod.fst : P.charts.Point → M)) t
    (hfst.mdifferentiableAt (by simp)) aak (1 : ℝ)
  change jV (n := n) (fun r => (c x r).1) t = _ at hchain
  rw [← P.charts.bmo] at hchain
  change jV (n := n) (fun r => (c x r).1) t =
    (P.charts.split (c x t) (jV (n := n + 1) (fun r => c x r) t)).1 at hchain
  rw [hc.equation t ht x] at hchain
  rw [hchain]
  exact jud P t (c x t) (adK P.flow c t x)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem osC (c : ℝ → ℝ → M) (hc : aeE F c)
    {K0 K1 K2 H : ℝ} (bounds : awg F K0 K1 K2)
    {I : Set ℝ} (hI : Convex ℝ I) (hsub : I ⊆ Ioo a b)
    (kq : ∀ t ∈ I, ∀ x, abB F c t x ≤ H)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (x : ℝ) :
    Real.exp (-(K2 + H) * |t - s|) * oc F c s x ≤ oc F c t x ∧
      oc F c t x ≤ Real.exp ((K2 + H) * |t - s|) * oc F c s x := by
  apply Poincare.osX hI
    (fun r hr => oY.aDl F c hc (Ioo_subset_Icc_self (hsub hr)) x)
    (fun r hr => (oY.czh F c hc (hsub hr) x).hasDerivWithinAt) ?_ hs ht
  intro r hr
  have htime := Ioo_subset_Icc_self (hsub hr)
  have hunit := (oY.bxQ F c hc htime x).le
  have m5 : |ajm F c r x| ≤ K2 :=
    bounds.e4 r htime (c x r) _ _ hunit hunit
  have hsq := oY.bOJ F c r x
  have hcoef : |ajm F c r x + abB F c r x| ≤ K2 + H :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg hsq]; exact add_le_add m5 (kq r hr x))
  rw [abs_mul, abs_neg, abs_of_pos (oY.aDl F c hc htime x)]
  exact mul_le_mul_of_nonneg_right hcoef (oY.aPJ F c r x)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.M30
theorem mf9
    {M : Type v} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {X : ℕ → Type u} [∀ k, Qb (X k)]
    [∀ k, Qc (Qa ℝ (Fin 3)) (X k)]
    [∀ k, Qe (𝓡 3) ∞ (X k)] {ι : Type w} [Finite ι]
    (g : RiemannianMetric 3 M) (h : ∀ k, RiemannianMetric 3 (X k))
    (e : ∀ k, Qj (𝓡 3) (𝓡 3) M (X k) ∞)
    (K : Set M) (bn8 : ∀ k, K ⊆ (e k).source)
    (q : ι → M) (L : ι → Set (Qa ℝ (Fin 3)))
    (hL : ∀ i, Qk (L i))
    (htarget : ∀ i, L i ⊆ (extChartAt (𝓡 3) (q i)).target)
    (hcover : K ⊆ ⋃ i, (extChartAt (𝓡 3) (q i)).symm '' L i)
    (qO : ∀ i, Qq
      (fun k => iteratedFDeriv ℝ 0
        ((h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm)))
      (iteratedFDeriv ℝ 0 (g.c7 (extChartAt (𝓡 3) (q i)).symm))
      atTop (L i)) :
    ∀ᶠ k in atTop, ∀ z ∈ e k '' K, ∀ w : Qd (𝓡 3) z,
      g.cV ((e k).symm z) (mfderiv (𝓡 3) (𝓡 3) (e k).symm z w) ≤
        2 * (h k).cV z w := by
  let E := Qa ℝ (Fin 3)
  let : Qg (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have af9 (i : ι) : ∀ᶠ k in atTop, ∀ z ∈ L i, ∀ v : E,
      (1 / 4 : ℝ) * g.c7 (extChartAt (𝓡 3) (q i)).symm z v v ≤
        (h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm) z v v ∧
      (h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm) z v v ≤
        4 * g.c7 (extChartAt (𝓡 3) (q i)).symm z v v := by
    let c := extChartAt (𝓡 3) (q i)
    have hc (z : E) (hz : z ∈ L i) : Qn (𝓡 3) (𝓡 3) ∞ c.symm z :=
      (contMDiffOn_extChartAt_symm (q i)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3) (q i)).mem_nhds (htarget i hz))
    have hcont : Ql (g.c7 c.symm) (L i) :=
      fun z hz => (g.aii (hc z hz)).continuousAt.continuousWithinAt
    have hpos : ∀ z ∈ L i, ∀ v : E, v ≠ 0 → 0 < g.c7 c.symm z v v := by
      intro z hz v hv
      have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
        simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
          isInvertible_mfderivWithin_extChartAt_symm (htarget i hz)
      apply g.pos
      intro hzero
      apply hv
      apply hi.injective
      change (mfderiv (𝓡 3) (𝓡 3) c.symm z) v =
        (mfderiv (𝓡 3) (𝓡 3) c.symm z) 0
      rw [map_zero]
      exact hzero
    obtain ⟨alpha, aal, jG⟩ := b4G (hL i) hcont hpos
    have hcoeff : Qq
        (fun k => (h k).c7 (e k ∘ c.symm))
        (g.c7 c.symm) atTop (L i) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using!
        (ContinuousMultilinearMap.uniformContinuous_eval_const
          (0 : Fin 0 → E)).comp_tendstoUniformlyOn (qO i)
    filter_upwards [(Metric.tendstoUniformlyOn_iff
      (α := E →L[ℝ] E →L[ℝ] ℝ)).mp hcoeff ((3 / 4) * alpha) (by positivity)]
      with k hk z hz v
    have hh := ContinuousLinearMap.idX
      (g.c7 c.symm z) ((h k).c7 (e k ∘ c.symm) z)
      aal (show (0 : ℝ) < 3 by norm_num) (jG z hz)
      (by simpa only [show (3 : ℝ) / (1 + 3) = 3 / 4 by norm_num,
        dist_eq_norm, norm_sub_rev] using (hk z hz).le) v
    norm_num at hh
    exact hh
  filter_upwards [Filter.eventually_all.mpr af9] with k hk
  have hnorm : ∀ x ∈ K, ∀ v : Qd (𝓡 3) x,
      g.cV x v ≤ 2 * (h k).cV (e k x)
        (mfderiv (𝓡 3) (𝓡 3) (e k) x v) := by
    intro x hx v
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp (hcover hx)
    let c := extChartAt (𝓡 3) (q i)
    have hxc : x ∈ c.source := hzx ▸ c.map_target (htarget i hz)
    have hcx : c x = z := by rw [← hzx]; exact c.right_inv (htarget i hz)
    have hdiff := ((e k).contMDiffOn_toFun.contMDiffAt
      ((e k).open_source.mem_nhds (bn8 k hx))).mdifferentiableAt (by simp)
    have hrel := RiemannianMetric.jBb g (h k) hxc hdiff
      (fun w => by rw [hcx]; exact hk i z hz w) v
    have zQ : g.inner x v v ≤ 4 * (h k).inner (e k x)
        (mfderiv (𝓡 3) (𝓡 3) (e k) x v) (mfderiv (𝓡 3) (𝓡 3) (e k) x v) := by
      linarith [hrel.1]
    have hh := Real.sqrt_le_sqrt zQ
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
    simpa only [RiemannianMetric.cV, show Real.sqrt (4 : ℝ) = 2 by norm_num] using hh
  exact g.cGW (h k) (e k).toOpenPartialHomeomorph
    ⟨(e k).contMDiffOn_toFun.mdifferentiableOn (by simp),
      (e k).contMDiffOn_invFun.mdifferentiableOn (by simp)⟩ (bn8 k) hnorm
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
theorem yOI
    {X : Type u} [Qb X] [T3Space X]
    [Qc (Qa ℝ (Fin 3)) X]
    [Qe (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (D : aO g)
    {epsilon : ℝ} (A : amn g epsilon)
    (hepsilon : epsilon ≤ 1 / 2)
    {Q : ℝ} (hQ : 0 < Q) {x : X} (hx : x ∈ A.carrier)
    (tW : 4 < D.aF x / Q)
    (hscalar : |D.aF x / A.scale - 6| < 1) :
    A.carrier ⊆ RiemannianMetric.ball
      (M13.ado g Q hQ) x 8 := by
  let : CompactSpace A.model.carrier := isCompact_univ_iff.mp A.bSX
  let : Qt A.model.carrier := connectedSpace_iff_univ.mpr A.ctt
  have hcomplete : mC A.afY := by
    unfold mC
    infer_instance
  have m5 (z : A.model.carrier) (v : Qd (𝓡 3) z) :
      2 * A.afY.inner z v v ≤ A.aCP.e4 z v v := by
    have hconstant := A.aCP.cOk z 1
      (fun a b haa hbb hab => A.bPl z a b ⟨haa, hbb, hab⟩)
    have heq := A.aCP.eHF z 1 hconstant v v
    norm_num at heq
    exact heq.ge
  have oq (z w : A.model.carrier) :
      A.afY.edist z w ≤ ENNReal.ofReal 4 := by
    apply (A.afY.jnu A.aCP
      hcomplete (show (0 : ℝ) < 2 by norm_num) m5 z w).trans
    apply ENNReal.ofReal_le_ofReal
    exact Real.sqrt_le_iff.mpr (by norm_num)
  let r := D.aF x / Q
  have hr : 4 < r := tW
  have hrpos : 0 < r := by linarith
  have yT : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have oVk : 2 < Real.sqrt r :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have afo0 : D.aF x < 7 * A.scale := by
    have hh := (abs_lt.mp hscalar).2
    exact (div_lt_iff₀ A.iO).mp (by linarith)
  have hratio : Q / A.scale < 7 / r := by
    apply (div_lt_div_iff₀ A.iO hrpos).mpr
    have hRq : r * Q = D.aF x := div_mul_cancel₀ _ hQ.ne'
    nlinarith
  let C := 4 / Real.sqrt r
  have hC : 0 < C := div_pos (by norm_num) yT
  have cSy : C ^ 2 = 16 / r := by
    dsimp only [C]
    rw [div_pow, Real.sq_sqrt hrpos.le]
    norm_num
  let h : RiemannianMetric 3 X := M13.ado g Q hQ
  have hbound (z : A.model.carrier) (v : Qd (𝓡 3) z) :
      h.inner (A.forward z) (mfderiv (𝓡 3) (𝓡 3) A.forward z v)
        (mfderiv (𝓡 3) (𝓡 3) A.forward z v) ≤
          C ^ 2 * A.afY.inner z v v := by
    have hnonneg : 0 ≤ A.afY.inner z v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (A.afY.pos z v hv).le
    have afR := (nF.iG.vjd A z v).2
    have glS : A.scale * g.inner (A.forward z)
        (mfderiv (𝓡 3) (𝓡 3) A.forward z v)
        (mfderiv (𝓡 3) (𝓡 3) A.forward z v) ≤
          2 * A.afY.inner z v v :=
      afR.trans (mul_le_mul_of_nonneg_right (by linarith) hnonneg)
    have hh := mul_le_mul_of_nonneg_left glS (div_nonneg hQ.le A.iO.le)
    have hcancel : Q / A.scale * (A.scale * g.inner (A.forward z)
        (mfderiv (𝓡 3) (𝓡 3) A.forward z v)
        (mfderiv (𝓡 3) (𝓡 3) A.forward z v)) =
          h.inner (A.forward z) (mfderiv (𝓡 3) (𝓡 3) A.forward z v)
            (mfderiv (𝓡 3) (𝓡 3) A.forward z v) := by
      change _ = Q * _
      field_simp [A.iO.ne']
      rfl
    rw [hcancel] at hh
    apply hh.trans
    rw [cSy]
    calc
      Q / A.scale * (2 * A.afY.inner z v v) =
          (2 * (Q / A.scale)) * A.afY.inner z v v := by ring
      _ ≤ (16 / r) * A.afY.inner z v v := by
        apply mul_le_mul_of_nonneg_right _ hnonneg
        have htwo : 0 < 2 / r := div_pos (by norm_num) hrpos
        rw [show 16 / r = 2 * (7 / r) + 2 / r by ring]
        linarith
  have cQ : C * 4 < 8 := by
    dsimp only [C]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ yT).mpr
    nlinarith
  intro z hz
  change h.edist x z < ENNReal.ofReal 8
  have hd := A.afY.bSm h
    (A.aa6.of_le (by simp)) hC hbound (A.inverse x) (A.inverse z)
  rw [A.z7 hx, A.z7 hz] at hd
  apply (hd.trans (mul_le_mul' le_rfl (oq _ _))).trans_lt
  rw [← ENNReal.ofReal_mul hC.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr cQ
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
set_option maxHeartbeats 800000 in
private theorem yRF
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (N : ℕ) (hNt : ∀ k : ℕ, t ∈ Icc (-G.exhaustion.time (k + N)) 0)
    (q : G.limit.carrier.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qk K) (hKt : K ⊆ (extChartAt (𝓡 3) q).target)
    {tau : ℝ} (kB : 0 < tau) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : Qa ℝ (Fin 3),
      (1 + tau)⁻¹ * (G.limit.flow.metric t).c7
          (extChartAt (𝓡 3) q).symm x v v ≤
        (b69 S (G.subsequence (k + N)) t).c7
          (bX8 G (k + N) t (hNt k) ∘
            (extChartAt (𝓡 3) q).symm) x v v ∧
      (b69 S (G.subsequence (k + N)) t).c7
          (bX8 G (k + N) t (hNt k) ∘
            (extChartAt (𝓡 3) q).symm) x v v ≤
        (1 + tau) * (G.limit.flow.metric t).c7
          (extChartAt (𝓡 3) q).symm x v v := by
  let E := Qa ℝ (Fin 3)
  let : Qg (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) q
  let g := G.limit.flow.metric t
  let A (k : ℕ) :=
    (b69 S (G.subsequence (k + N)) t).c7
      (bX8 G (k + N) t (hNt k) ∘ c.symm)
  change ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : E,
    (1 + tau)⁻¹ * g.c7 c.symm x v v ≤ A k x v v ∧
      A k x v v ≤ (1 + tau) * g.c7 c.symm x v v
  have hc (x : E) (hx : x ∈ K) : Qn (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (hKt hx))
  have hcont : Ql (g.c7 c.symm) K :=
    fun x hx => (g.aii (hc x hx)).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 →
      0 < g.c7 c.symm x v v := by
    intro x hx v hv
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (hKt hx)
    apply g.pos
    intro hz
    apply hv
    apply hi.injective
    rw [map_zero]
    exact hz
  obtain ⟨alpha, aal, jG⟩ :=
    b4G hK hcont hpos
  have bgT : 0 < (tau / (1 + tau)) * alpha := by positivity
  have hconv := yRB G ht N hNt q hK hKt
  filter_upwards [(Metric.tendstoUniformlyOn_iff
    (α := E →L[ℝ] E →L[ℝ] ℝ)).mp hconv ((tau / (1 + tau)) * alpha) bgT]
    with k hk x hx v
  exact ContinuousLinearMap.idX
    (g.c7 c.symm x) (A k x) aal kB (jG x hx)
    (by simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le) v
theorem yRG
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (N : ℕ) (hNt : ∀ k : ℕ, t ∈ Icc (-G.exhaustion.time (k + N)) 0)
    {K : Set G.limit.carrier.carrier} (hK : IsCompact K) {tau : ℝ} (kB : 0 < tau) :
    ∀ᶠ k in atTop,
      K ⊆ (bX8 G (k + N) t (hNt k)).source ∧
      ∀ x ∈ K, ∀ v : TangentSpace (𝓡 3) x,
        let e := bX8 G (k + N) t (hNt k)
        let h := b69 S (G.subsequence (k + N)) t
        (1 + tau)⁻¹ * (G.limit.flow.metric t).inner x v v ≤
            h.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v) ∧
          h.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
            (1 + tau) * (G.limit.flow.metric t).inner x v v := by
  classical
  let : LocallyCompactSpace G.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) G.limit.carrier.carrier
  obtain ⟨s, D, hD, hcover⟩ :=
    hK.fNT (𝓡 3) isOpen_univ (subset_univ _)
  have hall := (Filter.eventually_all_finite s.finite_toSet).mpr fun q hq =>
    yRF G ht N hNt q
      (hD q hq).2.2.2.2.1 (hD q hq).2.2.2.2.2 kB
  obtain ⟨j, hj⟩ := edY G hK
  filter_upwards [hall, eventually_ge_atTop j] with k hk hjk
  have agz : K ⊆ G.exhaustion.space (k + N) :=
    fun x hx => G.exhaustion.avu (by omega) (hj hx)
  refine ⟨agz, ?_⟩
  intro x hx v
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcover hx)
  have hxD : x ∈ D q := interior_subset hxq
  have ax7 := ((hD q hq).2.2.2.1 hxD).1
  apply RiemannianMetric.jBb
    (G.limit.flow.metric t) (b69 S (G.subsequence (k + N)) t)
    ax7
    ((dGb G (k + N) t (hNt k) (agz hx)).mdifferentiableAt
      (by simp)) _ v
  exact hk q hq _ (mem_image_of_mem _ hxD)
theorem iDz
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (N : ℕ) (hNt : ∀ k : ℕ, t ∈ Icc (-G.exhaustion.time (k + N)) 0)
    {K : Set G.limit.carrier.carrier} (hK : IsCompact K) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ k in atTop,
      K ⊆ (bX8 G (k + N) t (hNt k)).source ∧
      ∀ x ∈ K, ∀ v : TangentSpace (𝓡 3) x,
        let e := bX8 G (k + N) t (hNt k)
        let h := b69 S (G.subsequence (k + N)) t
        h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
            C * (G.limit.flow.metric t).cV x v ∧
          (G.limit.flow.metric t).cV x v ≤
            C * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) := by
  have hCp : 0 < C := zero_lt_one.trans hC
  have kB : 0 < C ^ 2 - 1 := by nlinarith
  filter_upwards [yRG G ht N hNt hK kB] with k hk
  refine ⟨hk.1, ?_⟩
  intro x hx v
  have h := hk.2 x hx v
  dsimp only at h ⊢
  rw [show 1 + (C ^ 2 - 1) = C ^ 2 by ring] at h
  have hlo := mul_le_mul_of_nonneg_left h.1 (sq_nonneg C)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hCp.ne'), one_mul] at hlo
  constructor
  · simpa only [RiemannianMetric.cV, Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hCp.le] using Real.sqrt_le_sqrt h.2
  · simpa only [RiemannianMetric.cV, Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hCp.le] using Real.sqrt_le_sqrt hlo
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M30
open aaI
set_option maxHeartbeats 800000 in
theorem p9Q
    {ι A : Type*} {n : ℕ} {l : Filter ι}
    {f : ι → A → Qa ℝ (Fin n) → aaT n}
    {g : A → Qa ℝ (Fin n) → aaT n}
    {K : Set (A × Qa ℝ (Fin n))}
    (h : ∀ m ≤ 2, Qq
      (fun k p => iteratedFDeriv ℝ m (f k p.1) p.2)
      (fun p => iteratedFDeriv ℝ m (g p.1) p.2) l K) :
    Qq
      (fun k p => aax (f k p.1) p.2)
      (fun p => aax (g p.1) p.2) l K := by
  let E := Qa ℝ (Fin n)
  have hshift {F : Type} [Qg F] [Qh ℝ F]
      {a : ι → A → E → F} {a0 : A → E → F} {m : ℕ}
      (ha : Qq (fun k p => iteratedFDeriv ℝ (m + 1) (a k p.1) p.2)
        (fun p => iteratedFDeriv ℝ (m + 1) (a0 p.1) p.2) l K) :
      Qq (fun k p => iteratedFDeriv ℝ m (fderiv ℝ (a k p.1)) p.2)
        (fun p => iteratedFDeriv ℝ m (fderiv ℝ (a0 p.1)) p.2) l K := by
    have heq (q : E → F) (x : E) : continuousMultilinearCurryRightEquiv' ℝ m E F
        (iteratedFDeriv ℝ (m + 1) q x) = iteratedFDeriv ℝ m (fderiv ℝ q) x := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have H := (continuousMultilinearCurryRightEquiv' ℝ m E F).isometry.uniformContinuous
      |>.comp_tendstoUniformlyOn ha
    simpa only [Function.comp_def, heq] using H
  have h0 := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → E)).comp_tendstoUniformlyOn (h 0 (by omega))
  have hd1 := hshift (a := f) (a0 := g) (m := 0) (h 1 (by omega))
  have hd2 := hshift (a := f) (a0 := g) (m := 1) (h 2 (by omega))
  have hdd := hshift (a := fun k t => fderiv ℝ (f k t))
    (a0 := fun t => fderiv ℝ (g t)) (m := 0) hd2
  have h1 := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → E)).comp_tendstoUniformlyOn hd1
  have h2 := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → E)).comp_tendstoUniformlyOn hdd
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0 delta hdelta,
    Metric.tendstoUniformlyOn_iff.mp h1 delta hdelta,
    Metric.tendstoUniformlyOn_iff.mp h2 delta hdelta] with k hk0 hk1 hk2
  intro p hp
  exact max_lt (hk0 p hp) (max_lt (hk1 p hp) (hk2 p hp))
theorem yRt
    {ι X : Type*} [Qb X] {l : Filter ι}
    {A : ι → X → afh 3} {A0 : X → afh 3} {K : Set X}
    (hK : Qk K) (afe : Ql A0 K)
    (bEO : ∀ x ∈ K, (A0 x).1.IsInvertible)
    (qO : Qq A A0 l K) :
    Qq (fun k x => nF.ca7 (A k x))
      (fun x => nF.ca7 (A0 x)) l K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  obtain ⟨eta, jh, aYI⟩ := nF.oSE
    (hK.image_of_continuousOn afe)
    (by rintro _ ⟨x, hx, rfl⟩; exact bEO x hx) hdelta
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp qO eta jh] with k hk
  intro x hx
  simpa only [Real.dist_eq, abs_sub_comm] using
    aYI (A0 x) (mem_image_of_mem _ hx) (A k x)
      (by simpa only [dist_comm] using hk x hx)
end PoincareMT.M30
end
section
universe uI uM mfy mfz mfA mfB mfC
namespace PoincareMT.M30
theorem j0F : deh.{uI, uM} :=
  @bY.oPj
theorem j0G : cTX.{uM} :=
  @bY.oPk
theorem j0H :
    c3z.{mfy, mfz, mfA, mfB, mfC} :=
  @TendstoUniformlyOn.bPq
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem yTw
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {ε t : ℝ}
    (hε : 0 < ε) (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    am2 F c t (abB F c t) x =
      2 * (ab4 F c t (ati F c ε t) x) ^ 2 +
      2 * ati F c ε t x *
        am2 F c t (ati F c ε t) x := by
  let h := ati F c ε t
  have hh : Qu ℝ ∞ h :=
    (dPa F c hε (cG9 F c hc)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hv : Qu ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hL : Qu ℝ ∞ (ab4 F c t h) :=
    (hv.inv (fun y => (aDl F c hc (Set.Ioo_subset_Icc_self ht) y).ne')).mul
      (contDiff_infty_iff_deriv.mp hh).2
  have hq (y : ℝ) : Qr (abB F c t)
      (2 * h y * deriv h y) y := by
    have hd := (((hh.differentiable (by simp)) y).hasDerivAt.pow 2).sub_const (ε ^ 2)
    convert! hd using 1
    · funext z
      change abB F c t z =
        ati F c ε t z ^ 2 - ε ^ 2
      rw [mg9 F c ε t z]
      ring
    · ring
  have afn : ab4 F c t (abB F c t) =
      fun y => 2 * h y * ab4 F c t h y := by
    funext y
    dsimp only [ab4]
    rw [(hq y).deriv]
    ring
  have hd : deriv (fun y => 2 * h y * ab4 F c t h y) x =
      2 * deriv h x * ab4 F c t h x +
        2 * h x * deriv (ab4 F c t h) x :=
    ((((hh.differentiable (by simp)) x).hasDerivAt.const_mul 2).mul
      ((hL.differentiable (by simp)) x).hasDerivAt).deriv
  unfold am2
  rw [afn]
  change (oc F c t x)⁻¹ *
      deriv (fun y => 2 * h y * ab4 F c t h y) x =
    2 * (ab4 F c t h x) ^ 2 +
      2 * h x * ((oc F c t x)⁻¹ * deriv (ab4 F c t h) x)
  rw [hd]
  dsimp only [ab4]
  ring
theorem k1z [T2Space M]
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    deriv (fun s => ati F c ε s x) t ≤
      am2 F c t (ati F c ε t) x +
        (ah2 F c t x) ^ 3 +
        aAS K0 K1 K2 * (ati F c ε t x + 1) := by
  let h := ati F c ε t x
  let k := ah2 F c t x
  let q := abB F c t x
  have hh : 0 < h := d5I F c hε t x
  have hk : 0 ≤ k := bIe F c t x
  have hkq : k ^ 2 = q := bLo F c t x
  have hkh : k ≤ h := fIA F c ε t x
  have hsq : h ^ 2 = q + ε ^ 2 := mg9 F c ε t x
  have yTx : q ^ 2 ≤ h * k ^ 3 := by
    calc
      q ^ 2 = k ^ 4 := by rw [← hkq]; ring
      _ ≤ h * k ^ 3 := by
        convert! mul_le_mul_of_nonneg_right hkh (pow_nonneg hk 3) using 1
        ring
  have hsum : q + k ≤ h * (h + 1) := by
    nlinarith only [hkh, hsq, sq_nonneg ε]
  have hC : 0 ≤ aPK K0 K1 K2 := by
    dsimp only [aPK]
    positivity
  have yJ := mul_le_mul_of_nonneg_left hsum hC
  have oR := iDN F c hc hε ht x
  have hbound := epX F c hc h0 h1 h2 af6 ht x
  rw [(epZ F c hc ht x).deriv,
    yTw F c hc hε ht x] at hbound
  rw [(k1y F c hε
    (epZ F c hc ht x)).deriv]
  apply (div_le_iff₀ (mul_pos (by norm_num) hh)).mpr
  dsimp only [aAS]
  nlinarith only [hbound, oR, yTx, yJ]
end PoincareMT.oY
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.Proofs.nF.bvM
variable {ι E F G : Type*}
  [Qg E] [Qh ℝ E]
  [Qg F] [Qh ℝ F]
  [Qg G] [Qh ℝ G]
theorem oRS (n : ℕ) (stage : ι → ℕ)
    {f : ι → E → F} {A : ι → F → F →L[ℝ] F →L[ℝ] G} {x : ι → E}
    (hf : akd n (fun i => fderiv ℝ (f i)) x)
    (hcf : ∀ i, ContDiffAt ℝ ∞ (f i) (x i))
    (hcA : ∀ i, ContDiffAt ℝ ∞ (A i) (f i (x i)))
    (hA : ∀ delta : ℝ, 0 < delta → ∃ K : ℕ, ∀ i, K ≤ stage i →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (A i) (f i (x i))‖ ≤ delta) :
    ∀ rho : ℝ, 0 < rho → ∃ K : ℕ, ∀ i, K ≤ stage i → ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (fun y => (A i (f i y)).bilinearComp
        (fderiv ℝ (f i) y) (fderiv ℝ (f i) y)) (x i)‖ ≤ rho := by
  classical
  have hpos (l : ℕ) : 0 < (1 / ((l : ℝ) + 1) : ℝ) := by positivity
  choose K hK using fun l : ℕ => hA (1 / ((l : ℝ) + 1)) (hpos l)
  let J := {p : ℕ × ι // K p.1 ≤ stage p.2}
  let error : J → ℝ := fun p => 1 / ((p.1.1 : ℝ) + 1)
  have hfj : akd n
      (fun p : J => fderiv ℝ (f p.1.2)) (fun p => x p.1.2) := by
    intro m hm
    obtain ⟨C, hC⟩ := hf m hm
    exact ⟨C, fun p => hC p.1.2⟩
  obtain ⟨C, _, hC⟩ := vdQ n
    (f := fun p : J => f p.1.2) (A := fun p : J => A p.1.2)
    (x := fun p : J => x p.1.2) (error := error)
    (fun p => hpos p.1.1) hfj (fun p => hcf p.1.2) (fun p => hcA p.1.2)
    (fun m hm p => hK p.1.1 p.1.2 p.2 m hm)
  intro rho jD
  obtain ⟨l, hl⟩ := exists_nat_gt (C / rho)
  have cQ : C * (1 / ((l : ℝ) + 1)) ≤ rho := by
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < (l : ℝ) + 1)]
    have h := (div_lt_iff₀ jD).mp hl
    nlinarith
  refine ⟨K l, fun i hi m hm => ?_⟩
  exact (hC m hm (⟨(l, i), hi⟩ : J)).trans cQ
end PoincareMT.Proofs.nF.bvM
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.nF.Comparison
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qz M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oR2
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : D.ahW)
    (p : M) {β : ℝ → M} {a b : ℝ}
    (hβ : g.og β (Icc a b))
    (oM : ∀ t ∈ Icc a b,
      g.cV (β t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β t 1) = 1)
    (hjoin : ∀ t ∈ Ioo a b, ∃ γ : ℝ → M,
      g.og γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = β t ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ u) = ENNReal.ofReal
          (|s - u| * (g.edist p (β t)).toReal)) :
    ConcaveOn ℝ (Icc a b)
      (fun t => (g.edist p (β t)).toReal ^ 2 - t ^ 2) := by
  have hcont : Ql (fun t => (g.edist p (β t)).toReal ^ 2) (Icc a b) :=
    ((g.aSv p).comp_continuousOn hβ.contMDiffOn.continuousOn).pow 2
  suffices h : ConcaveOn ℝ (Icc a b)
      (fun t => (g.edist p (β t)).toReal ^ 2 - 1 * t ^ 2) by
    simpa only [one_mul] using h
  apply Poincare.Analysis.g7S hcont
  intro t ht epsilon hepsilon
  have aTf : t ∈ Icc a b := Ioo_subset_Icc_self ht
  let B : ℝ → M := fun s => β (s + t)
  have hB : g.og B {0} := by
    intro s hs
    have hs0 : s = 0 := hs
    subst s
    exact hβ.comp_add t 0 (by
      change 0 + t ∈ Icc a b
      simpa only [zero_add] using aTf)
  have hBv :
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) B 0 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β t 1 := by
    have hshift : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + t) 0 =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_id (0 : ℝ)).add_const t).fderiv
    have hβd := (hβ.contMDiffAt aTf).mdifferentiableAt (by simp)
    have vei : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun s : ℝ => s + t) 0 := by
      exact ((hasDerivAt_id (0 : ℝ)).add_const t).differentiableAt.mdifferentiableAt
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
      (I'' := 𝓡 n) 0 (by simpa only [zero_add] using hβd) vei
    have hv := congrArg (fun L => L (1 : ℝ)) hcomp
    rw [hshift] at hv
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) B 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) 1 =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β (0 + t) : ℝ →L[ℝ] Qa ℝ (Fin n)) 1 at hv
    exact hv.trans (congrArg (fun u : ℝ =>
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β u 1))
      (zero_add t))
  obtain ⟨γ, hγ, hγ0, hγ1, ahG⟩ := hjoin t ht
  obtain ⟨H, hH, hH0, arJ, kJ⟩ :=
    vd5 g D
      ENNReal.toReal_nonneg hγ hγ0 (by simpa only [B, zero_add] using hγ1)
      ahG hB (fun u _ => hsec (γ u))
  have hnorm : g.inner (β t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β t 1) = 1 :=
    Real.sqrt_eq_one.mp (oM t aTf)
  have hbound : deriv (deriv H) 0 ≤ 2 := by
    have hpair : g.inner (B 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) B 0 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) B 0 1) = 1 := by
      change g.inner (β (0 + t))
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) B 0 1)
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) B 0 1) = 1
      rw [zero_add, hBv]
      exact hnorm
    simpa only [hpair, mul_one] using kJ
  refine ⟨fun s => H (s - t), ?_, ?_, ?_, ?_⟩
  · have hHt : ContDiffAt ℝ 2 H (t - t) := by simpa only [sub_self] using hH
    have hsub : ContDiffAt ℝ 2 (fun s : ℝ => s - t) t :=
      contDiffAt_id.sub contDiffAt_const
    exact ContDiffAt.comp (f := fun s : ℝ => s - t) t hHt hsub
  · simpa only [sub_self] using hH0
  · have hshift : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 (0 : ℝ)) := by
      have hc : ContinuousAt (fun s : ℝ => s - t) t :=
        continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using hc.tendsto
    filter_upwards [hshift.eventually arJ] with s hs
    simpa only [B, sub_add_cancel] using hs.2
  · have fO : deriv (fun s => H (s - t)) = fun s => deriv H (s - t) :=
      funext fun s => deriv_comp_sub_const H t s
    rw [fO, deriv_comp_sub_const, sub_self]
    linarith
theorem vej
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : D.ahW)
    {γ μ : ℝ → M} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hγ : g.og γ (Icc 0 A))
    (hμ : g.og μ (Icc 0 B))
    (bRT : ∀ t ∈ Icc 0 A,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1)
    (vek : ∀ t ∈ Icc 0 B,
      g.cV (μ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) μ t 1) = 1)
    (hbase : γ 0 = μ 0)
    (c7q : ∀ s ∈ Icc 0 A, g.edist (γ 0) (γ s) = ENNReal.ofReal s)
    (vel : ∀ t ∈ Icc 0 B, g.edist (μ 0) (μ t) = ENNReal.ofReal t)
    (hjoin : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, ∃ η : ℝ → M,
      g.og η (Icc 0 1) ∧ η 0 = γ s ∧ η 1 = μ t ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        g.edist (η u) (η v) = ENNReal.ofReal
          (|u - v| * (g.edist (γ s) (μ t)).toReal)) :
    ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      (g.edist (γ s) (μ t)).toReal ^ 2 ≥ s ^ 2 + t ^ 2 -
        2 * s * t * ((A ^ 2 + B ^ 2 -
          (g.edist (γ A) (μ B)).toReal ^ 2) / (2 * A * B)) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcomm (p q : M) : g.edist p q = g.edist q p := Manifold.riemannianEDist_comm
  apply RiemannianMetric.ocp hA hB
  · intro t ht
    have ano : ∀ s ∈ Ioo (0 : ℝ) A, ∃ η : ℝ → M,
        g.og η (Icc 0 1) ∧ η 0 = μ t ∧ η 1 = γ s ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
          g.edist (η u) (η v) = ENNReal.ofReal
            (|u - v| * (g.edist (μ t) (γ s)).toReal) := by
      intro s hs
      obtain ⟨η, hη, hη0, hη1, hd⟩ := hjoin s (Ioo_subset_Icc_self hs) t ht
      refine ⟨fun u => η (1 - u), ?_, by simpa using hη1,
        by simpa using hη0, ?_⟩
      · intro u hu
        simpa only [neg_one_mul, neg_add_eq_sub] using
          hη.bip (-1) 1 u ⟨by linarith [hu.2], by linarith [hu.1]⟩
      · intro u hu v hv
        rw [hd _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
          _ ⟨by linarith [hv.2], by linarith [hv.1]⟩, hcomm (μ t) (γ s)]
        congr 2
        rw [show 1 - u - (1 - v) = -(u - v) by ring, abs_neg]
    have hc := oR2 g D hsec
      (μ t) hγ bRT ano
    simpa only [hcomm (μ t)] using hc
  · intro s hs
    exact oR2 g D hsec
      (γ s) hμ vek (fun t ht => hjoin s hs t (Ioo_subset_Icc_self ht))
  · intro s hs
    rw [← hbase, hcomm (γ s), c7q s hs, ENNReal.toReal_ofReal hs.1]
  · intro t ht
    rw [hbase, vel t ht, ENNReal.toReal_ofReal ht.1]
end PoincareMT.nF.Comparison
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.nF
variable {X : Type u} [MetricSpace X]
  {E : UniformSpace.Completion X} {alpha : ℝ}
  [PseudoMetricSpace (au1 E alpha)]
def bAw {a b : ℝ} (P : au1 E alpha)
    (s : Icc a b) :
    b1g (UniformSpace.Completion (au1 E alpha)) a b :=
  ((P : UniformSpace.Completion (au1 E alpha)), s)
section Annulus
variable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
  (adp : ∀ x y z : UniformSpace.Completion (au1 E alpha),
    ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      aYZ r t (dist x z) ≤
        aYZ r s (dist x y) + aYZ s t (dist y z))
theorem oPM
    (P Q : au1 E alpha) (s t : Icc a b) :
    letI := caZ ha hab adp
    dist (bAw P s) (bAw Q t) =
      aYZ s t (dist P Q) := by
  let := caZ ha hab adp
  rw [u9w ha hab adp]
  simp only [bAw, UniformSpace.Completion.dist_eq]
theorem ll4
    (j4 : ∀ P Q : au1 E alpha,
      ∀ s ∈ Ioo (0 : ℝ) P.length, ∀ t ∈ Ioo (0 : ℝ) Q.length,
        bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ dist P Q ^ 2)
    (P Q : au1 E alpha) (s t : Icc a b) {h : ℝ}
    (hh : 0 < h) (hP : h * (s : ℝ) ≤ P.length)
    (hQ : h * (t : ℝ) ≤ Q.length) :
    letI := caZ ha hab adp
    dist (P.point (h * s)) (Q.point (h * t)) / h ≤
      dist (bAw P s) (bAw Q t) := by
  let := caZ ha hab adp
  have hs : h * (s : ℝ) ∈ Ioc (0 : ℝ) P.length :=
    ⟨mul_pos hh (ha.trans_le s.property.1), hP⟩
  have ht : h * (t : ℝ) ∈ Ioc (0 : ℝ) Q.length :=
    ⟨mul_pos hh (ha.trans_le t.property.1), hQ⟩
  have hb := P.oPN Q (j4 P Q)
    (h * s) hs (h * t) ht
  rw [u9x h hh.le] at hb
  rw [oPM ha hab adp]
  exact (div_le_iff₀ hh).mpr (by simpa only [mul_comm] using hb)
theorem u9y
    [CompactSpace (UniformSpace.Completion (au1 E alpha))]
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    letI := caZ ha hab adp
    ∃ F : Finset (au1 E alpha × Icc a b),
      ∀ z : b1g (UniformSpace.Completion (au1 E alpha)) a b,
        ∃ i ∈ F, dist z (bAw i.1 i.2) < epsilon := by
  classical
  let := caZ ha hab adp
  let : CompactSpace (b1g
      (UniformSpace.Completion (au1 E alpha)) a b) := oPH
  have hdense : DenseRange (fun i : au1 E alpha × Icc a b =>
      bAw i.1 i.2) := by
    change DenseRange (Prod.map
      ((↑) : au1 E alpha →
        UniformSpace.Completion (au1 E alpha)) (id : Icc a b → Icc a b))
    exact UniformSpace.Completion.denseRange_coe.prodMap denseRange_id
  let O (i : au1 E alpha × Icc a b) :=
    Metric.ball (bAw i.1 i.2) epsilon
  have hcover : (univ : Set (b1g
      (UniformSpace.Completion (au1 E alpha)) a b)) ⊆ ⋃ i, O i := by
    intro z _hz
    obtain ⟨i, hi⟩ := hdense.exists_dist_lt z hepsilon
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨F, fun z => ?_⟩
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  exact ⟨i, hi, hzi⟩
theorem u9z
    [CompactSpace (UniformSpace.Completion (au1 E alpha))]
    (j4 : ∀ P Q : au1 E alpha,
      ∀ s ∈ Ioo (0 : ℝ) P.length, ∀ t ∈ Ioo (0 : ℝ) Q.length,
        bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ dist P Q ^ 2)
    (abK : ∀ P Q : au1 E alpha, ∀ r s : ℝ, 0 < r → 0 < s → Tendsto
      (fun h : ℝ => dist (P.point (h * r)) (Q.point (h * s)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (aYZ r s (dist P Q)))) :
    letI := caZ ha hab adp
    ∀ eta : ℝ, 0 < eta → ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ P Q : au1 E alpha, ∀ s t : Icc a b,
        h * (s : ℝ) ≤ P.length → h * (t : ℝ) ≤ Q.length →
        0 ≤ dist (bAw P s) (bAw Q t) -
          dist (P.point (h * s)) (Q.point (h * t)) / h ∧
        dist (bAw P s) (bAw Q t) -
          dist (P.point (h * s)) (Q.point (h * t)) / h < eta := by
  classical
  let := caZ ha hab adp
  intro eta jh
  let epsilon := eta / 8
  have hepsilon : 0 < epsilon := div_pos jh (by norm_num)
  obtain ⟨F, hF⟩ := u9y
    ha hab adp epsilon hepsilon
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_id
  have uj : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i ∈ F, h * b < i.1.length := by
    apply F.eventually_all.mpr
    intro i _hi
    have hmul : Tendsto (fun h : ℝ => h * b)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hid.mul_const b
    exact hmul.eventually (Iio_mem_nhds i.1.length_pos)
  have aqI : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i ∈ F, ∀ j ∈ F,
        dist (bAw i.1 i.2) (bAw j.1 j.2) <
          dist (i.1.point (h * i.2)) (j.1.point (h * j.2)) / h + epsilon := by
    apply F.eventually_all.mpr
    intro i _hi
    apply F.eventually_all.mpr
    intro j _hj
    have hij : Tendsto
        (fun h : ℝ => dist (i.1.point (h * i.2)) (j.1.point (h * j.2)) / h)
        (𝓝[>] (0 : ℝ))
        (𝓝 (dist (bAw i.1 i.2)
          (bAw j.1 j.2))) := by
      rw [oPM ha hab adp]
      exact abK i.1 j.1 i.2 j.2
        (ha.trans_le i.2.property.1) (ha.trans_le j.2.property.1)
    filter_upwards [hij.eventually (Ioi_mem_nhds
      (show dist (bAw i.1 i.2)
          (bAw j.1 j.2) - epsilon <
        dist (bAw i.1 i.2)
          (bAw j.1 j.2) by linarith only [hepsilon]))] with h hh
    linarith only [hh]
  filter_upwards [self_mem_nhdsWithin, uj, aqI] with h hh uj aqI
  have bxO : 0 < h := hh
  intro P Q s t hP hQ
  have yI := ll4
    ha hab adp j4 P Q s t bxO hP hQ
  refine ⟨sub_nonneg.mpr yI, ?_⟩
  obtain ⟨i, hi, hPi⟩ := hF (bAw P s)
  obtain ⟨j, hj, hQj⟩ := hF (bAw Q t)
  have u9A : h * (i.2 : ℝ) ≤ i.1.length :=
    (mul_le_mul_of_nonneg_left i.2.property.2 bxO.le).trans (uj i hi).le
  have u9B : h * (j.2 : ℝ) ≤ j.1.length :=
    (mul_le_mul_of_nonneg_left j.2.property.2 bxO.le).trans (uj j hj).le
  have u9C : dist (P.point (h * s)) (i.1.point (h * i.2)) / h < epsilon :=
    (ll4 ha hab adp j4
      P i.1 s i.2 bxO hP u9A).trans_lt hPi
  have u9D : dist (Q.point (h * t)) (j.1.point (h * j.2)) / h < epsilon :=
    (ll4 ha hab adp j4
      Q j.1 t j.2 bxO hQ u9B).trans_lt hQj
  have u9E : dist (i.1.point (h * i.2)) (P.point (h * s)) / h < epsilon := by
    simpa only [dist_comm] using u9C
  have hjQ : dist (bAw j.1 j.2)
      (bAw Q t) < epsilon := by
    simpa only [dist_comm] using hQj
  have ll5 :
      dist (i.1.point (h * i.2)) (j.1.point (h * j.2)) / h ≤
        dist (i.1.point (h * i.2)) (P.point (h * s)) / h +
        dist (P.point (h * s)) (Q.point (h * t)) / h +
        dist (Q.point (h * t)) (j.1.point (h * j.2)) / h := by
    simpa only [add_div] using div_le_div_of_nonneg_right
      (dist_triangle4 (i.1.point (h * i.2)) (P.point (h * s))
        (Q.point (h * t)) (j.1.point (h * j.2))) bxO.le
  have u9F := dist_triangle4 (bAw P s)
    (bAw i.1 i.2) (bAw j.1 j.2)
    (bAw Q t)
  have nT := aqI i hi j hj
  have yJ :
      dist (bAw P s) (bAw Q t) -
        dist (P.point (h * s)) (Q.point (h * t)) / h < 5 * epsilon := by
    linarith only [u9F, hPi, hjQ, nT,
      ll5, u9E, u9D]
  dsimp only [epsilon] at yJ
  linarith only [yJ, jh]
end Annulus
end PoincareMT.nF
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem u9W
    (g : RiemannianMetric n M) (f : M → ℝ) {L : ℝ≥0}
    (hf : ∀ x y, EDist.edist (f x) (f y) ≤ (L : ℝ≥0∞) * g.edist x y) :
    ∀ p : M, ∃ V ∈ 𝓝 (extChartAt (𝓡 n) p p), ∃ C : ℝ≥0,
      LipschitzOnWith C (f ∘ (extChartAt (𝓡 n) p).symm) V := by
  intro p
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let c := extChartAt (𝓡 n) p
  obtain ⟨C, _, hC⟩ :=
    eventually_enorm_mfderivWithin_symm_extChartAt_lt (𝓡 n) p
  have hC' : ∀ᶠ z in 𝓝 (c p), ‖mfderiv (𝓡 n) (𝓡 n) c.symm z‖ₑ < C := by
    simpa only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ,
      mfderivWithin_univ] using hC
  have ht : c.target ∈ 𝓝 (c p) :=
    (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hC')
  refine ⟨Metric.ball (c p) r, Metric.ball_mem_nhds _ hr, L * C, ?_⟩
  intro x hx y hy
  have hsmooth (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball (c p) r) :
      Qn (𝓡 n) (𝓡 n) 1 c.symm z := by
    simpa only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ] using
      contMDiffWithinAt_extChartAt_symm_range (I := 𝓡 n) (n := 1) p (hball hz).1
  have hbound (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball (c p) r) :
      ‖mfderiv (𝓡 n) (𝓡 n) c.symm z‖ₑ ≤ (C : ℝ≥0∞) :=
    (hball hz).2.le
  have hd := Poincare.dNp
    (convex_ball (c p) r) hsmooth hbound hx hy
  change g.edist (c.symm x) (c.symm y) ≤ (C : ℝ≥0∞) * EDist.edist x y at hd
  calc
    EDist.edist (f (c.symm x)) (f (c.symm y)) ≤
        (L : ℝ≥0∞) * g.edist (c.symm x) (c.symm y) := hf _ _
    _ ≤ (L : ℝ≥0∞) * ((C : ℝ≥0∞) * EDist.edist x y) := mul_le_mul' le_rfl hd
    _ = ((L * C : ℝ≥0) : ℝ≥0∞) * EDist.edist x y := by
      rw [ENNReal.coe_mul, mul_assoc]
end PoincareMT.RiemannianMetric
namespace PoincareMT.nF.oPW
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem u9X
    {g : RiemannianMetric n M} {γ : ℝ → M} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (hγ : g.og γ (Ioo (-epsilon) (1 + epsilon)))
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) :
    g.cV (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) =
      (g.edist (γ 0) (γ 1)).toReal := by
  have h0 : (0 : ℝ) ∈ Ioo (-epsilon) (1 + epsilon) := by
    constructor <;> linarith
  have hv := (hγ.aQV h0 (γ 0) (mem_extChartAt_source _)).1
  have hh := hγ.bxn hepsilon rfl hv hmin
  have oM := hγ.bVJ h0 rfl hv
  have hh' := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_ofReal (show 0 ≤ g.cV (γ 0)
    (deriv (fun u => extChartAt (𝓡 n) (γ 0) (γ u)) 0) from Real.sqrt_nonneg _)] at hh'
  simp only [RiemannianMetric.bHH] at oM
  exact oM.trans hh'
omit [T2Space M] in
private theorem u9Y {g : RiemannianMetric n M} {γ : ℝ → M}
    {a b : ℝ} (ha : 0 ≤ a)
    (hγ : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ b) :
    g.cV (γ (a * 0 + b))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => γ (a * t + b)) 0 1) =
      a * g.cV (γ b) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ b 1) := by
  have hp : Qr (fun t : ℝ => a * t + b) a 0 := by
    simpa only [mul_one, id_eq] using!
      ((hasDerivAt_id (0 : ℝ)).const_mul a).add_const b
  have hγ' : Qi 𝓘(ℝ, ℝ) (𝓡 n) γ (a * 0 + b) := by
    simpa only [mul_zero, zero_add] using hγ.mdifferentiableAt one_ne_zero
  have hd := congrArg (fun A => A (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 n) 0
      hγ' hp.differentiableAt.mdifferentiableAt)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => γ (a * t + b)) 0 1 =
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (a * 0 + b)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => a * t + b) 0 1) at hd
  have hp' : fderiv ℝ (fun t : ℝ => a * t + b) 0 1 = a := by
    rw [fderiv_eq_smul_deriv, one_smul, hp.deriv]
  erw [mfderiv_eq_fderiv, hp'] at hd
  have abx := hd.trans (by simpa only [smul_eq_mul, mul_one] using
    (mfderiv                𝓘(ℝ, ℝ) (𝓡 n) γ (a * 0 + b)).map_smul a (1 : ℝ))
  rw [abx]
  simp only [RiemannianMetric.cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  exact congrArg (fun t : ℝ =>
    a * g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))
    (by ring : a * 0 + b = b)
private theorem u9Z
    {X : Type*} [MetricSpace X] (g : RiemannianMetric n M)
    (j : M → X) (phi : X → ℝ)
    (hlocal : ∀ p : M, ∃ N : Set M, IsOpen N ∧ p ∈ N ∧
      ∀ x ∈ N, ∀ y ∈ N, edist (j x) (j y) = g.edist x y)
    (be4 : ∀ x z y : M, ∀ᶠ a : ℝ in 𝓝 1, ∃ w : X,
      dist (j x) w ^ 2 = 2 * a ^ 2 * phi (j z) + 2 * phi (j x) -
        a * (2 * phi (j z) + 2 * phi (j x) - dist (j x) (j z) ^ 2) ∧
      dist (j y) w ^ 2 = 2 * a ^ 2 * phi (j z) + 2 * phi (j y) -
        a * (2 * phi (j z) + 2 * phi (j y) - dist (j y) (j z) ^ 2)) :
    ∀ (γ : ℝ → M) (epsilon : ℝ), 0 < epsilon →
      g.og γ (Ioo (-epsilon) (1 + epsilon)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        phi (j (γ t)) = (1 - t) * phi (j (γ 0)) + t * phi (j (γ 1)) -
          t * (1 - t) * g.cV (γ 0)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ^ 2 / 2 := by
  intro γ epsilon hepsilon hγ
  let J := Ioo (-epsilon) (1 + epsilon)
  have hI : Icc (0 : ℝ) 1 ⊆ J := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  rw [hC 0 (hI (by simp))]
  apply Poincare.air.alU.oPX
    isOpen_Ioo (convex_Ioo _ _).isPreconnected hI
  intro t₀ ht₀
  obtain ⟨N, hN, hpN, d7⟩ := hlocal (γ t₀)
  let J₀ := J ∩ γ ⁻¹' N
  have hJ₀ : IsOpen J₀ :=
    hγ.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_Ioo hN
  have ht₀' : t₀ ∈ J₀ := ⟨ht₀, hpN⟩
  have hγ₀ : g.og γ J₀ := fun t ht => hγ t ht.1
  obtain ⟨δ, hδ, hsub, hη, bRU⟩ :=
    hγ₀.iaW hJ₀ ht₀'
  let a := 2 * δ
  let b := t₀ - δ
  let η := fun t => γ (a * t + b)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b ∈ J := (hsub ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩).1
  have hηN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : η t ∈ N := by
    have ht' : a * t + b ∈ Ioo (t₀ - 3 * δ) (t₀ + 3 * δ) := by
      dsimp [a, b]
      constructor <;> nlinarith [ht.1, ht.2]
    exact (hsub ht').2
  have oM : g.cV (η 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 0 1) = a * C :=
    (u9Y ha.le (hγ.contMDiffAt hb)).trans (congrArg (a * ·) (hC b hb))
  have hη' : g.og η (Ioo (-1 : ℝ) (1 + 1)) := by
    simpa only [one_add_one_eq_two] using hη
  have azo : dist (j (η 0)) (j (η 1)) = a * C := by
    rw [dist_edist, d7 (η 0) (hηN 0 (by simp)) (η 1) (hηN 1 (by simp))]
    exact (u9X (by norm_num) hη' bRU).symm.trans oM
  have aqI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (j (η s)) (j (η t)) = |s - t| * dist (j (η 0)) (j (η 1)) := by
    have he := (d7 (η s) (hηN s hs) (η t) (hηN t ht)).trans (bRU s hs t ht)
    rw [← d7 (η 0) (hηN 0 (by simp)) (η 1) (hηN 1 (by simp))] at he
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg (s - t)),
      ← dist_edist] using congrArg ENNReal.toReal he
  have oA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      phi (j (η t)) = (1 - t) * phi (j (η 0)) + t * phi (j (η 1)) -
        t * (1 - t) * (a * C) ^ 2 / 2 := by
    have h := Poincare.air.alU.oPY
      phi (j (η 0)) (j (η t)) (j (η 1)) ht
      (by simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using aqI 0 (by simp) t ht)
      (by simpa only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using
        aqI t ht 1 (by simp))
      (fun _ _ => be4 (η 0) (η t) (η 1))
    simpa only [azo] using h
  let A := phi (j (η 0))
  let D := phi (j (η 1))
  refine ⟨A - b * (D - A) / a + b * (a + b) * (C : ℝ) ^ 2 / 2,
    (D - A) / a - (a + 2 * b) * (C : ℝ) ^ 2 / 2, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : t₀ - δ < t₀)
    (by linarith : t₀ < t₀ + δ)] with t ht
  have hu : (t - b) / a ∈ Icc (0 : ℝ) 1 := by
    constructor
    · apply div_nonneg _ ha.le
      dsimp [b]
      linarith [ht.1]
    · apply (div_le_one ha).mpr
      dsimp [a, b]
      linarith [ht.2]
  have harg : a * ((t - b) / a) + b = t := by field_simp; ring
  have hh := oA ((t - b) / a) hu
  change phi (j (γ (a * ((t - b) / a) + b))) =
    (1 - (t - b) / a) * A + (t - b) / a * D -
      (t - b) / a * (1 - (t - b) / a) * (a * C) ^ 2 / 2 at hh
  rw [harg] at hh
  rw [hh]
  field_simp
  ring
end PoincareMT.nF.oPW
namespace PoincareMT.nF
variable {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {X : Type*} [MetricSpace X]
theorem u90
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (j : U → X) (hj : ∀ x y : U, edist (j x) (j y) = g.edist (x : M) (y : M))
    (phi : X → ℝ) {B : ℝ≥0} (jw : LipschitzWith B phi)
    (be4 : ∀ x z y : U, ∀ᶠ a : ℝ in 𝓝 1, ∃ w : X,
      dist (j x) w ^ 2 = 2 * a ^ 2 * phi (j z) + 2 * phi (j x) -
        a * (2 * phi (j z) + 2 * phi (j x) - dist (j x) (j z) ^ 2) ∧
      dist (j y) w ^ 2 = 2 * a ^ 2 * phi (j z) + 2 * phi (j y) -
        a * (2 * phi (j z) + 2 * phi (j y) - dist (j y) (j z) ^ 2)) :
    let f : U → ℝ := phi ∘ j
    (∀ p : U, ∃ V ∈ 𝓝 (extChartAt (𝓡 3) p p), ∃ C : ℝ≥0,
      LipschitzOnWith C (f ∘ (extChartAt (𝓡 3) p).symm) V) ∧
    (∀ (γ : ℝ → U) (epsilon : ℝ), 0 < epsilon →
      (ag0 g U).og γ (Ioo (-epsilon) (1 + epsilon)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (ag0 g U).cV (γ 0)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) ^ 2 / 2) ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
  let h := ag0 g U
  let f : U → ℝ := phi ∘ j
  have aDS (x y : U) : edist (f x) (f y) ≤ (B : ℝ≥0∞) * h.edist x y := by
    have hdist : edist (j x) (j y) ≤ h.edist x y := by
      rw [hj, a2Z]
      let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      apply le_sInf
      rintro L ⟨gamma, hsmooth, hstart, j6, _, rfl⟩
      exact Manifold.riemannianEDist_le_pathELength hsmooth hstart j6 zero_le_one
    exact (jw (j x) (j y)).trans (mul_le_mul' le_rfl hdist)
  have zO := h.u9W f aDS
  have hlocal : ∀ p : U, ∃ N : Set U, IsOpen N ∧ p ∈ N ∧
      ∀ x ∈ N, ∀ y ∈ N, edist (j x) (j y) = h.edist x y := by
    intro p
    obtain ⟨W, hW, hpW, _, hEq⟩ := lma g U.isOpen p.property
    refine ⟨(Subtype.val : U → M) ⁻¹' W, hW.preimage continuous_subtype_val, hpW, ?_⟩
    intro x hx y hy
    rw [hj, a2Z]
    exact (hEq (x : M) hx (y : M) hy).symm
  have afR := oPW.u9Z
    h j phi hlocal be4
  exact ⟨zO, afR, h.jBt f zO afR⟩
theorem u9V
    (g : RiemannianMetric 3 M) (K : Set M) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) (jK : K → X)
    (hjK : ∀ x y : K, edist (jK x) (jK y) = g.edist (x : M) (y : M))
    (r : X → ℝ) (hr : LipschitzWith 1 r) {B : ℝ≥0}
    (hB : ∀ x, |r x| ≤ (B : ℝ))
    (be4 :
      let j : U → X := fun x => jK ⟨x, hUK x.property⟩
      ∀ x z y : U, ∀ᶠ a : ℝ in 𝓝 1, ∃ w : X,
        dist (j x) w ^ 2 = a ^ 2 * r (j z) ^ 2 + r (j x) ^ 2 -
          a * (r (j z) ^ 2 + r (j x) ^ 2 - dist (j x) (j z) ^ 2) ∧
        dist (j y) w ^ 2 = a ^ 2 * r (j z) ^ 2 + r (j y) ^ 2 -
          a * (r (j z) ^ 2 + r (j y) ^ 2 - dist (j y) (j z) ^ 2)) :
    let j : U → X := fun x => jK ⟨x, hUK x.property⟩
    let f : U → ℝ := fun x => r (j x) ^ 2 / 2
    (∀ p : U, ∃ V ∈ 𝓝 (extChartAt (𝓡 3) p p), ∃ C : ℝ≥0,
      LipschitzOnWith C (f ∘ (extChartAt (𝓡 3) p).symm) V) ∧
    (∀ (γ : ℝ → U) (epsilon : ℝ), 0 < epsilon →
      (ag0 g U).og γ (Ioo (-epsilon) (1 + epsilon)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (ag0 g U).cV (γ 0)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) ^ 2 / 2) ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
  let j : U → X := fun x => jK ⟨x, hUK x.property⟩
  apply u90 g U j
    (fun x y => hjK ⟨x, hUK x.property⟩ ⟨y, hUK y.property⟩)
    (fun x => r x ^ 2 / 2) (hr.u91 hB)
  intro x z y
  filter_upwards [be4 x z y] with a ha
  obtain ⟨w, hx, hy⟩ := ha
  refine ⟨w, ?_, ?_⟩
  · rw [hx]
    ring
  · rw [hy]
    ring
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.adN
theorem llC
    {ι : Type*} {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (aeN : ∀ k, bY n (M k) J)
    (i : ι) (e : ∀ k, Piece U i → M k)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (g : ℝ → a7w U hU i)
    (hg : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      RiemannianMetric.ahF g J)
    (B : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hcoeff : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ t ∈ J, ∀ (x : Piece U i) v w, (g t).inner x v w = B (t, x) v w)
    (nQ : ∀ m K, IsCompact K → K ⊆ J ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDerivWithin ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((aeN k).metric p.1).c7 (aeT U hU (e k)) p.2)
        (J ×ˢ U i))
      (iteratedFDerivWithin ℝ m B (J ×ˢ U i)) atTop K) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∃ F : bY n (Piece U i) J, F.metric = g := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let aGh : ℕ → bY n (Piece U i) J := fun k =>
    (aeN k).cQ6 (U i) (hU i) (e k) (he k)
  apply bY.oPk aGh g hJ hg
  intro x m K hK hKU
  rw [fNQ U hU] at hKU ⊢
  have hseq (k : ℕ) : EqOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        ((aeN k).metric p.1).c7 (aeT U hU (e k)) p.2)
      (fun p => ((aGh k).metric p.1).c7
        (extChartAt (𝓡 n) x).symm p.2) (J ×ˢ U i) := by
    intro p hp
    exact (jBg U hU ((aeN k).metric p.1)
      (e k) (he k) x ⟨p.2, hp.2⟩).symm
  have hlim : EqOn B (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (g p.1).c7 (extChartAt (𝓡 n) x).symm p.2) (J ×ˢ U i) := by
    intro p hp
    have zF : B p = (g p.1).inner ⟨p.2, hp.2⟩ := by
      ext v w
      exact (hcoeff p.1 hp.1 ⟨p.2, hp.2⟩ v w).symm
    exact zF.trans (RiemannianMetric.dx3 (U i) (hU i)
      (g p.1) x ⟨p.2, hp.2⟩).symm
  exact ((nQ m K hK hKU).congr (Eventually.of_forall fun k =>
    ((hseq k).iteratedFDerivWithin m).mono hKU)).congr_right
      ((hlim.iteratedFDerivWithin m).mono hKU)
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.nF
set_option synthInstance.maxHeartbeats 400000 in
theorem jBe
    {n : ℕ} {α : Type*} {M : α → Type*}
    [∀ w, Qb (M w)]
    [∀ w, Qc (Qa ℝ (Fin n)) (M w)]
    [∀ w, Qe (𝓡 n) ∞ (M w)]
    (l : Filter α) {tau : ℝ} (kB : 0 < tau)
    (F : ∀ w, bY n (M w) (Icc (-tau) 0))
    (U V : α → Set (Qa ℝ (Fin n)))
    (e : ∀ w, Qa ℝ (Fin n) → M w)
    (hU : ∀ w, IsOpen (U w)) (hVU : ∀ w, V w ⊆ U w)
    (he : ∀ w, Qf (𝓡 n) (𝓡 n) ∞ (e w) (U w))
    (hi : ∀ w y, y ∈ U w → (mfderiv (𝓡 n) (𝓡 n) (e w) y).IsInvertible)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : ∀ᶠ w in l, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ V w, ∀ v,
      a * ‖v‖ ^ 2 ≤ ((F w).metric t).c7 (e w) x v v ∧
        ((F w).metric t).c7 (e w) x v v ≤ b * ‖v‖ ^ 2)
    (kq : ∀ s, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in l,
      ∀ t ∈ Ioo (-tau) 0, ∀ x ∈ V w,
        ((F w).connection t).aah s (e w x) ≤ K)
    (oC : ∀ m, ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ w in l, ∀ x ∈ V w,
      ‖iteratedFDeriv ℝ m (((F w).metric 0).c7 (e w)) x‖ ≤ Z) :
    ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l,
      ∀ z ∈ Icc (-tau) 0 ×ˢ V w,
        ‖iteratedFDerivWithin ℝ m
          (fun z => ((F w).metric z.1).c7 (e w) z.2)
          (Icc (-tau) 0 ×ˢ U w) z‖ ≤ B := by
  have ag1 := u78 l kB F U V e
    hU hVU he hi ha hb hell kq oC
  apply bY.oPj
    l (fun _ => Icc (-tau) 0) F U e
    (fun w => Ioo (-tau) 0 ×ˢ V w) (fun w => Icc (-tau) 0 ×ˢ V w)
    (fun _ => uniqueDiffOn_Icc (by linarith : -tau < 0)) hU he hi
  · intro w z hz
    exact ⟨by simpa only [interior_Icc] using hz.1, hVU w hz.2⟩
  · intro w z hz
    refine ⟨⟨hz.1, hVU w hz.2⟩, ?_⟩
    rw [closure_prod_eq, closure_Ioo (by linarith : (-tau : ℝ) ≠ 0)]
    exact ⟨hz.1, subset_closure hz.2⟩
  · intro q
    obtain ⟨B, hB, hbound⟩ := ag1 q
    exact ⟨B, hB, hbound.mono (fun w hw z hz j hj =>
      hw z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2 j hj)⟩
  · exact ha
  · exact hell.mono (fun w hw z hz v =>
      (hw z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2 v).1)
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.asG
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qe (𝓡 n) ∞ (M k)]
  [∀ k, T3Space (M k)] [∀ k, Qz (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
theorem u8N
    (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (rho : ℝ), 0 < rho →
      ∃ r : ℝ, 0 < r ∧
        closedBall (extChartAt (𝓡 n) q q) (2 * r) ⊆ (extChartAt (𝓡 n) q).target ∧
        ∀ᶠ k in atTop,
          (extChartAt (𝓡 n) q).symm ''
            closedBall (extChartAt (𝓡 n) q q) (2 * r) ⊆ G.exhaustion k ∧
          ∀ z ∈ closedBall (extChartAt (𝓡 n) q q) (2 * r),
            G.embedding k ((extChartAt (𝓡 n) q).symm z) ∈
              (g (G.subsequence k)).ball (G.embedding k q) rho := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q rho jD
  let c := extChartAt (𝓡 n) q
  let x := c q
  have hx : x ∈ c.target := mem_extChartAt_target q
  have hc : c.symm x = q := extChartAt_to_inv q
  obtain ⟨j, hj⟩ : ∃ j, q ∈ G.exhaustion j := by
    have hq : q ∈ ⋃ j, G.exhaustion j := G.aR6.symm ▸ mem_univ q
    exact mem_iUnion.mp hq
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  let U := c.target ∩ c.symm ⁻¹' G.exhaustion j
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 j)
  have hxU : x ∈ U := ⟨hx, by simpa only [mem_preimage, hc] using hj⟩
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hxU)
  let K := closedBall x R
  have hK : IsCompact K := isCompact_closedBall _ _
  let B₀ := G.adP.c7 c.symm
  let B := fun k => (g (G.subsequence k)).c7 (G.embedding k ∘ c.symm)
  have afe : ContinuousOn B₀ K := by
    intro z hz
    exact (G.adP.aii
      ((contMDiffOn_extChartAt_symm q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (hRU hz).1))).continuousAt.continuousWithinAt
  obtain ⟨b₀, hb₀⟩ := hK.exists_bound_of_continuousOn afe
  let b := max (b₀ + 1) 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have yT : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hzero : TendstoUniformlyOn B B₀ atTop K := by
    exact (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn
        (G.cRq q 0 K hK (fun z hz => (hRU hz).1))
  have iJ := Metric.tendstoUniformlyOn_iff.mp hzero 1 zero_lt_one
  let r := min (R / 4) (rho / (4 * Real.sqrt b))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : 2 * r < R := by
    have h := min_le_left (R / 4) (rho / (4 * Real.sqrt b))
    dsimp only [r]
    linarith
  have h7U : Real.sqrt b * (2 * r) < rho := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) yT)).mp
      (min_le_right (R / 4) (rho / (4 * Real.sqrt b)))
    dsimp only [r]
    nlinarith
  have cQ : closedBall x (2 * r) ⊆ ball x R := closedBall_subset_ball hrR
  refine ⟨r, hr, (cQ.trans ball_subset_closedBall).trans
    (fun z hz => (hRU hz).1), ?_⟩
  filter_upwards [iJ, eventually_ge_atTop j] with k hk hjk
  have agz : ∀ z ∈ K, c.symm z ∈ G.exhaustion k :=
    fun z hz => hmono hjk (hRU hz).2
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact agz z (ball_subset_closedBall (cQ hz))
  intro z hz
  have hsmooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞
      (G.embedding k ∘ c.symm) (ball x R) := by
    intro y hy
    have hyK : y ∈ K := ball_subset_closedBall hy
    exact ((G.aRj k ⟨c.symm y, agz y hyK⟩).contMDiffAt.comp y
      ((contMDiffOn_extChartAt_symm q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (hRU hyK).1))).contMDiffWithinAt
  have j4 : ∀ y ∈ ball x R, ∀ v : EuclideanSpace ℝ (Fin n),
      B k y v v ≤ b * ‖v‖ ^ 2 := by
    intro y hy v
    have hyK : y ∈ K := ball_subset_closedBall hy
    have hnorm : ‖B k y‖ ≤ b := by
      have hdist : ‖B k y - B₀ y‖ < 1 := by
        simpa only [dist_eq_norm, norm_sub_rev] using hk y hyK
      have adp := norm_add_le (B k y - B₀ y) (B₀ y)
      rw [sub_add_cancel] at adp
      exact (by linarith [hb₀ y hyK] : ‖B k y‖ ≤ b₀ + 1).trans (le_max_left _ _)
    calc
      B k y v v ≤ ‖B k y v v‖ := by
        simpa only [Real.norm_eq_abs] using le_abs_self (B k y v v)
      _ ≤ ‖B k y‖ * ‖v‖ * ‖v‖ := (B k y).le_opNorm₂ v v
      _ ≤ b * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hdist := (g (G.subsequence k)).toReal_edist_le_of_pullback_upper
    isOpen_ball (convex_ball x R) hsmooth hb.le j4
    (mem_ball_self hR) (cQ hz)
  have hreal : ((g (G.subsequence k)).edist (G.embedding k q)
      (G.embedding k (c.symm z))).toReal < rho := by
    have hzx : dist x z ≤ 2 * r := by simpa only [dist_comm] using mem_closedBall.mp hz
    simpa only [Function.comp_apply, hc] using
      hdist.trans_lt ((mul_le_mul_of_nonneg_left hzx yT.le).trans_lt h7U)
  change (g (G.subsequence k)).edist (G.embedding k q)
    (G.embedding k (c.symm z)) < ENNReal.ofReal rho
  rw [← ENNReal.ofReal_toReal ((g (G.subsequence k)).edist_ne_top _ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff jD).mpr hreal
end PoincareMT.nF.asG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qe (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
theorem jBr
    (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ (extChartAt (𝓡 n) q).target →
      TendstoUniformlyOn
        (fun k => (g (G.subsequence k)).c7
          (G.embedding k ∘ (extChartAt (𝓡 n) q).symm))
        (G.adP.c7 (extChartAt (𝓡 n) q).symm) atTop K := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q K hK htarget
  exact (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn
      (G.cRq q 0 K hK htarget)
theorem oPp
    (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ (extChartAt (𝓡 n) q).target →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m ((g (G.subsequence k)).c7
          (G.embedding k ∘ (extChartAt (𝓡 n) q).symm)) x‖ ≤ B := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q m K hK htarget
  apply (G.cRq q m K hK htarget).fNW hK
  intro x hx
  exact ((G.adP.apf q).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (htarget hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top) |>.continuousWithinAt
theorem oPo
    (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ (extChartAt (𝓡 n) q).target →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
        ∀ v : EuclideanSpace ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ (g (G.subsequence k)).c7
            (G.embedding k ∘ (extChartAt (𝓡 n) q).symm) x v v ∧
          (g (G.subsequence k)).c7
            (G.embedding k ∘ (extChartAt (𝓡 n) q).symm) x v v ≤ b * ‖v‖ ^ 2 := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q K hK htarget
  let B₀ := G.adP.c7 (extChartAt (𝓡 n) q).symm
  let B := fun k => (g (G.subsequence k)).c7
    (G.embedding k ∘ (extChartAt (𝓡 n) q).symm)
  have afe : ContinuousOn B₀ K :=
    (G.adP.apf q).continuousOn.mono htarget
  have hpos : ∀ x ∈ K, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < B₀ x v v := by
    intro x hx v hv
    have hAv : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm x v ≠ 0 := by
      intro hzero
      obtain ⟨e, he⟩ := G.adP.aDh q (htarget hx)
      apply hv
      apply e.injective
      change (e : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v = e 0
      rw [map_zero, he]
      ext w
      change G.adP.inner ((extChartAt (𝓡 n) q).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm x v)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm x w) = 0
      rw [hzero]
      simp +instances only [map_zero, zero_apply]
    exact G.adP.pos _ _ hAv
  obtain ⟨c, hc, nW⟩ := bVW hK afe hpos
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (f := B₀) afe
  let b := max M₀ 0 + 1
  have hb : 0 < b := by dsimp only [b]; positivity
  refine ⟨c / 2, b, half_pos hc, hb, ?_⟩
  have iJ := Metric.tendstoUniformlyOn_iff.mp
    (G.jBr q K hK htarget)
    (min (c / 2) 1) (lt_min (half_pos hc) zero_lt_one)
  filter_upwards [iJ] with k hk
  intro x hx v
  have yJ : ‖B k x - B₀ x‖ ≤ min (c / 2) 1 := by
    exact le_of_lt (by simpa only [dist_eq_norm, norm_sub_rev] using hk x hx)
  have hnorm : ‖B k x‖ ≤ b := by
    have adp := norm_add_le (B k x - B₀ x) (B₀ x)
    rw [sub_add_cancel] at adp
    have zL := yJ.trans (min_le_right _ _)
    dsimp only [b]
    linarith [hM₀ x hx, le_max_left M₀ 0]
  have hdiff : B₀ x v v - B k x v v ≤ c / 2 * ‖v‖ ^ 2 := by
    have kPM := (B k x - B₀ x).le_opNorm₂ v v
    have zL := mul_le_mul_of_nonneg_right
      (yJ.trans (min_le_left _ _)) (sq_nonneg ‖v‖)
    have hval : B₀ x v v - B k x v v ≤ ‖(B k x - B₀ x) v v‖ := by
      simpa only [sub_apply, Real.norm_eq_abs, abs_sub_comm] using
        le_abs_self (B₀ x v v - B k x v v)
    exact hval.trans (kPM.trans (by nlinarith only [zL]))
  constructor
  · change c / 2 * ‖v‖ ^ 2 ≤ B k x v v
    linarith only [hdiff, nW x hx v]
  · change B k x v v ≤ b * ‖v‖ ^ 2
    have hval : B k x v v ≤ ‖B k x v v‖ := by
      simpa only [Real.norm_eq_abs] using le_abs_self (B k x v v)
    calc
      B k x v v ≤ ‖B k x v v‖ := hval
      _ ≤ ‖B k x‖ * ‖v‖ * ‖v‖ := (B k x).le_opNorm₂ v v
      _ = ‖B k x‖ * ‖v‖ ^ 2 := by ring
      _ ≤ b * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖v‖)
end PoincareMT.nF.asG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
theorem oPB
    {n : ℕ} {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (k : ℕ)
      (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) [Nonempty U],
      U ⊆ (extChartAt (𝓡 n) q).target →
      (extChartAt (𝓡 n) q).symm '' U ⊆ G.exhaustion k →
      letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
        (fun x : U => G.embedding k ((extChartAt (𝓡 n) q).symm x.val)) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q k U hU _ htarget w7
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) G.f9.carrier ∞ := {
    toPartialEquiv := (extChartAt (𝓡 n) q).symm
    open_source := isOpen_extChartAt_target q
    open_target := isOpen_extChartAt_source q
    contMDiffOn_toFun := contMDiffOn_extChartAt_symm q
    contMDiffOn_invFun := by
      change ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q)
        (extChartAt (𝓡 n) q).source
      simpa only [extChartAt_source] using
        (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := q)) }
  intro x
  have hval := Poincare.bHw (𝓡 n) U hU ∞ x
  have lC := d.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (htarget x.property)
  have hsource := G.aRj k
    ⟨(extChartAt (𝓡 n) q).symm x.val, w7 ⟨x.val, x.property, rfl⟩⟩
  exact (hval.comp (𝓡 n) G.f9.carrier lC).comp
    (𝓡 n) (M (G.subsequence k)) hsource
end PoincareMT.nF.asG
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
variable {n : ℕ} {M : ℕ → Type u}
  [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qe (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
noncomputable def fgD (G : asG g p) (j : ℕ) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    PartialDiffeomorph (𝓡 n) (𝓡 n) G.f9.carrier (M (G.subsequence j)) ∞ := by
  classical
  letI : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  letI : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let U := G.exhaustion j
  let f := G.embedding j
  letI : Nonempty U := ⟨⟨G.base, G.a1H j⟩⟩
  let ginv : M (G.subsequence j) → G.f9.carrier :=
    fun y => (Function.invFun (fun x : U => f x) y : U).val
  have hleft : ∀ x ∈ U, ginv (f x) = x := by
    intro x hx
    exact congrArg Subtype.val
      (Function.leftInverse_invFun (G.bCJ j).injective ⟨x, hx⟩)
  have u8R : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ginv (f '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply Poincare.cxZ
      (G.aRj j ⟨x, hx⟩).contMDiffAt
      ((G.aRj j ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
    filter_upwards [(G.ae9 j).mem_nhds hx] with z hz
    exact hleft z hz
  have u8S : IsOpen (f '' U) := by
    have h := (G.bCJ j).isOpenMap (Set.univ : Set U) isOpen_univ
    have heq : (fun x : U => f x) '' (Set.univ : Set U) = f '' U := by
      ext y
      constructor
      · rintro ⟨x, _, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    rw [← heq]
    exact h
  refine {
    toFun := f
    invFun := ginv
    source := U
    target := f '' U
    map_source' := fun x hx => ⟨x, hx, rfl⟩
    map_target' := ?_
    left_inv' := hleft
    right_inv' := ?_
    open_source := G.ae9 j
    open_target := u8S
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := u8R }
  · rintro _ ⟨x, hx, rfl⟩
    rw [hleft x hx]
    exact hx
  · rintro _ ⟨x, hx, rfl⟩
    exact congrArg f (hleft x hx)
  · intro x hx
    exact (G.aRj j ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt
@[simp] theorem ae2b
    (G : asG g p) (j : ℕ) :
    (G.fgD j).source = G.exhaustion j := rfl
@[simp] theorem ae2c
    (G : asG g p) (j : ℕ) :
    (G.fgD j).target = G.embedding j '' G.exhaustion j := rfl
@[simp] theorem ae2d
    (G : asG g p) (j : ℕ) (x : G.f9.carrier) :
    G.fgD j x = G.embedding j x := rfl
end PoincareMT.nF.asG
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
theorem jBm
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p : U) {r : ℝ}
    (hcompact : Qk (closure (g.ball (p : M) r)))
    (hclosure : closure (g.ball (p : M) r) ⊆ (U : Set M)) :
    Qk (closure ((ag0 g U).ball p r)) := by
  rw [gxM g U p
    (subset_closure.trans hclosure)]
  apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcompact
  intro x hx
  exact ⟨⟨x, hclosure hx⟩, rfl⟩
theorem oPv
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens U) (p : V) {r : ℝ}
    (hcompact : Qk (closure (g.ball ((p : U) : M) r)))
    (hclosure : closure (g.ball ((p : U) : M) r) ⊆
      (Subtype.val : U → M) '' (V : Set U)) :
    Qk (closure ((ag0 (ag0 g U) V).ball p r)) := by
  have hU : closure (g.ball ((p : U) : M) r) ⊆ (U : Set M) := by
    intro x hx
    obtain ⟨y, _hy, rfl⟩ := hclosure hx
    exact y.property
  have llO := jBm g U (p : U) hcompact hU
  have hV : closure ((ag0 g U).ball (p : U) r) ⊆ (V : Set U) := by
    rw [gxM g U (p : U)
      (subset_closure.trans hU)]
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hclosure hy
    have heq : z = y := Subtype.ext hzy
    exact heq ▸ hz
  exact jBm (ag0 g U) V p llO hV
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nF
structure bS0 {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) (δ R ρ : ℝ) (N : ℕ) where
  centre : Fin (N + 1) → M
  chart : Fin (N + 1) → Qj (𝓡 n) (𝓡 n)
    (Qa ℝ (Fin n)) M ∞
  dRd : centre 0 = p
  cRo : ∀ i, centre i ∈ aYY g p (4 * δ)
  source : ∀ i, (chart i).source = Metric.ball 0 R
  target : ∀ i, (chart i).target = g.ball (centre i) R
  map_zero : ∀ i, chart i 0 = centre i
  normalized : ∀ i, ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
    (∀ v w, g.c7 (extChartAt (𝓡 n) (centre i)).symm
      (extChartAt (𝓡 n) (centre i) (centre i)) (L v) (L w) = inner ℝ v w) ∧
    HasFDerivAt (fun w => extChartAt (𝓡 n) (centre i) (chart i w)) L.toContinuousLinearMap 0
  esT : ∀ i, ∀ w ∈ Metric.ball 0 R,
    g.og (fun t => chart i (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 R}
  fNR : ∀ i, ∀ w ∈ Metric.ball 0 R,
    g.edist (centre i) (chart i w) = ENNReal.ofReal ‖w‖
  coefficients : ∀ i, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ w,
    (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ g.c7 (chart i) x w w ∧
      g.c7 (chart i) x w w ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2
  distances : ∀ i, ∀ x ∈ Metric.ball 0 (ρ / 2), ∀ y ∈ Metric.ball 0 (ρ / 2),
    Real.sqrt (1 / 4 : ℝ) * dist x y ≤ (g.edist (chart i x) (chart i y)).toReal ∧
      (g.edist (chart i x) (chart i y)).toReal ≤ Real.sqrt (9 / 4 : ℝ) * dist x y
  gxC : ∀ i, Qk ((chart i) '' Metric.closedBall 0 (ρ / 8))
  cover : aYY g p (4 * δ) ⊆ ⋃ i, (chart i) '' Metric.closedBall 0 (ρ / 8)
  llG : ∀ i, (chart i).target ⊆ aYY g p (2 * δ)
private theorem llz {α : Type*} [Fintype α]
    (a : α) {N : ℕ} (hN : Fintype.card α ≤ N) :
    ∃ f : Fin (N + 1) → α, f 0 = a ∧ Function.Surjective f := by
  classical
  let : Nonempty α := ⟨a⟩
  let e : α ↪ Fin N :=
    { toFun := fun x => ⟨(Fintype.equivFin α x).val,
        (Fintype.equivFin α x).isLt.trans_le hN⟩
      inj' := fun x y h => (Fintype.equivFin α).injective
        (Fin.ext (congrArg (fun z : Fin N => z.val) h)) }
  refine ⟨Fin.cases a (Function.invFun e), rfl, ?_⟩
  intro x
  exact ⟨(e x).succ, Function.leftInverse_invFun e.injective x⟩
theorem u8W
    (n : ℕ) {K δ r₀ κ V : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hκ : 0 < κ) (hV : 0 ≤ V) :
    ∃ R ρ : ℝ, ∃ N : ℕ, 0 < ρ ∧ 2 * ρ < R ∧ R < δ ∧ ρ ≤ r₀ ∧
      ∀ (M : Type u) [Qb M] [Qo M] [Qv M]
        [T3Space M] [SecondCountableTopology M] [Qz M]
        [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g) (p : M),
      p ∈ baB g (4 * δ) →
      (∀ x ∈ aYY g p (2 * δ), D.iQ x ≤ K) →
      (∀ s : ℝ, 0 < s → s ≤ r₀ → ∀ q ∈ aYY g p s,
        (∀ x ∈ g.ball q s, |D.iQ x| ≤ s⁻¹ ^ 2) →
        ENNReal.ofReal (κ * s ^ n) ≤ g.e6 (g.ball q s)) →
      g.e6 univ ≤ ENNReal.ofReal V →
      Nonempty (bS0 g p δ R ρ N) := by
  classical
  obtain ⟨R, ρ', hρ', u82, hRδ, abp⟩ :=
    u83 n hn hK hδ hr₀ hκ
  have ePc : 0 < K + 1 := by linarith
  let ρ := min ρ' (min r₀ (K + 1)⁻¹)
  have hρ : 0 < ρ := lt_min hρ' (lt_min hr₀ (inv_pos.mpr ePc))
  have crX : ρ ≤ ρ' := min_le_left _ _
  have u84 : ρ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ (K + 1)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hρR : 2 * ρ < R := (mul_le_mul_of_nonneg_left crX (by norm_num)).trans_lt u82
  have azd : 0 < (ρ / 8) / 2 := by positivity
  have u85 : (ρ / 8) / 2 ≤ r₀ := by linarith
  have u86 : (ρ / 8) / 2 ≤ (K + 1)⁻¹ := by linarith
  have idW : K + 1 ≤ ((ρ / 8) / 2)⁻¹ := by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr ePc) azd).mpr u86
  have bKL : K ≤ ((ρ / 8) / 2)⁻¹ ^ 2 :=
    (show K ≤ (K + 1) ^ 2 by nlinarith only [hK, sq_nonneg K]).trans
      (pow_le_pow_left₀ ePc.le idW 2)
  let N : ℕ := ⌈V / (κ * ((ρ / 8) / 2) ^ n)⌉₊ + 1
  refine ⟨R, ρ, N, hρ, hρR, hRδ, u84, ?_⟩
  intro M _ _ _ _ _ _ _ _ g D p hp kq ark j4
  have jG : ∀ q ∈ aYY g p (4 * δ),
      ENNReal.ofReal (κ * ((ρ / 8) / 2) ^ n) ≤
        g.e6 (g.ball q ((ρ / 8) / 2)) := by
    intro q hq
    apply ark ((ρ / 8) / 2) azd u85 q
      (gxL g p (by linarith) hq)
    intro x hx
    have bpT : x ∈ aYY g p (2 * δ) :=
      jBp g hq azd (by linarith) hx
    rw [abs_of_nonneg (show 0 ≤ D.iQ x from Real.sqrt_nonneg _)]
    exact (kq x bpT).trans bKL
  obtain ⟨C, hC, hcard, _hsep, hcover⟩ :=
    u8K g p (4 * δ) (r := ρ / 8)
      (v := κ * ((ρ / 8) / 2) ^ n)
      (by positivity) (by positivity) hV j4 jG
  let S := insert p C
  have hS : (↑S : Set M) ⊆ aYY g p (4 * δ) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact oPz g hp
    · exact hC hq
  obtain ⟨f, hfzero, hf⟩ := llz
    (⟨p, Finset.mem_insert_self _ _⟩ : S) (N := N) (by
      simpa only [Fintype.card_coe, N] using
        (Finset.card_insert_le p C).trans (Nat.add_le_add_right hcard 1))
  choose L Φ hsource htarget hzero hL hderiv ow hdist hcoeff l7 using
    fun q : S => abp M g D p kq ark q (hS q.property)
  have glT (q : S) (x : Qa ℝ (Fin n))
      (hx : x ∈ Metric.closedBall 0 (2 * ρ)) (w : Qa ℝ (Fin n)) :
      (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ g.c7 (Φ q) x w w ∧
        g.c7 (Φ q) x w w ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2 :=
    hcoeff q x (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left crX (by norm_num)) hx) w
  have lP : aYY g p (4 * δ) ⊆
      ⋃ q : S, (Φ q) '' Metric.closedBall 0 (ρ / 8) := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcover hx)
    let q' : S := ⟨q, Finset.mem_insert_of_mem hq⟩
    have dA0 : x ∈ (Φ q').target := by
      rw [htarget]
      exact hxq.trans_le (ENNReal.ofReal_le_ofReal (by linarith : ρ / 8 ≤ R))
    have c0c : (Φ q').symm x ∈ Metric.ball 0 R := by
      rw [← hsource]
      exact (Φ q').map_target dA0
    have heq := (Φ q').right_inv dA0
    refine mem_iUnion.mpr ⟨q', (Φ q').symm x, ?_, heq⟩
    have hnorm := (congrArg (g.edist (q' : M)) heq).symm.trans
      (hdist q' ((Φ q').symm x) c0c)
    have cQ : ENNReal.ofReal ‖(Φ q').symm x‖ < ENNReal.ofReal (ρ / 8) := by
      rw [← hnorm]
      exact hxq
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ / 8)).mp cQ).le
  refine ⟨{
    centre := fun i => f i
    chart := fun i => Φ (f i)
    dRd := congrArg Subtype.val hfzero
    cRo := fun i => hS (f i).property
    source := fun i => hsource (f i)
    target := fun i => htarget (f i)
    map_zero := fun i => hzero (f i)
    normalized := fun i => ⟨L (f i), hL (f i), hderiv (f i)⟩
    esT := fun i => ow (f i)
    fNR := fun i => hdist (f i)
    coefficients := fun i => glT (f i)
    distances := ?_
    gxC := ?_
    cover := ?_
    llG := fun i => l7 (f i) }⟩
  · intro i x hx y hy
    apply g.toReal_edist_bounds_of_normal_pullback_bounds (f i) (Φ (f i))
      (by positivity) (by linarith) (by norm_num) (by norm_num)
      (hsource (f i)) (htarget (f i)) (hdist (f i))
      (fun z hz v => glT (f i) z ?_ v) hx hy
    exact Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz)
  · intro i
    apply (isCompact_closedBall (0 : Qa ℝ (Fin n)) (ρ / 8)).image_of_continuousOn
    apply (Φ (f i)).contMDiffOn.continuousOn.mono
    rw [hsource]
    exact Metric.closedBall_subset_ball (by linarith)
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp (lP hx)
    obtain ⟨i, rfl⟩ := hf q
    exact mem_iUnion.mpr ⟨i, hq⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
open aaI Poincare.Analysis.Calculus
private theorem llQ
    {E F : Type*} [Qg E] [Qh ℝ E]
    [Qg F] [Qh ℝ F]
    {B : ℕ → E → F} {B₀ : E → F} {K : Set E} {x : E}
    (h : Qq (fun k => iteratedFDeriv ℝ 0 (B k))
      (iteratedFDeriv ℝ 0 B₀) atTop K) (hx : x ∈ K) :
    Tendsto (fun k => B k x) atTop (𝓝 (B₀ x)) := by
  exact ((ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → E)).comp_tendstoUniformlyOn h).tendsto_at hx
theorem llo
    {n : ℕ} {B : ℕ → Qa ℝ (Fin n) → aaT n}
    {B₀ : Qa ℝ (Fin n) → aaT n}
    {K : Set (Qa ℝ (Fin n))} {x : Qa ℝ (Fin n)}
    (h : ∀ m ≤ 2, Qq (fun k => iteratedFDeriv ℝ m (B k))
      (iteratedFDeriv ℝ m B₀) atTop K) (hx : x ∈ K) :
    Tendsto (fun k => aax (B k) x) atTop (𝓝 (aax B₀ x)) := by
  have h₀ := llQ (h 0 (by omega)) hx
  have h₁ := llQ
    (dj5 0 (h 1 (by omega))) hx
  have h₂ := llQ
    (dj5 0
      (dj5 1 (h 2 (by omega)))) hx
  exact h₀.prodMk_nhds (h₁.prodMk_nhds h₂)
namespace asG
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qe (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k}
theorem cRr
    (G : asG g p) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (D₀ : aO G.adP) (q : G.f9.carrier),
      Tendsto (fun k => (D (G.subsequence k)).aF (G.embedding k q))
        atTop (𝓝 (D₀.aF q)) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀ q
  let c := extChartAt (𝓡 3) q
  let x := c q
  have hx : x ∈ c.target := mem_extChartAt_target q
  have hc : c.symm x = q := extChartAt_to_inv q
  have qO := llo
    (fun m _ => G.cRq q m {x} (isCompact_singleton)
      (singleton_subset_iff.mpr hx)) (mem_singleton x)
  have yA := (iG.ctD
    (J := aax (G.adP.c7 c.symm) x)
    (G.adP.aDh q hx)).continuousAt.tendsto.comp qO
  have abE : iG.aFc
      (aax (G.adP.c7 c.symm) x) =
      D₀.aF q := by
    rw [iG.dBB D₀
      (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm q)
      (fun y hy => by
        simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
          isInvertible_mfderivWithin_extChartAt_symm hy) hx, hc]
  rw [abE] at yA
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun j => subset_closure.trans (G.bkG j))
  obtain ⟨j, hj⟩ : ∃ j, q ∈ G.exhaustion j := by
    have hq : q ∈ ⋃ j, G.exhaustion j := G.aR6.symm ▸ mem_univ q
    exact mem_iUnion.mp hq
  apply yA.congr'
  filter_upwards [eventually_ge_atTop j] with k hk
  let U := c.target ∩ c.symm ⁻¹' G.exhaustion k
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 k)
  have hxU : x ∈ U := ⟨hx, by simpa only [mem_preimage, hc] using hmono hk hj⟩
  have lC (y) (hy : y ∈ U) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy.1)
  have hmap (y) (hy : y ∈ U) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (G.embedding k) (c.symm y) :=
    G.aRj k ⟨c.symm y, hy.2⟩
  have hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (G.embedding k ∘ c.symm) U :=
    fun y hy => ((hmap y hy).contMDiffAt.comp y (lC y hy)).contMDiffWithinAt
  have bEO (y) (hy : y ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k ∘ c.symm) y).IsInvertible := by
    rw [mfderiv_comp y ((hmap y hy).mdifferentiableAt (by simp))
      ((lC y hy).mdifferentiableAt (by simp))]
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    exact (show (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) (c.symm y)).IsInvertible from
      ⟨(hmap y hy).mfderivToContinuousLinearEquiv (by simp), rfl⟩).comp hi
  simpa only [Function.comp_apply, hc] using
    iG.dBB (D (G.subsequence k))
      hU hsmooth bEO hxU
theorem u8J
    (G : asG g p) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (D₀ : aO G.adP) (q : G.f9.carrier) (b : ℝ),
      (∀ᶠ k in atTop, b ≤ (D (G.subsequence k)).aF (G.embedding k q)) →
      b ≤ D₀.aF q := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀ q b hb
  exact ge_of_tendsto (G.cRr D D₀ q) hb
end asG
end PoincareMT.nF
end
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qo M] [Qv M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem veS (N : nJ g) {q : ℝ}
    (hq : -N.epsilon⁻¹ < q) (hq' : q < N.epsilon⁻¹) :
    ∃ a b : ℝ, -N.epsilon⁻¹ < a ∧ a < 0 ∧ 0 < b ∧ b < N.epsilon⁻¹ ∧
      N.tZ.region a b ⊆
        N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q := by
  let T : Set M := N.j9.cO '' (univ ×ˢ Icc q q)
  have hTc : Qk T := N.j9.cIn
    (by simpa only [N.afa] using hq)
    (by simpa only [N.afa] using hq')
  have hTE : T ⊆ N.j9.carrier := N.j9.ctQ
    (by simpa only [N.afa] using hq)
    (by simpa only [N.afa] using hq')
  have hST : N.tZ.lK ⊆ Tᶜ := by
    intro x hxS hxT
    exact disjoint_left.mp N.gyk
      (N.ar5.symm ▸ hxS) (hTE hxT)
  obtain ⟨a, b, ha, ha0, hb0, hb, hBT⟩ :=
    N.tZ.veT hTc.isClosed.isOpen_compl hST
  rw [N.aA0] at ha hb
  have hconn := N.veU ha.le ha0 hb0 hb.le
  have hf : Ql (fun x => (N.j9.dD x).2)
      (N.tZ.region a b ∩ N.j9.carrier) :=
    (continuous_snd.comp_continuousOn
      N.j9.afX.continuousOn).mono inter_subset_right
  have hneq : ∀ x ∈ N.tZ.region a b ∩ N.j9.carrier,
      (N.j9.dD x).2 ≠ q := by
    intro x hx heq
    apply hBT hx.1
    exact ⟨N.j9.dD x,
      ⟨mem_univ _, by rw [heq]; exact ⟨le_rfl, le_rfl⟩⟩,
      N.j9.aif hx.2⟩
  have hzS : N.tZ.center ∈ N.aa4 :=
    N.ar5.symm ▸ N.tZ.aay
  have hzB := N.tZ.etg ha0 hb0
    N.tZ.aay
  obtain ⟨y, hyB, hyE⟩ := mem_closure_iff.mp
    (N.oSb hq hzS)
    (N.tZ.region a b) (N.tZ.aKS a b) hzB
  have hlt : ∀ x ∈ N.tZ.region a b ∩ N.j9.carrier,
      (N.j9.dD x).2 < q :=
    fun _ hx => hconn.gt_of_ne hf hneq ⟨y, ⟨hyB, hyE.1⟩, hyE.2.2⟩ hx
  refine ⟨a, b, ha, ha0, hb0, hb, ?_⟩
  intro x hxB
  by_cases hxY : x ∈ N.vQ
  · exact Or.inl hxY
  · have hxE : x ∈ N.j9.carrier := by
      by_contra hxE
      apply hxY
      rw [N.al8]
      exact ⟨N.aEz hxB.1, hxE⟩
    exact Or.inr ⟨hxE,
      by simpa only [N.afa] using
        (N.j9.aa3 x hxE).2.1,
      hlt x ⟨hxB, hxE⟩⟩
theorem ifg (N : nJ g) {q : ℝ}
    (hq : -N.epsilon⁻¹ < q) (hq' : q < N.epsilon⁻¹) :
      IsOpen (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q) := by
  obtain ⟨a, b, _, ha0, hb0, _, hB⟩ := N.veS hq hq'
  have ln7 : IsOpen N.core := by
    rw [N.ar6]
    exact isOpen_interior
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  rcases hx with hxY | hxE
  · by_cases hxC : x ∈ N.core
    · apply Filter.mem_of_superset (ln7.mem_nhds hxC)
      intro y hy
      exact Or.inl (interior_subset (N.ar6 ▸ hy))
    · have hxS : x ∈ N.aa4 := by
        rw [← N.aFw]
        apply (mem_frontier_iff_notMem_interior hxY).mpr
        simpa only [← N.ar6] using hxC
      have hxB := N.tZ.etg ha0 hb0
        (N.ar5 ▸ hxS)
      exact Filter.mem_of_superset
        ((N.tZ.aKS a b).mem_nhds hxB) hB
  · exact Filter.mem_of_superset
      ((N.j9.aKS (-N.epsilon⁻¹) q).mem_nhds hxE) subset_union_right
theorem gyl (N : nJ g) {q : ℝ}
    (hq : -N.epsilon⁻¹ < q) (hq' : q < N.epsilon⁻¹) :
    IsOpen (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q) ∧
      Qk (closure (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q)) ∧
      closure (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q) ⊆ N.carrier :=
  ⟨N.ifg hq hq', N.veV hq hq'⟩
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
namespace PoincareMT.Proofs.nF.aUz
def d8i (p : n6) : Fin 3 → ℝ :=
  ![p.1 0, p.1 1, 0]
def etl (a b : Fin 3) : ℝ :=
  if a = b ∧ a ≠ 2 then 1 else 0
noncomputable def d8j (p : n6)
    (a b d : Fin 3) : ℝ :=
  (-2 / (‖p.1‖ ^ 2 + 4)) *
    (etl a d * d8i p b +
      etl a b * d8i p d -
      etl b d * d8i p a)
theorem ifk {u : ℝ} (hu : u < 1)
    (q : aZ) (p : n6) (a b d : Fin 3) :
    akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d =
      d8j p a b d := by
  have ht : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu)
  have hp : ‖p.1‖ ^ 2 + 4 ≠ 0 := by positivity
  unfold akc
  rw [vfC hu]
  simp_rw [vfD]
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [Matrix.diagonal, oK,
      EuclideanSpace.inner_single_right, d8j,
      etl, d8i, bkL] <;>
    field_simp [ht, hp] <;> ring
theorem vfE (a b d : Fin 3) :
    Qu ℝ ∞ (fun p : n6 => d8j p a b d) := by
  have hc (j : Fin 3) : Qu ℝ ∞
      (fun p : n6 => d8i p j) := by
    fin_cases j <;> dsimp [d8i] <;> fun_prop
  have hr : Qu ℝ ∞
      (fun p : n6 => -2 / (‖p.1‖ ^ 2 + 4)) :=
    contDiff_const.div (((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const)
      (fun _ => by positivity)
  have hcb : Qu ℝ ∞ (fun p =>
      etl a d * d8i p b) := by
    convert ((contDiff_const : Qu ℝ ∞
      (fun _ : n6 => etl a d)).smul (hc b)) using 1
    funext p
    simp [smul_eq_mul]
  have hcd : Qu ℝ ∞ (fun p =>
      etl a b * d8i p d) := by
    convert ((contDiff_const : Qu ℝ ∞
      (fun _ : n6 => etl a b)).smul (hc d)) using 1
    funext p
    simp [smul_eq_mul]
  have hca : Qu ℝ ∞ (fun p =>
      etl b d * d8i p a) := by
    convert ((contDiff_const : Qu ℝ ∞
      (fun _ : n6 => etl b d)).smul (hc a)) using 1
    funext p
    simp [smul_eq_mul]
  exact hr.mul ((hcb.add hcd).sub hca)
theorem vfF (k : ℕ) (s : ℝ)
    (a b d : Fin 3) :
    iteratedFDeriv ℝ k (fun p => d8j p a b d) (0, s) =
      iteratedFDeriv ℝ k (fun p => d8j p a b d) 0 := by
  have heq : (fun p : n6 =>
      d8j ((0, s) + p) a b d) =
      (fun p => d8j p a b d) := by
    funext p
    simp [d8j, d8i]
  have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := fun p => d8j p a b d) k (0, s) 0
  rw [heq, add_zero] at h
  exact h.symm
theorem loj (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ), u < 1 → ∀ (q : aZ) (s : ℝ),
      ∀ k ≤ m, ∀ a b d : Fin 3,
      ‖iteratedFDeriv ℝ k
        (fun p => akc u
          (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s)‖ ≤ C := by
  let value : Fin (m + 1) × Fin 3 × Fin 3 × Fin 3 → ℝ := fun i =>
    ‖iteratedFDeriv ℝ i.1 (fun p =>
      d8j p i.2.1 i.2.2.1 i.2.2.2) 0‖
  refine ⟨∑ i, value i, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro u hu q s k hkm a b d
  simp_rw [ifk hu]
  rw [vfF]
  exact Finset.single_le_sum (f := value) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hkm⟩, a, b, d))
end PoincareMT.Proofs.nF.aUz
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.d9
open Proofs.nF.aUz
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
noncomputable def vfk (N : d9 g) {eta : ℝ}
    (h : N.epsilon ≤ eta) :
    axX eta ≃ₜ N.region (-eta⁻¹) eta⁻¹ where
  toFun z := ⟨N.cO (z.1, z.2), by
    have hz := cIp N.epsilon_pos h z.2.property
    refine ⟨N.btu (z.1, z.2) hz, ?_⟩
    simpa only [N.b1l (z.1, z.2) hz, Set.mem_Ioo]
      using z.2.property⟩
  invFun x := ((N.dD x.1).1,
    ⟨(N.dD x.1).2, x.2.2⟩)
  left_inv z := by
    have hz := cIp N.epsilon_pos h z.2.property
    have hi := N.b1l (z.1, z.2) hz
    apply Prod.ext
    · exact congrArg (fun p : e8 => p.1) hi
    · exact Subtype.ext (congrArg (fun p : e8 => p.2) hi)
  right_inv x := Subtype.ext (N.aif x.2.1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply N.acz.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    intro z
    exact ⟨mem_univ _, cIp N.epsilon_pos h z.2.property⟩
  continuous_invFun := by
    have hi : Qp (fun x : N.region (-eta⁻¹) eta⁻¹ => N.dD x.1) :=
      N.afX.continuousOn.comp_continuous continuous_subtype_val
        (fun x => x.2.1)
    exact hi.fst.prodMk (hi.snd.subtype_mk _)
noncomputable def dbk (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) : d9 g where
  epsilon := eta
  epsilon_pos := N.epsilon_pos.trans_le h
  aiJ := jh
  scale := N.scale
  iO := N.iO
  center := N.center
  connection := N.connection
  aiy := N.aiy
  aye := N.aye
  carrier := N.region (-eta⁻¹) eta⁻¹
  rO := N.aKS _ _
  coordinate := N.vfk h
  cO := N.cO
  cO_eq := fun _ => rfl
  acz := N.acz.mono
    (Set.prod_mono_right (cIp N.epsilon_pos h))
  dD := N.dD
  aa3 := fun _ hx => ⟨mem_univ _, hx.2⟩
  dD_left := fun z =>
    N.b1l (z.1, z.2)
      (cIp N.epsilon_pos h z.2.property)
  dD_right := fun x hx =>
    Subtype.ext (N.aif hx.1)
  afX := N.afX.mono (fun _ hx => hx.1)
  lK := N.lK
  amF := N.amF
  aay := N.aay
  abQ := by
    rw [N.amF]
    rintro x ⟨z, hz, rfl⟩
    have oSl := N.epsilon_pos.trans_le h
    have hz0 : z.2 = 0 := hz.2
    have a9M : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hz0]
      exact ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
    refine ⟨N.btu z a9M, ?_⟩
    rw [N.b1l z a9M, hz0]
    exact ⟨neg_neg_of_pos (inv_pos.mpr oSl), inv_pos.mpr oSl⟩
  aj0 := ⟨N.aj0.close.fOw N.epsilon_pos h (by norm_num)⟩
@[simp] theorem ae2E (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) : (N.dbk eta h jh).epsilon = eta := rfl
@[simp] theorem oSm (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) :
    (N.dbk eta h jh).center = N.center := rfl
@[simp] theorem ae2F (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) :
    (N.dbk eta h jh).scale = N.scale := rfl
@[simp] theorem vfl (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) :
    (N.dbk eta h jh).connection = N.connection := rfl
@[simp] theorem restrict_carrier (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) :
    (N.dbk eta h jh).carrier = N.region (-eta⁻¹) eta⁻¹ := rfl
@[simp] theorem ae2G (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) :
    (N.dbk eta h jh).lK = N.lK := rfl
@[simp] theorem ae2H (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) :
    (N.dbk eta h jh).cO = N.cO := rfl
@[simp] theorem ae2I (N : d9 g) (eta : ℝ)
    (h : N.epsilon ≤ eta) (jh : eta < 1 / 2) :
    (N.dbk eta h jh).dD = N.dD := rfl
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.nF.iG
variable {M : Type u} {X : Type v} [Qb M] [Qb X]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qc (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  {h : RiemannianMetric 3 X}
def cIo (e : Qj (𝓡 3) (𝓡 3) M X ∞)
    (N : d9 h) (q : aZ) (s : ℝ) :
    Qa ℝ (Fin 3) → M :=
  e.symm ∘ aqY N q s
def bTe (e : Qj (𝓡 3) (𝓡 3) M X ∞)
    (N : d9 h) (q : aZ) (s : ℝ) (p : M) :
    Qa ℝ (Fin 3) → Qa ℝ (Fin 3) :=
  (extChartAt (𝓡 3) p) ∘ cIo e N q s
def fha (e : Qj (𝓡 3) (𝓡 3) M X ∞)
    (N : d9 h) (q : aZ) (s : ℝ) (p : M) :
    Set (Qa ℝ (Fin 3)) :=
  bTg N q s ∩
    (cIo e N q s) ⁻¹' (extChartAt (𝓡 3) p).source
theorem jCz (N : d9 h)
    (q : aZ) (s : ℝ) {x : Qa ℝ (Fin 3)}
    (hx : x ∈ bTg N q s) :
    aqY N q s x ∈ N.carrier :=
  N.btu _ hx.2
omit [Qe (𝓡 3) ∞ M] in
theorem oSi
    (e : Qj (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (q : aZ) (s : ℝ)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ bTg N q s) :
    cIo e N q s x ∈ e.source :=
  e.map_target (w7 (jCz N q s hx))
omit [Qe (𝓡 3) ∞ M] in
theorem loe
    (e : Qj (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (q : aZ) (s : ℝ) :
    Qf (𝓡 3) (𝓡 3) ∞ (cIo e N q s)
      (bTg N q s) :=
  e.contMDiffOn_invFun.comp (dBS N q s)
    (fun _ hx => w7 (jCz N q s hx))
omit [Qe (𝓡 3) ∞ M] in
theorem fOt
    (e : Qj (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (q : aZ) (s : ℝ) (p : M) :
    IsOpen (fha e N q s p) :=
  (loe e N w7 q s).continuousOn.isOpen_inter_preimage
    (bTf N q s) (isOpen_extChartAt_source p)
omit [Qe (𝓡 3) ∞ M] in
theorem ifh
    (e : Qj (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (p : M)
    (hp : e.symm (N.cO (q, s)) ∈ (extChartAt (𝓡 3) p).source) :
    0 ∈ fha e N q s p := by
  refine ⟨cgq N q hs, ?_⟩
  change e.symm (aqY N q s 0) ∈ (extChartAt (𝓡 3) p).source
  rw [dRy]
  exact hp
theorem ifi
    (e : Qj (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (q : aZ) (s : ℝ) (p : M) :
    Qm ℝ ∞ (bTe e N q s p)
      (fha e N q s p) := by
  intro x hx
  have hw := (loe e N w7 q s).contMDiffAt
    ((bTf N q s).mem_nhds hx.1)
  have hc : Qn (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) p)
      (cIo e N q s x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source, mem_preimage] using hx.2)
  exact ((hc.comp x hw).contDiffAt).contDiffWithinAt
theorem oSg
    (gX : RiemannianMetric 3 X)
    (e : Qj (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (q : aZ) (s : ℝ) (p : M)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ fha e N q s p) :
    gX.c7 (aqY N q s) x =
      (gX.c7 (e ∘ (extChartAt (𝓡 3) p).symm)
        (bTe e N q s p x)).bilinearComp
          (fderiv ℝ (bTe e N q s p) x)
          (fderiv ℝ (bTe e N q s p) x) := by
  let c := extChartAt (𝓡 3) p
  let w := cIo e N q s
  let psi := bTe e N q s p
  have hU := fOt e N w7 q s p
  have aad := (ifi e N w7 q s p).contDiffAt
    (hU.mem_nhds hx)
  have a6y : Qn (𝓡 3) (𝓡 3) ∞ c.symm (psi x) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (c.map_source hx.2))
  have he : Qn (𝓡 3) (𝓡 3) ∞ e (c.symm (psi x)) := by
    have hinv : c.symm (psi x) = w x := c.left_inv hx.2
    rw [hinv]
    exact e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds
      (oSi e N w7 q s hx.1))
  have heq : (e ∘ c.symm) ∘ psi =ᶠ[𝓝 x] aqY N q s := by
    filter_upwards [hU.mem_nhds hx] with y hy
    change e (c.symm (c (w y))) = aqY N q s y
    rw [c.left_inv hy.2]
    exact e.right_inv (w7 (jCz N q s hy.1))
  calc
    gX.c7 (aqY N q s) x =
        gX.c7 ((e ∘ c.symm) ∘ psi) x :=
      (gX.esS₉₉ heq).symm
    _ = _ := gX.eO6
      ((he.comp (psi x) a6y).mdifferentiableAt (by simp))
      (aad.differentiableAt (by simp))
theorem oSf
    (g : RiemannianMetric 3 M)
    (e : Qj (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (q : aZ) (s : ℝ) (p : M)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ fha e N q s p) :
    g.c7 (cIo e N q s) x =
      (g.c7 (extChartAt (𝓡 3) p).symm
        (bTe e N q s p x)).bilinearComp
          (fderiv ℝ (bTe e N q s p) x)
          (fderiv ℝ (bTe e N q s p) x) := by
  exact g.u72 p
    ((loe e N w7 q s).contMDiffAt
      ((bTf N q s).mem_nhds hx.1)) hx.2
end PoincareMT.Proofs.nF.bFS
end
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qo M] [Qv M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem oQI
    (N N' : d9 g) (hsep : N.IsSeparating)
    (aiw : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N'.carrier)
    (adq : N.carrier ∩ N'.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
    ∃ H : M → ℝ,
      Continuous H ∧
      (∀ x ∈ N.carrier, H x = (N.dD x).2) ∧
      (∀ x ∈ connectedComponent N.center \ N.carrier,
        H x = -N.epsilon⁻¹ ∨ H x = N.epsilon⁻¹) ∧
      (∀ x ∈ N'.carrier, -N.epsilon⁻¹ / 2 < H x) ∧
      (∀ x ∈ N'.carrier \ N.carrier, H x = N.epsilon⁻¹) ∧
      (∀ x y : M,
        ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
          |H x - H y|) ≤ g.edist x y) ∧
      ∀ a b : ℝ, N.epsilon⁻¹ / 2 < a → a < b → b < N.epsilon⁻¹ →
        let U := N.carrier ∩ H ⁻¹' Iio b
        let V := N'.carrier ∩ H ⁻¹' Ioi a
        IsOpen U ∧ IsOpen V ∧
        U ∪ V = N.carrier ∪ N'.carrier ∧
        U ∩ V = N.region a b ∧
        U = N.region (-N.epsilon⁻¹) b := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  obtain ⟨a₀, b₀, ha₀, hb₀, _, _, _, _, _, hcover⟩ :=
    N.es2 hsep
  obtain ⟨H, hH, lU, abH, mo, _, hdist⟩ :=
    N.ePm hsep a₀ b₀ ha₀ hb₀
  have abY : ∀ x ∈ connectedComponent N.center \ N.carrier,
      H x = -N.epsilon⁻¹ ∨ H x = N.epsilon⁻¹ := by
    intro x hx
    rw [← hcover] at hx
    rcases hx.1 with (hn | hs) | hp
    · exact Or.inl (abH x ⟨hn, hx.2⟩)
    · exact False.elim (hx.2 (N.abQ hs))
    · exact Or.inr (mo x ⟨hp, hx.2⟩)
  let q₀ := (N.dD N.center).1
  let p := N.cO (q₀, 3 * N.epsilon⁻¹ / 4)
  have aVM : 3 * N.epsilon⁻¹ / 4 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    constructor <;> linarith
  have dBK : p ∈ N.carrier := N.acj ⟨mem_univ _, aVM⟩
  have c93 : (N.dD p).2 = 3 * N.epsilon⁻¹ / 4 := by
    exact congrArg Prod.snd (N.aon _ aVM)
  have feC : p ∈ N'.carrier := by
    apply aiw
    refine ⟨dBK, ?_, ?_⟩ <;> rw [c93] <;> linarith
  have fgP : N'.carrier ⊆ connectedComponent N.center := by
    intro x hx
    have hc := N'.aNT.subset_connectedComponent feC hx
    rwa [← connectedComponent_eq (N.a86 dBK)] at hc
  have hne : ∀ x ∈ N'.carrier, H x ≠ -N.epsilon⁻¹ / 2 := by
    intro x hx heq
    by_cases ajL : x ∈ N.carrier
    · have h := (adq ⟨ajL, hx⟩).2.1
      rw [← lU x ajL, heq] at h
      exact lt_irrefl _ h
    · rcases abY x ⟨fgP hx, ajL⟩ with hn | hp <;> linarith
  have hsign : ∀ x ∈ N'.carrier, -N.epsilon⁻¹ / 2 < H x := by
    intro x hx
    apply N'.aNT.isPreconnected.lt_of_ne hH.continuousOn hne _ hx
    refine ⟨p, feC, ?_⟩
    rw [lU p dBK, c93]
    linarith
  have jBX : ∀ x ∈ N'.carrier \ N.carrier, H x = N.epsilon⁻¹ := by
    intro x hx
    rcases abY x ⟨fgP hx.1, hx.2⟩ with hn | hp
    · have h := hsign x hx.1
      linarith
    · exact hp
  refine ⟨H, hH, lU, abY, hsign, jBX, hdist, ?_⟩
  intro a b ha hab hb
  dsimp only
  refine ⟨N.rO.inter (isOpen_Iio.preimage hH),
    N'.rO.inter (isOpen_Ioi.preimage hH), ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro x (hx | hx)
      · exact Or.inl hx.1
      · exact Or.inr hx.1
    · rintro x (hx | hx)
      · by_cases caF : H x < b
        · exact Or.inl ⟨hx, caF⟩
        · have cfY : b ≤ H x := le_of_not_gt caF
          have cRz : x ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
            refine ⟨hx, ?_, (N.aa3 x hx).2.2⟩
            rw [← lU x hx]
            linarith
          exact Or.inr ⟨aiw cRz, by change a < H x; linarith⟩
      · by_cases cfY : a < H x
        · exact Or.inr ⟨hx, cfY⟩
        · have caF : H x ≤ a := le_of_not_gt cfY
          have ajL : x ∈ N.carrier := by
            by_contra hnot
            have h := jBX x ⟨hx, hnot⟩
            linarith
          exact Or.inl ⟨ajL, by change H x < b; linarith⟩
  · ext x
    constructor
    · rintro ⟨⟨hx, hxb⟩, _, hxa⟩
      exact ⟨hx, by simpa only [mem_preimage, mem_Ioi, lU x hx] using hxa,
        by simpa only [mem_preimage, mem_Iio, lU x hx] using hxb⟩
    · intro hx
      have aUm : x ∈ N'.carrier :=
        aiw ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩
      exact ⟨⟨hx.1, by simpa only [mem_preimage, mem_Iio, lU x hx.1] using hx.2.2⟩,
        aUm, by simpa only [mem_preimage, mem_Ioi, lU x hx.1] using hx.2.1⟩
  · ext x
    constructor
    · rintro ⟨hx, hxb⟩
      exact ⟨hx, (N.aa3 x hx).2.1,
        by simpa only [mem_preimage, mem_Iio, lU x hx] using hxb⟩
    · intro hx
      exact ⟨hx.1, by simpa only [mem_preimage, mem_Iio, lU x hx.1] using hx.2.2⟩
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
noncomputable def baC :
    Module.Basis (Fin 3) ℝ (Qa ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finRotate 3).symm
theorem jB2 (i : Fin 3) :
    (RiemannianMetric.alu 2).symm (baC i) =
      oK i := by
  change (Poincare.EuclideanSpace.aYw (baC i),
    baC i 0) = _
  apply Prod.ext
  · ext j
    fin_cases i <;> fin_cases j <;>
      simp [baC, Module.Basis.reindex_apply, finRotate_apply,
        Poincare.EuclideanSpace.ieD,
        EuclideanSpace.basisFun_apply, oK]
  · fin_cases i <;>
      simp [baC, Module.Basis.reindex_apply, finRotate_apply,
        EuclideanSpace.basisFun_apply, oK]
theorem d9.vca :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qo M] [Qv M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ r : ℕ, r ≤ 2 → ∀ i j : Fin 3,
      ‖iteratedFDeriv ℝ r (fun x : Qa ℝ (Fin 3) =>
        vh N.azh
          (chartAt (Qa ℝ (Fin 2)) q)
          ((0, s) + (RiemannianMetric.alu 2).symm x) i j -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
          ((0, s) + (RiemannianMetric.alu 2).symm x) i j) 0‖ ≤
        C * N.epsilon := by
  obtain ⟨C, hC, hbound⟩ := vaL.{u}
  let T := (RiemannianMetric.alu 2).symm
  let K : ℝ := max 1 ‖T.toContinuousLinearMap‖
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨C * K ^ 2, mul_pos hC (pow_pos hKpos 2), ?_⟩
  intro M _ _ _ _ _ _ _ g N q s hs r hr i j
  let E := fun p => vh N.azh
    (chartAt (Qa ℝ (Fin 2)) q) p i j -
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j
  have hp : ‖T.toContinuousLinearMap‖ ^ r ≤ K ^ 2 := by
    calc
      _ ≤ K ^ r := by
        gcongr
        exact le_max_right _ _
      _ ≤ K ^ 2 := pow_le_pow_right₀ hK hr
  have aE3 := Poincare.Analysis.Calculus.fgZ
    T (fun p => E ((0, s) + p)) r (0 : Qa ℝ (Fin 3))
  change ‖iteratedFDeriv ℝ r (fun x => E ((0, s) + T x)) 0‖ ≤ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ r E (0, s)‖ * ‖T.toContinuousLinearMap‖ ^ r := by
      simpa only [Function.comp_def, map_zero, iteratedFDeriv_comp_add_left, add_zero]
        using aE3
    _ ≤ (C * N.epsilon) * K ^ 2 :=
      mul_le_mul (hbound N q hs r hr i j) hp
        (pow_nonneg (norm_nonneg _) r) (mul_nonneg hC.le N.epsilon_pos.le)
    _ = C * K ^ 2 * N.epsilon := by ring
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
theorem oQZ
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qo M] [Qv M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (N N' : d9 g) (hsep : N.IsSeparating)
    (f : aZ → ℝ) (hf : Qp f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (r7 : N'.lK =
      range (fun q : aZ => N.cO (q, f q))) :
    N'.IsSeparating := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  let q0 := (N.dD N.center).1
  obtain ⟨qm, _, hmax⟩ :=
    (isCompact_univ : Qk (univ : Set aZ)).exists_isMaxOn
      ⟨q0, mem_univ _⟩ hf.abs.continuousOn
  let a := max |f qm| (L / 4)
  let b := (a + L) / 2
  have ha : 0 < a := (by dsimp only [a]; exact lt_max_of_lt_right (by positivity))
  have haL : a < L := by
    apply max_lt (abs_lt.mpr (hdom qm))
    linarith
  have hab : a < b := by dsimp only [b]; linarith
  have hb : 0 < b := ha.trans hab
  have hbL : b < L := by dsimp only [b]; linarith
  have aDS (q : aZ) : |f q| ≤ a :=
    (hmax (mem_univ q)).trans (le_max_left _ _)
  let oF : ℝ → ℝ := fun s => Real.smoothTransition ((b - |s|) / (b - a))
  have alb : Qp oF :=
    Real.smoothTransition.continuous.comp
      ((continuous_const.sub continuous_abs).div_const (b - a))
  have fOd (s : ℝ) : 0 ≤ oF s ∧ oF s ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have dMX {s : ℝ} (hs : |s| ≤ a) : oF s = 1 := by
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  have jB5 {s : ℝ} (hs : b ≤ |s|) : oF s = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le)
  let K := N.cO '' (univ ×ˢ Icc (-b) b)
  have hK : IsCompact K := N.aOz (by change -L < -b; linarith) hbL
  have hKU : K ⊆ N.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact N.acj ⟨mem_univ _,
      (neg_lt_neg hbL).trans_le hz.2.1, hz.2.2.trans_lt hbL⟩
  have es7 {x : M} (hx : x ∈ N.carrier)
      (hs : |(N.dD x).2| ≤ b) : x ∈ K :=
    ⟨N.dD x, ⟨mem_univ _, abs_le.mp hs⟩, N.an7 hx⟩
  let G : M → ℝ := fun x => if x ∈ N.carrier then
    oF (N.dD x).2 * f (N.dD x).1 else 0
  have aoQ {x : M} (hx : x ∉ K) : G x = 0 := by
    by_cases hxU : x ∈ N.carrier
    · have hs : b ≤ |(N.dD x).2| := by
        exact (lt_of_not_ge (fun h => hx (es7 hxU h))).le
      simp only [G, if_pos hxU, jB5 hs, zero_mul]
    · simp only [G, if_neg hxU]
  have hG : Qp G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ N.carrier
    · have hc := N.afX.continuousOn.continuousAt
        (N.rO.mem_nhds hx)
      apply ((alb.continuousAt.comp hc.snd).mul
        (hf.continuousAt.comp hc.fst)).congr_of_eventuallyEq
      filter_upwards [N.rO.mem_nhds hx] with y hy
      simp only [G, if_pos hy]
      rfl
    · have hxK : x ∉ K := fun h => hx (hKU h)
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact aoQ hy
  obtain ⟨ieG, ieH, es8, dbe, _, _, _, _, _, hcover⟩ :=
    N.es2 hsep
  obtain ⟨H, hH, lU, aec, aeB, _, _⟩ :=
    N.ePm hsep ieG ieH es8 dbe
  let F : M → ℝ := fun x => H x - G x
  have hF : Qp F := hH.sub hG
  have oQ0 : N'.lK ⊆ N.carrier := by
    rw [r7]
    rintro x ⟨q, rfl⟩
    exact N.acj ⟨mem_univ _, hdom q⟩
  have hzero {x : M} (hx : x ∈ connectedComponent N.center) :
      F x = 0 ↔ x ∈ N'.lK := by
    by_cases hxU : x ∈ N.carrier
    · have hFx : F x = (N.dD x).2 -
          oF (N.dD x).2 * f (N.dD x).1 := by
        simp only [F, G, if_pos hxU, lU x hxU]
      rw [hFx, sub_eq_zero, r7]
      constructor
      · intro hs
        have ca2 : |(N.dD x).2| ≤ a := by
          calc
            _ = |oF (N.dD x).2| * |f (N.dD x).1| := by
              conv_lhs => rw [hs]
              exact abs_mul _ _
            _ ≤ |f (N.dD x).1| := by
              rw [abs_of_nonneg (fOd _).1]
              nlinarith [(fOd (N.dD x).2).2,
                abs_nonneg (f (N.dD x).1)]
            _ ≤ a := aDS _
        rw [dMX ca2, one_mul] at hs
        refine ⟨(N.dD x).1, ?_⟩
        change N.cO ((N.dD x).1,
          f (N.dD x).1) = x
        rw [← hs]
        exact N.an7 hxU
      · rintro ⟨q, rfl⟩
        rw [N.aon (q, f q) (hdom q), dMX (aDS q), one_mul]
    · have hGx : G x = 0 := by simp only [G, if_neg hxU]
      have hHx : H x = -L ∨ H x = L := by
        rw [← hcover] at hx
        rcases hx with (hxA | hxS) | hxB
        · exact Or.inl (aec x ⟨hxA, hxU⟩)
        · exact False.elim (hxU (N.abQ hxS))
        · exact Or.inr (aeB x ⟨hxB, hxU⟩)
      have hFn : F x ≠ 0 := by
        dsimp only [F]
        rw [hGx, sub_zero]
        rcases hHx with h | h <;> rw [h] <;> linarith
      exact iff_of_false hFn (fun hs => hxU (oQ0 hs))
  have xO : connectedComponent N'.center = connectedComponent N.center :=
    (connectedComponent_eq
      (N.a86 (oQ0 N'.aay))).symm
  have aAW (s : ℝ) (hs : s ∈ Ioo (-L) L) (hsb : b ≤ |s|) :
      N.cO (q0, s) ∈ connectedComponent N.center ∧
        F (N.cO (q0, s)) = s := by
    have hx : N.cO (q0, s) ∈ N.carrier :=
      N.acj ⟨mem_univ _, hs⟩
    refine ⟨N.a86 hx, ?_⟩
    simp only [F, G, if_pos hx, lU _ hx,
      N.aon (q0, s) hs, jB5 hsb, zero_mul, sub_zero]
  have hpos := aAW b ⟨by linarith, hbL⟩ (by rw [abs_of_pos hb])
  have hneg := aAW (-b) ⟨by linarith, by linarith⟩ (by rw [abs_neg, abs_of_pos hb])
  have ieI : N.cO (q0, b) ∈
      connectedComponent N.center \ N'.lK := by
    refine ⟨hpos.1, ?_⟩
    intro h
    have hz := (hzero hpos.1).mpr h
    rw [hpos.2] at hz
    exact hb.ne' hz
  have bS9 : N.cO (q0, -b) ∈
      connectedComponent N.center \ N'.lK := by
    refine ⟨hneg.1, ?_⟩
    intro h
    have hz := (hzero hneg.1).mpr h
    rw [hneg.2] at hz
    linarith
  change (connectedComponent N'.center \ N'.lK).Nonempty ∧
    ¬ IsConnected (connectedComponent N'.center \ N'.lK)
  rw [xO]
  refine ⟨⟨_, ieI⟩, ?_⟩
  intro hconn
  have hne : ∀ x ∈ connectedComponent N.center \ N'.lK, F x ≠ 0 :=
    fun x hx hz => hx.2 ((hzero hx.1).mp hz)
  have hp : 0 < F (N.cO (q0, b)) := by rw [hpos.2]; exact hb
  have hn := hconn.isPreconnected.lt_of_ne hF.continuousOn hne
    ⟨_, ieI, hp⟩ bS9
  rw [hneg.2] at hn
  linarith
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qo M] [Qv M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem jBY
    (N : d9 g) (hsep : N.IsSeparating)
    {t : ℝ} (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ a b : M,
      a ∈ N.region (-N.epsilon⁻¹) t ∧
      b ∈ N.region t N.epsilon⁻¹ ∧
      let S := range (fun q : aZ => N.cO (q, t))
      let A := connectedComponentIn Sᶜ a
      let B := connectedComponentIn Sᶜ b
      N.region (-N.epsilon⁻¹) t ⊆ A ∧
      N.region t N.epsilon⁻¹ ⊆ B ∧
      A ≠ B ∧
      frontier A = S ∧ frontier B = S ∧
      A ∪ S ∪ B = connectedComponent N.center := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  obtain ⟨a₀, b₀, ha₀, hb₀, _, _, _, _, _, hcover⟩ :=
    N.es2 hsep
  obtain ⟨H, hH, lU, abH, mo, _, _⟩ :=
    N.ePm hsep a₀ b₀ ha₀ hb₀
  have abY : ∀ x ∈ connectedComponent N.center \ N.carrier,
      H x = -N.epsilon⁻¹ ∨ H x = N.epsilon⁻¹ := by
    intro x hx
    rw [← hcover] at hx
    rcases hx.1 with (hn | hs) | hp
    · exact Or.inl (abH x ⟨hn, hx.2⟩)
    · exact False.elim (hx.2 (N.abQ hs))
    · exact Or.inr (mo x ⟨hp, hx.2⟩)
  let S := range (fun q : aZ => N.cO (q, t))
  have bzF {x : M} : x ∈ S ↔ x ∈ N.carrier ∧ (N.dD x).2 = t := by
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨N.acj ⟨mem_univ _, ht⟩,
        congrArg Prod.snd (N.aon _ ht)⟩
    · rintro ⟨hx, he⟩
      refine ⟨(N.dD x).1, ?_⟩
      rw [← he]
      exact N.an7 hx
  have oW {x : M} (hx : x ∈ connectedComponent N.center) (he : H x = t) : x ∈ S := by
    by_cases hxc : x ∈ N.carrier
    · exact bzF.mpr ⟨hxc, (lU x hxc).symm.trans he⟩
    · rcases abY x ⟨hx, hxc⟩ with hn | hp
      · exact False.elim (ne_of_lt ht.1 (hn.symm.trans he))
      · exact False.elim (ne_of_gt ht.2 (hp.symm.trans he))
  let r := min (t + N.epsilon⁻¹) (N.epsilon⁻¹ - t) / 2
  have hmin : 0 < min (t + N.epsilon⁻¹) (N.epsilon⁻¹ - t) :=
    lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hr : 0 < r := half_pos hmin
  have hlo : -N.epsilon⁻¹ < t - r := by
    have hm := min_le_left (t + N.epsilon⁻¹) (N.epsilon⁻¹ - t)
    dsimp only [r]
    linarith
  have hhi : t + r < N.epsilon⁻¹ := by
    have hm := min_le_right (t + N.epsilon⁻¹) (N.epsilon⁻¹ - t)
    dsimp only [r]
    linarith
  have hshift (s : Ioo (-r) r) : t + (s : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    constructor <;> linarith [s.property.1, s.property.2]
  let V := N.region (t - r) (t + r)
  let e : (aZ × Ioo (-r) r) ≃ₜ V :=
    { toFun := fun z => ⟨N.cO (z.1, t + (z.2 : ℝ)), by
        refine ⟨N.acj ⟨mem_univ _, hshift z.2⟩, ?_, ?_⟩
        · rw [N.aon _ (hshift z.2)]
          dsimp only
          linarith [z.2.property.1]
        · rw [N.aon _ (hshift z.2)]
          dsimp only
          linarith [z.2.property.2]⟩
      invFun := fun x => ((N.dD x).1,
        ⟨(N.dD x).2 - t, by
          constructor <;> linarith [x.property.2.1, x.property.2.2]⟩)
      left_inv := by
        intro z
        apply Prod.ext
        · change (N.dD (N.cO (z.1, t + (z.2 : ℝ)))).1 = z.1
          exact congrArg Prod.fst
            (N.aon (z.1, t + (z.2 : ℝ)) (hshift z.2))
        · apply Subtype.ext
          change (N.dD (N.cO (z.1, t + (z.2 : ℝ)))).2 - t = _
          rw [N.aon _ (hshift z.2)]
          dsimp only
          ring
      right_inv := by
        intro x
        apply Subtype.ext
        change N.cO ((N.dD x).1,
          t + ((N.dD x).2 - t)) = x
        rw [show t + ((N.dD x).2 - t) = (N.dD x).2 by ring]
        exact N.an7 x.property.1
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply N.acz.continuousOn.comp_continuous
        · exact continuous_fst.prodMk (continuous_const.add
            (continuous_subtype_val.comp continuous_snd))
        · intro z
          exact ⟨mem_univ _, hshift z.2⟩
      continuous_invFun := by
        have hc : Continuous (fun x : V => N.dD x) :=
          N.afX.continuousOn.comp_continuous continuous_subtype_val
            (fun x => x.property.1)
        exact hc.fst.prodMk ((hc.snd.sub continuous_const).subtype_mk _) }
  have agO : range (fun q : aZ =>
      (e (q, ⟨0, neg_lt_zero.mpr hr, hr⟩) : M)) = S := by
    change range (fun q : aZ => N.cO (q, t + 0)) =
      range (fun q : aZ => N.cO (q, t))
    simp only [add_zero]
  let oRf := (fun z => (e z : M)) '' {z | (z.2 : ℝ) < 0}
  let d8d := (fun z => (e z : M)) '' {z | 0 < (z.2 : ℝ)}
  have aec : IsConnected oRf := Poincare.Topology.gxY hr e
  have aeB : IsConnected d8d := Poincare.Topology.gxZ hr e
  have oRg : oRf ⊆ N.region (-N.epsilon⁻¹) t := by
    rintro x ⟨z, hz, rfl⟩
    refine ⟨(e z).property.1, (N.aa3 _ (e z).property.1).2.1, ?_⟩
    change (N.dD (N.cO (z.1, t + (z.2 : ℝ)))).2 < t
    rw [N.aon _ (hshift z.2)]
    dsimp only
    change (z.2 : ℝ) < 0 at hz
    linarith
  have oRh : d8d ⊆ N.region t N.epsilon⁻¹ := by
    rintro x ⟨z, hz, rfl⟩
    refine ⟨(e z).property.1, ?_, (N.aa3 _ (e z).property.1).2.2⟩
    change t < (N.dD (N.cO (z.1, t + (z.2 : ℝ)))).2
    rw [N.aon _ (hshift z.2)]
    dsimp only
    change 0 < (z.2 : ℝ) at hz
    linarith
  have jCe (a b : ℝ) (hab : a < b)
      (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) : IsConnected (N.region a b) := by
    have hdom : univ ×ˢ Ioo a b ⊆ N.acG := by
      rintro z ⟨_, hz⟩
      exact ⟨mem_univ _, ha.trans_lt hz.1, hz.2.trans_le hb⟩
    have heq : N.cO '' (univ ×ˢ Ioo a b) = N.region a b := by
      apply Subset.antisymm
      · rintro x ⟨z, hz, rfl⟩
        refine ⟨N.acj (hdom hz), ?_⟩
        simpa only [N.aon z (hdom hz).2, mem_Ioo] using hz.2
      · intro x hx
        exact ⟨N.dD x, ⟨mem_univ _, hx.2⟩, N.an7 hx.1⟩
    rw [← heq]
    exact (isConnected_univ.prod (isConnected_Ioo hab)).image _
      (N.acz.continuousOn.mono hdom)
  obtain ⟨a, dbb⟩ := aec.nonempty
  obtain ⟨b, gx8⟩ := aeB.nonempty
  have ha := oRg dbb
  have hb := oRh gx8
  have fOj : N.region (-N.epsilon⁻¹) t ⊆ Sᶜ := by
    intro x hx hxS
    exact ne_of_lt hx.2.2 (bzF.mp hxS).2
  have d8c : N.region t N.epsilon⁻¹ ⊆ Sᶜ := by
    intro x hx hxS
    exact ne_of_gt hx.2.1 (bzF.mp hxS).2
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ b
  have bW3 : N.region (-N.epsilon⁻¹) t ⊆ A :=
    (jCe _ _ ht.1 le_rfl ht.2.le).isPreconnected.subset_connectedComponentIn ha fOj
  have cAe : N.region t N.epsilon⁻¹ ⊆ B :=
    (jCe _ _ ht.2 ht.1.le le_rfl).isPreconnected.subset_connectedComponentIn hb d8c
  have hAc : IsConnected A := isConnected_connectedComponentIn_iff.mpr (fOj ha)
  have hAS : A ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hBS : B ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hAK : A ⊆ connectedComponent N.center := by
    intro x hx
    have hc := hAc.subset_connectedComponent (bW3 ha) hx
    rwa [← connectedComponent_eq (N.a86 ha.1)] at hc
  have hne : A ≠ B := by
    intro heq
    have kO : ∀ x ∈ A, H x ≠ t := by
      intro x hx he
      exact hAS hx (oW (hAK hx) he)
    have hsign : t < H a := hAc.isPreconnected.lt_of_ne hH.continuousOn kO
      ⟨b, heq.symm ▸ cAe hb, by rw [lU b hb.1]; exact hb.2.1⟩ (bW3 ha)
    rw [lU a ha.1] at hsign
    exact (not_lt_of_gt ha.2.2) hsign
  have cW : S ⊆ frontier A ∩ frontier B := by
    intro x hx
    obtain ⟨q, rfl⟩ := agO.symm ▸ hx
    have hn := Poincare.Topology.gx0 hr e q
    have hp := Poincare.Topology.gx1 hr e q
    refine ⟨⟨closure_mono (oRg.trans bW3) hn, ?_⟩,
      ⟨closure_mono (oRh.trans cAe) hp, ?_⟩⟩
    · intro hi
      exact hAS (interior_subset hi) (agO ▸ mem_range_self q)
    · intro hi
      exact hBS (interior_subset hi) (agO ▸ mem_range_self q)
  have a7r := Poincare.Topology.jB7 hr (N.a5F _ _) e
    (a := a) (b := b)
  dsimp only at a7r
  rw [agO] at a7r
  have hout := a7r (fOj ha) (d8c hb) hne cW
  refine ⟨a, b, ha, hb, bW3, cAe, hne, hout.1, hout.2.1, ?_⟩
  exact hout.2.2.2.2.trans
    (connectedComponent_eq (N.a86 ha.1)).symm
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
noncomputable def dBF :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun := fun z => (z.1, -z.2)
  invFun := fun z => (z.1, -z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  contMDiff_toFun := contMDiff_fst.prodMk
    (contDiff_neg.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk
    (contDiff_neg.contMDiff.comp contMDiff_snd)
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem vbe
    (g : RiemannianMetric 3 M) (a : ℝ) (f : e8 → M)
    (q : aZ) (p : n6)
    (hf : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f
      ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, -p.2))
    (i j : Fin 3) :
    vh
        (fun z v w => a * oP g
          (fun y => f (dBF y)) z v w)
        (chartAt (Qa ℝ (Fin 2)) q) p i j =
      bfM i * bfM j *
        vh
          (fun z v w => a * oP g f z v w)
          (chartAt (Qa ℝ (Fin 2)) q)
          (bCM p) i j := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let ψ : n6 → e8 := fun y => (c.symm y.1, y.2)
  let F : n6 → M := f ∘ ψ
  let J := bCM
  have hρ : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      dBF (ψ p) :=
    dBF.contMDiff.mdifferentiable (by simp) _
  have hfr : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (fun z => f (dBF z)) (ψ p) := hf.comp (ψ p) hρ
  have hF : Qi 𝓘(ℝ, n6) (𝓡 3) F (J p) :=
    hf.comp (J p) ((byl q).mdifferentiable (by simp) _)
  change a * vh
      (oP g (fun z => f (dBF z))) c p i j =
    bfM i * bfM j *
      (a * vh (oP g f) c (J p) i j)
  rw [dRk g q _ p hfr i j,
    dRk g q f (J p) hf i j]
  change a * g.inner (F (J p))
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (F ∘ J) p
        (oK i))
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (F ∘ J) p
        (oK j)) =
    bfM i * bfM j *
      (a * g.inner (F (J p))
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) F (J p)
          (oK i))
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) F (J p)
          (oK j)))
  have hD (v : n6) :
      mfderiv 𝓘(ℝ, n6) (𝓡 3) (F ∘ J) p v =
        mfderiv 𝓘(ℝ, n6) (𝓡 3) F (J p) (J v) := by
    rw [mfderiv_comp_apply p hF J.mdifferentiableAt, J.mfderiv_eq]
    rfl
  rw [hD, hD]
  simp only [J,
    oQs, map_smul, smul_apply, smul_eq_mul]
  ring
theorem es0.iek
    {g : RiemannianMetric 3 M} {epsilon scale : ℝ} {f : e8 → M}
    (h : es0 g epsilon scale f)
    (hf : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)) :
    es0 g epsilon scale
      (fun z => f (dBF z)) := by
  refine ⟨h.close.iek ?_⟩
  intro q p hp i j
  have hmem : ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, -p.2) ∈
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ : Set e8) := by
    refine ⟨mem_univ _, ?_⟩
    constructor <;> linarith [hp.2.1, hp.2.2]
  exact vbe g (scale⁻¹ ^ 2)
    f q p ((hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)).mdifferentiableAt
      (by simp)) i j
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem oQx
    (N N' : d9 g) {t : ℝ} (ht : t ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hsub : ∀ q : aZ, N'.cO (q, t) ∈ N.carrier)
    (hlocal : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
      (fun q : aZ => (N.dD (N'.cO (q, t))).1)) :
    ∃ h : aZ → ℝ, Qw (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
      range (fun q => N.cO (q, h q)) =
        range (fun q => N'.cO (q, t)) := by
  let : SimplyConnectedSpace aZ :=
    Poincare.Topology.eG2 (n := 2) (by norm_num)
  let F : aZ → aZ :=
    fun q => (N.dD (N'.cO (q, t))).1
  let e := Poincare.Geometry.Manifold.g59
    (n := 0) F hlocal
  have he (q : aZ) : e q = F q := rfl
  let p : aZ → M := fun q => N'.cO (e.symm q, t)
  have hp : Qw (𝓡 2) (𝓡 3) ∞ p :=
    (N'.lmA ht).contMDiff.comp e.symm.contMDiff
  have jU : Qw (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q => N.dD (p q)) :=
    N.afX.comp_contMDiff hp (fun q => hsub (e.symm q))
  let h : aZ → ℝ := fun q => (N.dD (p q)).2
  have hh : Qw (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := contMDiff_snd.comp jU
  have hdom (q : aZ) : h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 (p q) (hsub (e.symm q))).2
  have hfst (q : aZ) : (N.dD (p q)).1 = q :=
    (he (e.symm q)).symm.trans (e.apply_symm_apply q)
  have r7 (q : aZ) : N.cO (q, h q) = p q := by
    calc
      N.cO (q, h q) = N.cO (N.dD (p q)) :=
        congrArg N.cO
          (show (q, h q) = N.dD (p q) from Prod.ext (hfst q).symm rfl)
      _ = p q := N.aif (hsub (e.symm q))
  refine ⟨h, hh, hdom, ?_⟩
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨e.symm q, (r7 q).symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨e q, ?_⟩
    change N.cO (e q, h (e q)) = N'.cO (q, t)
    rw [r7]
    simp only [p, e.symm_apply_apply]
theorem vbj
    (N N' : d9 g) {t : ℝ} (ht : t ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hsub : ∀ q : aZ, N'.cO (q, t) ∈ N.carrier)
    (hlocal : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
      (fun q : aZ => (N.dD (N'.cO (q, t))).1)) :
    at2 N.carrier N.lK
      (range (fun q => N'.cO (q, t))) := by
  obtain ⟨h, hsmooth, hdom, hrange⟩ :=
    N.oQx N' ht hsub hlocal
  have hi := N.jBI (fun _ => 0) h contMDiff_const hsmooth
    (fun _ => N.dRj) hdom
  change at2 N.carrier (range (fun q => N.cO (q, 0))) _ at hi
  rwa [N.cRx, hrange] at hi
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u v
namespace PoincareMT.nF
theorem vfW
    (F : uO.{u}) {ι : Type v} (b : ι → F.alS)
    (t : ℝ) (ht : ∀ i, t ∈ (F.box (b i)).interval)
    (J : Set ℝ) (hJF : J ⊆ F.interval)
    (hJ : ∀ s ∈ J, ∀ i, s ∈ (F.box (b i)).interval)
    (γ : ℝ → (F.slice t).carrier) (hγ : Qw 𝓘(ℝ) (𝓡 3) 1 γ)
    (himage : MapsTo γ (Icc 0 1) (range (dnJ F b t ht))) :
    Qp (fun s : J => (F.metric s.val).pathELength
      (cgr F b t s.val ht (hJ _ s.property) (hJF s.property) ∘ γ) 0 1) := by
  let speed : J → ℝ → ℝ := fun s v =>
    (F.metric s.val).cV
      (cgr F b t s.val ht (hJ _ s.property) (hJF s.property) (γ v))
      (jV
        (cgr F b t s.val ht (hJ _ s.property) (hJF s.property) ∘ γ) v)
  have oM : Ql (Function.uncurry speed)
      (univ ×ˢ (γ ⁻¹' range (dnJ F b t ht))) :=
    vhl F b t ht J hJF hJ γ hγ
  have vho : Qp (fun z : J × unitInterval => speed z.1 z.2.val) :=
    oM.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, himage z.2.property⟩)
  have bED : Qp (fun s : J => ∫ v : unitInterval, speed s v.val) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k := univ) isCompact_univ
    · rw [univ_prod_univ]
      convert vho.continuousOn using 1
      funext z
      rfl
    · simp
  have uj (s : J) : (F.metric s.val).pathELength
        (cgr F b t s.val ht (hJ _ s.property) (hJF s.property) ∘ γ) 0 1 =
      ENNReal.ofReal (∫ v : unitInterval, speed s v.val) := by
    rw [RiemannianMetric.aUb,
      integral_subtype measurableSet_Icc]
    have sO : Ql (speed s) (Icc (0 : ℝ) 1) :=
      oM.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => ⟨mem_univ _, himage hv⟩)
    have hi := sO.integrableOn_compact (μ := volume) isCompact_Icc
    symm
    exact ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
  exact (ENNReal.continuous_ofReal.comp bED).congr (fun s => (uj s).symm)
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
open iG
private abbrev E := Qa ℝ (Fin 3)
private abbrev E2 := Qa ℝ (Fin 2)
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩
private theorem bVK (q : aZ) :
    (chartAt E2 q).target = univ := by
  change (stereographic' 2 (-q)).target = univ
  exact stereographic'_target (-q)
def c04 (q : aZ) (s : ℝ) :
    OpenPartialHomeomorph E e8 :=
  ((avt.toHomeomorph.trans
      (Homeomorph.addRight (0, s))).toOpenPartialHomeomorph).trans
    ((chartAt E2 q).symm.prod (OpenPartialHomeomorph.refl ℝ))
theorem loy (q : aZ) (s : ℝ) (x : E) :
    c04 q s x =
      bfN q (awU s x) := rfl
theorem jCO (q : aZ) (s : ℝ) :
    (c04 q s).source = univ := by
  ext x
  change (x ∈ (univ : Set E) ∧
    (awU s x).1 ∈ (chartAt E2 q).target ∧
    (awU s x).2 ∈ (univ : Set ℝ)) ↔ x ∈ (univ : Set E)
  simp only [bVK, mem_univ, and_self]
theorem vgr (q : aZ) (s : ℝ) :
    c04 q s 0 = (q, s) := by
  rw [loy, cAM]
  change ((chartAt E2 q).symm 0, s) = (q, s)
  rw [← PoincareMT.Proofs.nF.aUz.aLa q,
    (chartAt E2 q).left_inv (mem_chart_source _ q)]
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
private def vgs (N : d9 g) :
    OpenPartialHomeomorph e8 M where
  toFun := N.cO
  invFun := N.dD
  source := univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
  target := N.carrier
  map_source' z hz := N.btu z hz.2
  map_target' x hx := N.aa3 x hx
  left_inv' z hz := N.b1l z hz.2
  right_inv' _ hx := N.aif hx
  continuousOn_toFun := N.acz.continuousOn
  continuousOn_invFun := N.afX.continuousOn
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := N.rO
def dnO (N : d9 g) (q : aZ) (s : ℝ) :
    OpenPartialHomeomorph E M :=
  (c04 q s).trans (vgs N)
theorem gyq (N : d9 g) (q : aZ) (s : ℝ) :
    (dnO N q s).source = bTg N q s := by
  rw [dnO, OpenPartialHomeomorph.trans_source,
    jCO, univ_inter]
  ext x
  change (c04 q s x ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ↔
    (awU s x ∈
      (chartAt E2 q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
  rw [loy, bVK]
  rfl
theorem jCP (N : d9 g) (q : aZ) (s : ℝ) :
    Qf (𝓡 3) (𝓡 3) ∞ (dnO N q s)
      (dnO N q s).source := by
  rw [gyq]
  exact dBS N q s
theorem loz (N : d9 g)
    (q : aZ) (s : ℝ) :
    Qf (𝓡 3) (𝓡 3) ∞ (dnO N q s).symm
      (dnO N q s).target := by
  let e := dnO N q s
  intro y hy
  have hx : e.symm y ∈ e.source := e.map_target hy
  have hx' : e.symm y ∈ bTg N q s := by
    simpa only [e, gyq] using hx
  have hf : Qn (𝓡 3) (𝓡 3) ∞ e (e.symm y) :=
    (jCP N q s).contMDiffAt (e.open_source.mem_nhds hx)
  have hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e (e.symm y)) :=
    (fhc N q s hx').bijective
  have hi : Qn (𝓡 3) (𝓡 3) ∞ e.symm (e (e.symm y)) := by
    apply Poincare.cxZ hf hbij
    filter_upwards [e.open_source.mem_nhds hx] with x hx
    exact e.left_inv hx
  rw [e.right_inv hy] at hi
  exact hi.contMDiffWithinAt
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nF
private theorem vhI {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : Ql f (Icc a b))
    (ha : f a < c) (hb : c ≤ f b) :
    ∃ s ∈ Icc a b, f s = c ∧ ∀ t ∈ Ico a s, f t < c := by
  let K : Set ℝ := Icc a b ∩ f ⁻¹' {c}
  have hclosed : IsClosed K :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : Qk K :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨s₀, hs₀, d3H⟩ := intermediate_value_Icc hab hf ⟨ha.le, hb⟩
  have hnonempty : K.Nonempty := ⟨s₀, hs₀, d3H⟩
  obtain ⟨s, hs, asM⟩ := hcompact.exists_isLeast hnonempty
  refine ⟨s, hs.1, hs.2, ?_⟩
  intro t ht
  by_contra h
  have hft : c ≤ f t := le_of_not_gt h
  have hsubset : Icc a t ⊆ Icc a b :=
    Icc_subset_Icc le_rfl (ht.2.le.trans hs.1.2)
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc ht.1 (hf.mono hsubset) ⟨ha.le, hft⟩
  have hsv : s ≤ v := asM ⟨hsubset hv, heq⟩
  exact (not_lt_of_ge hsv) (hv.2.trans_lt ht.2)
theorem vhJ {f : ℝ → ℝ} {a b low high : ℝ}
    (hab : a ≤ b) (hf : Ql f (Icc a b))
    (ha : f a < low) (ao2 : low < high) (hb : high < f b) :
    ∃ s t : ℝ, a < s ∧ s < t ∧ t < b ∧ f s = low ∧ f t = high ∧
      ∀ v ∈ Icc s t, f v ∈ Icc low high := by
  obtain ⟨t, ht, a2E, aeP⟩ :=
    vhI hab hf (ha.trans ao2) hb.le
  have hsubset : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  obtain ⟨s, hs, b56, aw7⟩ :=
    gxA ht.1 (hf.mono hsubset) ha.le
      (by simpa only [a2E] using ao2)
  have has : a < s := by
    by_contra h
    have hsa : s = a := le_antisymm (le_of_not_gt h) hs.1
    rw [hsa] at b56
    exact (ne_of_lt ha) b56
  have hst : s < t := by
    by_contra h
    have hst' : s = t := le_antisymm hs.2 (le_of_not_gt h)
    rw [hst', a2E] at b56
    exact (ne_of_lt ao2) b56.symm
  have htb : t < b := by
    by_contra h
    have htb' : t = b := le_antisymm ht.2 (le_of_not_gt h)
    rw [htb'] at a2E
    exact (ne_of_lt hb) a2E.symm
  refine ⟨s, t, has, hst, htb, b56, a2E, ?_⟩
  intro v hv
  constructor
  · rcases eq_or_lt_of_le hv.1 with hvs | hvs
    · simpa only [← hvs] using b56.ge
    · exact (aw7 v ⟨hvs, hv.2⟩).le
  · rcases eq_or_lt_of_le hv.2 with hvt | hvt
    · simpa only [hvt] using a2E.le
    · exact (aeP v ⟨hs.1.trans hv.1, hvt⟩).le
theorem vhK {f : ℝ → ℝ} {a b B Q : ℝ}
    (hab : a ≤ b) (hf : Ql f (Icc a b))
    (hB : 2 ≤ B) (hQ : 0 < Q) (ha : f a ≤ 8 * Q)
    (hb : 32 * B ^ 2 * Q < f b) :
    ∃ s t : ℝ, a < s ∧ s < t ∧ t < b ∧
      f s = 16 * B * Q ∧ f t = f b / (2 * B) ∧
      ∀ v ∈ Icc s t, f v ∈ Icc (16 * B * Q) (f b / (2 * B)) := by
  have am1 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hden : 0 < 2 * B := mul_pos (by norm_num) am1
  have hstart : f a < 16 * B * Q :=
    ha.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hB]) hQ)
  have ao2 : 16 * B * Q < f b / (2 * B) := by
    apply (lt_div_iff₀ hden).mpr
    calc
      16 * B * Q * (2 * B) = 32 * B ^ 2 * Q := by ring
      _ < f b := hb
  have hfb : 0 < f b := lt_trans (by positivity) hb
  have j6 : f b / (2 * B) < f b :=
    div_lt_self hfb (by linarith only [hB])
  exact vhJ hab hf hstart ao2 j6
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
universe u
namespace PoincareMT.nF.iG
open PoincareMT.Proofs.nF.aUz
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem vt3 (v : Qa ℝ (Fin 3)) :
    ‖(avt v).1‖ ^ 2 +
        (avt v).2 ^ 2 = ‖v‖ ^ 2 := by
  simp [fhh, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_three]
theorem jCC (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : Qa ℝ (Fin 3)) :
    (1 - N.epsilon) * ‖v‖ ^ 2 ≤ bmL N q s 0 v v ∧
      bmL N q s 0 v v ≤ 2 * (1 + N.epsilon) * ‖v‖ ^ 2 := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let z : e8 := (c.symm 0, s)
  let w : n6 :=
    (mfderiv (𝓡 2) (𝓡 2) c.symm 0 (avt v).1,
      (avt v).2)
  have hcoef : bmL N q s 0 v v =
      N.scale⁻¹ ^ 2 * oP g N.cO z w w := by
    change N.scale⁻¹ ^ 2 * g.inner _
        (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) 0 v)
        (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) 0 v) = _
    rw [d8k N q s
      (cgq N q hs)]
    dsimp only [aqY]
    erw [cAM]
    rfl
  have acN := loi q
    (avt v).1 (avt v).1
  dsimp only at acN
  erw [aLa] at acN
  have oq : a1I z w w =
      2 * ‖(avt v).1‖ ^ 2 +
        (avt v).2 ^ 2 := by
    dsimp only [a1I, ada, z, w, c]
    erw [acN, real_inner_self_eq_norm_sq]
    ring
  have hN := N.lsW z hs w
  rw [← hcoef, oq] at hN
  have hnorm := vt3 v
  have fO := sq_nonneg ‖(avt v).1‖
  have hlast := sq_nonneg (avt v).2
  constructor
  · exact (mul_le_mul_of_nonneg_left (by nlinarith only [hnorm, fO])
      (by linarith [N.aiJ] : 0 ≤ 1 - N.epsilon)).trans hN.1
  · calc
      _ ≤ (1 + N.epsilon) * (2 * ‖v‖ ^ 2) := hN.2.trans
        (mul_le_mul_of_nonneg_left (by nlinarith only [hnorm, hlast])
          (by linarith [N.epsilon_pos] : 0 ≤ 1 + N.epsilon))
      _ = _ := by ring
theorem ifj (N : d9 g)
    (Q : ℝ) (hQ : 0 < Q) (q : aZ) (s : ℝ)
    (x : Qa ℝ (Fin 3)) :
    RiemannianMetric.c7 (M13.ado g Q hQ)
        (aqY N q s) x =
      (Q * N.scale ^ 2) • bmL N q s x := by
  have jg : N.scale ^ 2 * N.scale⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ N.iO.ne', one_pow]
  ext v w
  change Q * g.c7 (aqY N q s) x v w =
    (Q * N.scale ^ 2) * (N.scale⁻¹ ^ 2 *
      g.c7 (aqY N q s) x v w)
  rw [mul_assoc Q (N.scale ^ 2), ← mul_assoc (N.scale ^ 2), jg, one_mul]
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.nF.iG
open PoincareMT.aaI PoincareMT.Proofs.nF.aUz
private abbrev CE := Qa ℝ (Fin 3)
private abbrev cAO := aaT 3
local instance : Qg cAO := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qh ℝ cAO := ContinuousLinearMap.toNormedSpace
private abbrev cAP := CE →L[ℝ] cAO
local instance : Qg cAP := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qh ℝ cAP := ContinuousLinearMap.toNormedSpace
private abbrev dnL := CE →L[ℝ] cAP
local instance : Qg dnL := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qh ℝ dnL := ContinuousLinearMap.toNormedSpace
def a6M : CE →L[ℝ] Qa ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ).comp
    avt.toContinuousLinearMap
def etm : CE →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ).comp
    avt.toContinuousLinearMap
def cgs (x : CE) : aaT 3 :=
  (2 * bkL (a6M x)) •
      (innerSL ℝ).bilinearComp a6M a6M +
    (innerSL ℝ).bilinearComp etm etm
theorem ifu (x v w : CE) :
    cgs x v w =
      2 * bkL (avt x).1 *
        inner ℝ (avt v).1 (avt w).1 +
      (avt v).2 * (avt w).2 := by
  simp [cgs, a6M, etm,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, mul_comm]
theorem fOA :
    Qu ℝ ∞ cgs := by
  exact (contDiff_const.mul
    (lok.comp a6M.contDiff)).smul
      contDiff_const |>.add contDiff_const
theorem vtB
    (q : aZ) (s : ℝ) (x : CE) (a b : Fin 3) :
    cgs x
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
        (awU s x) a b := by
  rw [ifu,
    c03, c03,
    fOv]
  fin_cases a <;> fin_cases b <;>
    simp [oK, awU, Matrix.diagonal,
      EuclideanSpace.inner_single_left, mul_comm]
theorem lsT :
    (cgs 0).IsInvertible := by
  apply PoincareMT.Proofs.M03.d7Y
  intro v hv
  rw [ifu]
  simp only [map_zero, Prod.fst_zero, bkL, norm_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add]
  rw [real_inner_self_eq_norm_sq]
  have hne : avt v ≠ 0 := by
    intro hzero
    apply hv
    apply avt.injective
    simpa only [map_zero] using hzero
  have hpair : (avt v).1 ≠ 0 ∨
      (avt v).2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  rcases hpair with hs | ha
  · have hp := sq_pos_of_pos (norm_pos_iff.mpr hs)
    nlinarith [sq_nonneg (avt v).2]
  · have hp := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg ‖(avt v).1‖]
def cIA : afh 3 :=
  aax cgs 0
theorem vtp {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ J : afh 3,
      dist J cIA < eta →
        |aFc J - aFc cIA| < delta :=
  vij lsT hdelta
end PoincareMT.nF.iG
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} {X : Set M}
theorem auu.lrA
    (T : auu g X) {i : ℤ} (hi : IsLeast T.chain.shape.active i)
    (f : aZ → ℝ) (hf : Qp f)
    (hdom : ∀ q, f q ∈ Ioo (-(T.chain.b9 i).epsilon⁻¹) (T.chain.b9 i).epsilon⁻¹)
    {c : ℝ} (hc : c < T.epsilon⁻¹) (hbound : ∀ q, f q ≤ c) :
    closure ((T.chain.b9 i).avK f) ∩ T.carrier =
      (T.chain.b9 i).avK f ∪
        range (fun q => (T.chain.b9 i).cO (q, f q)) := by
  let N := T.chain.b9 i
  have oQ : N.epsilon = T.epsilon := T.chain.aaX i hi.1
  have hNT : N.carrier ⊆ T.carrier := by
    intro x hx
    rw [T.aCZ_chain_union]
    exact mem_iUnion.mpr ⟨⟨i, hi.1⟩, hx⟩
  have wD : N.avK f ⊆ N.region (-T.epsilon⁻¹) c := by
    intro x hx
    have hlo := (N.aa3 x hx.1).2.1
    rw [oQ] at hlo
    exact ⟨hx.1, hlo, hx.2.trans_le (hbound _)⟩
  ext x
  constructor
  · intro hx
    have bRQ : x ∈ ⋃ j : {j // j ∈ T.chain.shape.active},
        (T.chain.b9 j.1).carrier := T.aCZ_chain_union ▸ hx.2
    obtain ⟨j, hxj⟩ := mem_iUnion.mp bRQ
    have hxN : x ∈ N.carrier :=
      T.chain.oTp hi.1 j.2 (hi.2 j.2) hc
        ⟨closure_mono wD hx.1, hxj⟩
    rcases lt_trichotomy (N.dD x).2 (f (N.dD x).1) with
      hneg | heq | hpos
    · exact Or.inl ⟨hxN, hneg⟩
    · exact Or.inr ((N.dBX f hdom).mpr ⟨hxN, heq⟩)
    · obtain ⟨y, hypos, bTc⟩ := mem_closure_iff.mp hx.1
        (N.aOA f) (N.igw f hf) ⟨hxN, hpos⟩
      exact False.elim (not_lt_of_ge bTc.2.le hypos.2)
  · rintro (hx | hx)
    · exact ⟨subset_closure hx, hNT hx.1⟩
    · obtain ⟨q, rfl⟩ := hx
      exact ⟨N.igx f hdom q,
        hNT (N.btu _ (hdom q))⟩
theorem auu.vmF
    (T : auu g X) {i : ℤ} (hi : IsLeast T.chain.shape.active i)
    (f : aZ → ℝ) (hf : Qp f)
    (hdom : ∀ q, f q ∈ Ioo (-(T.chain.b9 i).epsilon⁻¹) (T.chain.b9 i).epsilon⁻¹)
    {c : ℝ} (hc : c < T.epsilon⁻¹) (hbound : ∀ q, f q ≤ c) :
    frontier ((T.chain.b9 i).avK f) ∩ T.carrier =
      range (fun q => (T.chain.b9 i).cO (q, f q)) := by
  let N := T.chain.b9 i
  have hopen := N.igy f hf
  have hclosure := T.lrA hi f hf hdom hc hbound
  ext x
  constructor
  · intro hx
    have hcl : x ∈ closure (N.avK f) ∩ T.carrier :=
      ⟨frontier_subset_closure hx.1, hx.2⟩
    have hnot : x ∉ N.avK f := (hopen.frontier_eq ▸ hx.1).2
    exact (hclosure ▸ hcl).resolve_left hnot
  · intro hx
    have hcl : x ∈ closure (N.avK f) ∩ T.carrier :=
      hclosure.symm ▸ Or.inr hx
    have hnot : x ∉ N.avK f := by
      intro hn
      have heq := ((N.dBX f hdom).mp hx).2
      exact (ne_of_lt hn.2) heq
    exact ⟨hopen.frontier_eq.symm ▸ And.intro hcl.1 hnot, hcl.2⟩
theorem auu.vqu
    (T : auu g X) {i : ℤ} (hi : IsLeast T.chain.shape.active i)
    (f : aZ → ℝ) (hf : Qp f)
    (hdom : ∀ q, f q ∈ Ioo (-(T.chain.b9 i).epsilon⁻¹) (T.chain.b9 i).epsilon⁻¹)
    {c : ℝ} (hc : c < T.epsilon⁻¹) (hbound : ∀ q, f q ≤ c) :
    IsClopen ((Subtype.val :
      ↥(T.carrier \ range (fun q => (T.chain.b9 i).cO (q, f q))) → M) ⁻¹'
        (T.chain.b9 i).avK f) := by
  let N := T.chain.b9 i
  refine ⟨isClosed_of_closure_subset ?_,
    (N.igy f hf).preimage continuous_subtype_val⟩
  intro x hx
  have an3 := continuous_subtype_val.closure_preimage_subset (N.avK f) hx
  have hcl : (x : M) ∈ closure (N.avK f) ∩ T.carrier := ⟨an3, x.property.1⟩
  have hmem := (T.lrA hi f hf hdom hc hbound) ▸ hcl
  exact hmem.resolve_right x.property.2
theorem auu.vmG
    (T : auu g X) {i : ℤ} (hi : IsLeast T.chain.shape.active i)
    (f : aZ → ℝ) (hf : Qp f)
    (hdom : ∀ q, f q ∈ Ioo (-(T.chain.b9 i).epsilon⁻¹) (T.chain.b9 i).epsilon⁻¹)
    {c : ℝ} (hc : c < T.epsilon⁻¹) (hbound : ∀ q, f q ≤ c)
    {x : M} (hx : x ∈ (T.chain.b9 i).avK f) :
    connectedComponentIn
      (T.carrier \ range (fun q => (T.chain.b9 i).cO (q, f q))) x =
        (T.chain.b9 i).avK f := by
  let N := T.chain.b9 i
  let U := T.carrier \ range (fun q => N.cO (q, f q))
  have hFU : N.avK f ⊆ U := by
    intro y hy
    have hcl : y ∈ closure (N.avK f) ∩ T.carrier :=
      (T.lrA hi f hf hdom hc hbound).symm ▸ Or.inl hy
    refine ⟨hcl.2, ?_⟩
    intro r7
    exact (ne_of_lt hy.2) ((N.dBX f hdom).mp r7).2
  have hclopen := T.vqu hi f hf hdom hc hbound
  apply Subset.antisymm
  · rw [connectedComponentIn_eq_image (hFU hx)]
    rintro y ⟨z, hz, rfl⟩
    exact hclopen.connectedComponent_subset hx hz
  · exact (N.eP2 f hf hdom).isPreconnected.subset_connectedComponentIn hx hFU
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M] [Qt M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qo M] [Qv M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem jDp (N : d9 g) (hsep : N.IsSeparating)
    {x₀ x₁ : M} (hx₀ : x₀ ∈ N.avK (fun _ => 0))
    (hx₁ : x₁ ∈ N.aOA (fun _ => 0)) :
    let C₀ := connectedComponentIn N.lKᶜ x₀
    let C₁ := connectedComponentIn N.lKᶜ x₁
    IsOpen C₀ ∧ IsOpen C₁ ∧ IsConnected C₀ ∧ IsConnected C₁ ∧
      Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = N.lKᶜ ∧
      frontier C₀ = N.lK ∧ frontier C₁ = N.lK ∧
      closure C₀ = C₀ ∪ N.lK ∧ closure C₁ = C₁ ∪ N.lK ∧
      N.avK (fun _ => 0) ⊆ C₀ ∧ N.aOA (fun _ => 0) ⊆ C₁ := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let C₀ := connectedComponentIn N.lKᶜ x₀
  let C₁ := connectedComponentIn N.lKᶜ x₁
  have hzero (q : aZ) : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have hbelow := N.eP2 _ continuous_const hzero
  have habove := N.fO0 _ continuous_const hzero
  have lr0 : N.avK (fun _ => 0) ⊆ N.lKᶜ := by
    intro x hx hS
    exact (ne_of_lt hx.2) ((N.bqW hx.1).mp hS)
  have lr1 : N.aOA (fun _ => 0) ⊆ N.lKᶜ := by
    intro x hx hS
    exact (ne_of_gt hx.2) ((N.bqW hx.1).mp hS)
  have asY : N.carrier \ N.lK =
      N.avK (fun _ => 0) ∪ N.aOA (fun _ => 0) := by
    ext x
    constructor
    · intro hx
      have hne : (N.dD x).2 ≠ 0 :=
        fun hz => hx.2 ((N.bqW hx.1).mpr hz)
      exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨hx.1, h⟩)
    · rintro (hx | hx)
      · exact ⟨hx.1, lr0 hx⟩
      · exact ⟨hx.1, lr1 hx⟩
  have hunion : N.lKᶜ = C₀ ∪ C₁ :=
    vdj N.cl2
      ⟨N.center, N.aay⟩ N.rO N.abQ
      asY hbelow.isPreconnected habove.isPreconnected hx₀ hx₁
  have hC₀ : IsConnected C₀ := isConnected_connectedComponentIn_iff.mpr (lr0 hx₀)
  have hC₁ : IsConnected C₁ := isConnected_connectedComponentIn_iff.mpr (lr1 hx₁)
  have hne : C₀ ≠ C₁ := by
    intro heq
    apply hsep.2
    rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff,
      hunion, heq, union_self]
    exact hC₁
  have hdisjoint : Disjoint C₀ C₁ := by
    apply disjoint_left.mpr
    intro x hx₀ hx₁
    exact hne ((connectedComponentIn_eq hx₀).trans (connectedComponentIn_eq hx₁).symm)
  have oV6 : N.avK (fun _ => 0) ⊆ C₀ :=
    hbelow.isPreconnected.subset_connectedComponentIn hx₀ lr0
  have oV7 : N.aOA (fun _ => 0) ⊆ C₁ :=
    habove.isPreconnected.subset_connectedComponentIn hx₁ lr1
  have hclosure : N.lK ⊆ closure (N.avK (fun _ => 0)) ∩
      closure (N.aOA (fun _ => 0)) := by
    intro x hx
    have hxN := N.abQ hx
    have amE := (N.bqW hxN).mp hx
    have heq : N.cO ((N.dD x).1, 0) = x := by
      rw [← amE, Prod.mk.eta, N.aif hxN]
    exact heq ▸ ⟨N.igx _ hzero _,
      N.oV8 _ hzero _⟩
  have hf₀ : frontier C₀ = N.lK :=
    oRF N.cl2
      oV6 (fun _ hx => (hclosure hx).1)
  have hf₁ : frontier C₁ = N.lK :=
    oRF N.cl2
      oV7 (fun _ hx => (hclosure hx).2)
  exact ⟨N.cl2.isOpen_compl.connectedComponentIn,
    N.cl2.isOpen_compl.connectedComponentIn, hC₀, hC₁,
    hdisjoint, hunion.symm, hf₀, hf₁,
    (closure_eq_self_union_frontier C₀).trans (congrArg (C₀ ∪ ·) hf₀),
    (closure_eq_self_union_frontier C₁).trans (congrArg (C₁ ∪ ·) hf₁), oV6, oV7⟩
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nF
variable {F : uO.{u}} {t epsilon l8 C : ℝ}
noncomputable def lrh
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ l8)
    (ap3 : l8 ≤ 1 / 200) (hC : 0 < C)
    (X : Set (F.slice t).carrier) (hX : IsConnected X)
    (ae8 : ∀ x ∈ X, Nonempty (aRg (F := F) t x epsilon C))
    (xO : ∀ N : aBD (F.metric t) (F.connection t) C,
      Disjoint X N.carrier)
    (aeV : ∀ N : amn (F.metric t) epsilon,
      Disjoint X N.carrier) : avV (F.metric t) := by
  have kF : epsilon < 1 / 2 := lt_of_le_of_lt (cQ.trans ap3) (by norm_num)
  let vP : Set (d9 (F.metric t)) :=
    {N | ∃ S : zS F t epsilon,
      N = bPt S kF ∧ S.center ∈ X}
  let caps : Set (nJ (F.metric t)) :=
    {N | N.epsilon = epsilon ∧ N.aan ≤ C ∧ N.connection = F.connection t}
  refine {
    epsilon := epsilon
    epsilon_pos := hepsilon
    bIU := l8
    cgC := hepsilon.trans_le cQ
    ca8 := ap3
    aBZ := cQ
    aan := C
    axN := hC
    X := X
    bho := hX
    vP := vP
    caps := caps
    cAT := ?_
    aR8 := ?_
    aPS := fun N hN => hN.1
    bFU := fun N hN => hN.2.1 }
  · intro x hx
    obtain ⟨hcan⟩ := ae8 x hx
    cases hcan with
    | b9 S hcenter =>
        exact Or.inl ⟨bPt S kF, ⟨S, rfl, hcenter ▸ hx⟩, hcenter⟩
    | cap N oQ hconst hconn lP =>
        exact Or.inr ⟨N, ⟨oQ, hconst, hconn⟩, lP⟩
    | component N hxN =>
        exact False.elim (Set.disjoint_left.mp (xO N) hx hxN)
    | round N hxN =>
        exact False.elim (Set.disjoint_left.mp (aeV N) hx hxN)
  · rintro N ⟨S, rfl, _⟩
    rfl
theorem oVC
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ l8)
    (ap3 : l8 ≤ 1 / 200) (hC : 0 < C)
    (X : Set (F.slice t).carrier) (hX : IsConnected X)
    (ae8 : ∀ x ∈ X, Nonempty (aRg (F := F) t x epsilon C))
    (xO : ∀ N : aBD (F.metric t) (F.connection t) C,
      Disjoint X N.carrier)
    (aeV : ∀ N : amn (F.metric t) epsilon, Disjoint X N.carrier)
    (N : d9 (F.metric t))
    (hN : N ∈ (lrh hepsilon cQ ap3 hC X hX
      ae8 xO aeV).vP) :
    ∃ S : zS F t epsilon,
      N = bPt S (lt_of_le_of_lt (cQ.trans ap3) (by norm_num)) ∧
        S.center ∈ X := hN
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle unitInterval
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
theorem vsv (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) {p q : M} {η : ℝ → M}
    (hη0 : η 0 = p) (hη1 : η 1 = q)
    (hη : Ql η (Icc (0 : ℝ) 1))
    (hηU : MapsTo η (Icc (0 : ℝ) 1) (U : Set M))
    (ahG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      adk g (U : Set M) (η s) (η t) =
        ENNReal.ofReal |s - t| * adk g (U : Set M) p q) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) ∧
      g.pathELength γ 0 1 = adk g (U : Set M) p q := by
  classical
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  choose W amu hxW hWU arf using fun x : U =>
    vsw g U.isOpen x.property
  let c (x : U) : Set unitInterval := (fun t : unitInterval => η t) ⁻¹' W x
  have bHx (x : U) : IsOpen (c x) := (amu x).preimage hη.domRestrict
  have hcover : (univ : Set unitInterval) ⊆ ⋃ x : U, c x := by
    intro t _
    exact mem_iUnion.mpr ⟨⟨η t, hηU t.property⟩, hxW _⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval bHx hcover
  let D := adk g (U : Set M) p q
  have erW (k : ℕ) : ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = η (t k) ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) ∧
      g.pathELength γ 0 1 = ENNReal.ofReal (t k : ℝ) * D := by
    induction k with
    | zero =>
        refine ⟨fun _ => p, rfl, ?_, contMDiff_const.contMDiffOn, ?_, ?_⟩
        · simpa only [ht0, Set.Icc.coe_zero] using hη0.symm
        · intro s _
          exact hη0 ▸ hηU (by norm_num)
        · simp [ht0, RiemannianMetric.pathELength, Manifold.pathELength]
    | succ k ih =>
        obtain ⟨α, hα0, hα1, hα, hαU, ePL⟩ := ih
        obtain ⟨x, hx⟩ := hsub k
        have hleft : η (t k) ∈ W x := hx ⟨le_rfl, hmono (Nat.le_succ k)⟩
        have hright : η (t (k + 1)) ∈ W x := hx ⟨hmono (Nat.le_succ k), le_rfl⟩
        obtain ⟨β, hβ0, hβ1, hβ, hβU, oWn⟩ := arf x _ hleft _ hright
        obtain ⟨γ, hγ0, hγ1, hγ, hγU, bxq⟩ :=
          fhD g hα hβ hαU hβU (hα1.trans hβ0.symm)
        refine ⟨γ, hγ0.trans hα0, hγ1.trans hβ1, hγ, hγU, ?_⟩
        have hstep : (t k : ℝ) ≤ (t (k + 1) : ℝ) := hmono (Nat.le_succ k)
        have hdiff : 0 ≤ (t (k + 1) : ℝ) - (t k : ℝ) := sub_nonneg.mpr hstep
        rw [ahG (t k) (t k).property (t (k + 1)) (t (k + 1)).property,
          abs_sub_comm, abs_of_nonneg hdiff] at oWn
        rw [bxq, ePL, oWn, ← add_mul,
          ← ENNReal.ofReal_add (t k).property.1 hdiff]
        have hsum : (t k : ℝ) + ((t (k + 1) : ℝ) - (t k : ℝ)) =
            (t (k + 1) : ℝ) := by ring
        rw [hsum]
  obtain ⟨γ, hγ0, hγ1, hγ, hγU, bxq⟩ := erW n
  have htn : t n = 1 := hn n le_rfl
  refine ⟨γ, hγ0, ?_, hγ, hγU, ?_⟩
  · exact hγ1.trans (by simpa only [htn, Set.Icc.coe_one] using hη1)
  · simpa only [htn, Set.Icc.coe_one, ENNReal.ofReal_one, one_mul] using bxq
theorem lpl
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    {p q : M} {K : Set M} (hK : Qk K) (hKU : K ⊆ (U : Set M))
    {L : ℝ} {paths : ℕ → ℝ → M}
    (arf : ∀ k, Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (paths k) (Icc (0 : ℝ) 1))
    (h0 : ∀ k, paths k 0 = p) (h1 : ∀ k, paths k 1 = q)
    (abP : ∀ k, MapsTo (paths k) (Icc (0 : ℝ) 1) K)
    (hbound : ∀ k, g.pathELength (paths k) 0 1 < ENNReal.ofReal L)
    (uj : Tendsto (fun k => g.pathELength (paths k) 0 1) atTop
      (𝓝 (adk g (U : Set M) p q))) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) ∧
      g.pathELength γ 0 1 = adk g (U : Set M) p q ∧
      g.pathELength γ 0 1 ≠ ⊤ := by
  obtain ⟨η, hη0, hη1, hη, hηK, ahG⟩ :=
    oVX g U hK hKU arf h0 h1
      abP hbound uj
  obtain ⟨γ, hγ0, hγ1, hγ, hγU, bxq⟩ :=
    vsv g U hη0 hη1 hη
      (fun t ht => hKU (hηK ht)) ahG
  refine ⟨γ, hγ0, hγ1, hγ, hγU, bxq, ?_⟩
  rw [bxq]
  have hle := bIS g zero_le_one (arf 0)
    (fun t ht => hKU (abP 0 ht))
  rw [h0 0, h1 0] at hle
  exact ne_top_of_lt ((hle.trans_lt (hbound 0)).trans_le le_top)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def cIx (f k : aZ → ℝ) : Set M :=
  {x | x ∈ N.carrier ∧ f (N.dD x).1 ≤ (N.dD x).2 ∧
    (N.dD x).2 ≤ k (N.dD x).1}
theorem oWg (f k : aZ → ℝ)
    {q : aZ} {t : ℝ} (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.cO (q, t) ∈ N.cIx f k ↔ f q ≤ t ∧ t ≤ k q := by
  have hz : (q, t) ∈ N.acG := ⟨mem_univ _, ht⟩
  simp only [cIx, mem_ofPred_eq, N.acj hz, true_and,
    N.aib hz]
theorem lr4 (f k : aZ → ℝ)
    (hf : Qp f) (hk : Qp k)
    (avs : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (cRP : ∀ q, k q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hfk : ∀ q, f q < k q) : Qk (N.cIx f k) := by
  let F : e8 → e8 :=
    fun p => (p.1, (1 - p.2) * f p.1 + p.2 * k p.1)
  have hF : Qp F := continuous_fst.prodMk
    (((continuous_const.sub continuous_snd).mul (hf.comp continuous_fst)).add
      (continuous_snd.mul (hk.comp continuous_fst)))
  have hbounds (p : e8) (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      f p.1 ≤ (F p).2 ∧ (F p).2 ≤ k p.1 := by
    dsimp [F]
    have h0 := mul_nonneg hp.2.1 (sub_nonneg.mpr (hfk p.1).le)
    have h1 := mul_nonneg (sub_nonneg.mpr hp.2.2) (sub_nonneg.mpr (hfk p.1).le)
    constructor <;> nlinarith
  have hmem : MapsTo F (univ ×ˢ Icc (0 : ℝ) 1) N.acG := by
    intro p hp
    exact ⟨mem_univ _, (avs p.1).1.trans_le (hbounds p hp).1,
      (hbounds p hp).2.trans_lt (cRP p.1).2⟩
  have hEq : (N.cO ∘ F) '' (univ ×ˢ Icc (0 : ℝ) 1) =
      N.cIx f k := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨N.acj (hmem hp), ?_⟩
      dsimp only [Function.comp_apply]
      rw [N.aib (hmem hp)]
      exact hbounds p hp
    · rintro ⟨hx, hlo, hhi⟩
      let q := (N.dD x).1
      let a := (N.dD x).2
      let t := (a - f q) / (k q - f q)
      have o8 : 0 < k q - f q := sub_pos.mpr (hfk q)
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hlo) o8.le,
          (div_le_one o8).mpr (by dsimp [q, a]; linarith)⟩
      have jU : F (q, t) = N.dD x := by
        apply Prod.ext
        · rfl
        change (1 - t) * f q + t * k q = a
        dsimp [t]
        field_simp [o8.ne']
        ring
      refine ⟨(q, t), ⟨mem_univ _, ht⟩, ?_⟩
      simp only [Function.comp_apply, jU, N.aif hx]
  rw [← hEq]
  exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (N.acz.continuousOn.comp hF.continuousOn hmem)
variable [T2Space M]
theorem oWf (f k : aZ → ℝ)
    (hf : Qp f) (hk : Qp k)
    (avs : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (cRP : ∀ q, k q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hfk : ∀ q, f q < k q) :
    frontier (N.cIx f k) ⊆
      range (fun q => N.cO (q, f q)) ∪
        range (fun q => N.cO (q, k q)) := by
  have hclosed := (N.lr4 f k hf hk avs cRP hfk).isClosed
  intro x hx
  have hmem : x ∈ N.cIx f k := hclosed.closure_eq ▸ hx.1
  by_cases c9G : (N.dD x).2 = f (N.dD x).1
  · exact Or.inl ((N.dBX f avs).mpr ⟨hmem.1, c9G⟩)
  by_cases fPv : (N.dD x).2 = k (N.dD x).1
  · exact Or.inr ((N.dBX k cRP).mpr ⟨hmem.1, fPv⟩)
  have hopen := (N.igw f hf).inter (N.igy k hk)
  have hsub : N.aOA f ∩ N.avK k ⊆ N.cIx f k :=
    fun _ hy => ⟨hy.1.1, hy.1.2.le, hy.2.2.le⟩
  exfalso
  apply hx.2
  apply interior_mono hsub
  rw [hopen.interior_eq]
  exact ⟨⟨hmem.1, lt_of_le_of_ne hmem.2.1 (Ne.symm c9G)⟩,
    ⟨hmem.1, lt_of_le_of_ne hmem.2.2 fPv⟩⟩
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qo M] [Qv M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem vrW (A B : d9 g)
    (f : aZ → ℝ) (hf : Qp f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (r7 : range (fun q : aZ => B.cO (q, s)) =
      range (fun q : aZ => A.cO (q, f q)))
    (ars : A.carrier ∩ B.carrier ⊆
      A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) :
    Disjoint (A.avK f) (B.region s B.epsilon⁻¹) := by
  obtain ⟨c, hc, hcA, hbound⟩ := A.bPw f hf hdom
  have hA : 0 < A.epsilon⁻¹ := inv_pos.mpr A.epsilon_pos
  have hB : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  let S := B.region s B.epsilon⁻¹
  let P := A.avK f ∩ S
  let K := A.cO '' (univ ×ˢ Icc (-A.epsilon⁻¹ / 2) c)
  have hKcompact : Qk K := A.aOz (by linarith) hcA
  have hKsub : K ⊆ A.carrier := A.ctQ (by linarith) hcA
  have hPK : P ⊆ K := by
    intro x hx
    have hover := ars ⟨hx.1.1, hx.2.1⟩
    refine ⟨A.dD x, ⟨mem_univ _, hover.1.2.1.le, ?_⟩,
      A.aif hx.1.1⟩
    exact hx.1.2.le.trans ((le_abs_self _).trans (hbound _).le)
  have igQ : IsConnected S := B.aXh hs.1.le le_rfl hs.2
  have b0D : IsOpen P := (A.igy f hf).inter (B.a5F _ _)
  have hclosed : closure P ∩ S ⊆ P := by
    intro x hx
    have hxA : x ∈ A.carrier := hKsub ((closure_minimal hPK hKcompact.isClosed) hx.1)
    have jU : ContinuousAt A.dD x :=
      A.afX.continuousOn.continuousAt (A.rO.mem_nhds hxA)
    have hle : (A.dD x).2 ≤ f (A.dD x).1 :=
      ContinuousWithinAt.closure_le hx.1 jU.snd.continuousWithinAt
        (hf.continuousAt.comp jU.fst).continuousWithinAt
        (fun y hy => hy.1.2.le)
    have hne : (A.dD x).2 ≠ f (A.dD x).1 := by
      intro heq
      have bTk := (A.dBX f hdom).mpr ⟨hxA, heq⟩
      rw [← r7] at bTk
      obtain ⟨q, hq⟩ := bTk
      have hxs : (B.dD x).2 = s := by
        rw [← hq, B.aib ⟨mem_univ _, hs⟩]
      exact (ne_of_gt hx.2.2.1) hxs
    exact ⟨⟨hxA, lt_of_le_of_ne hle hne⟩, hx.2⟩
  apply disjoint_left.mpr
  intro x hxA hxS
  have nZ : (S ∩ P).Nonempty := ⟨x, hxS, hxA, hxS⟩
  have hSsub : S ⊆ P := igQ.2.subset_of_closure_inter_subset b0D nZ hclosed
  obtain ⟨y, hy⟩ := (B.aXh
    (a := max s (B.epsilon⁻¹ / 2)) (b := B.epsilon⁻¹)
    (hs.1.le.trans (le_max_left _ _)) le_rfl (max_lt hs.2 (by linarith))).1
  have hyS : y ∈ S := ⟨hy.1, (le_max_left _ _).trans_lt hy.2.1, hy.2.2⟩
  have hover := ars ⟨(hSsub hyS).1.1, hy.1⟩
  exact hover.2.2.2.not_gt ((le_max_right _ _).trans_lt hy.2.1)
end PoincareMT.d9
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vuT (N : d9 g)
    {c : ℝ} (hc : 0 ≤ c)
    (oM : ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ v : n6,
        c * |v.2| ≤ g.cV (N.cO z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v))
    {η : ℝ → e8}
    (hη : Qf 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 η (Icc (0 : ℝ) 1))
    (hηN : MapsTo η (Icc (0 : ℝ) 1) (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)) :
    ENNReal.ofReal (c * |(η 1).2 - (η 0).2|) ≤
      g.pathELength (N.cO ∘ η) 0 1 := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm (x : M) (v : Qd (𝓡 3) x) :
      ENNReal.ofReal (g.cV x v) = ‖v‖ₑ := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have huniq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc zero_lt_one t ht
  have hscalar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      derivWithin (fun u => (η u).2) (Icc (0 : ℝ) 1) t =
        (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          η (Icc (0 : ℝ) 1) t 1).2 := by
    rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.snd ∘ η)
      (Icc (0 : ℝ) 1) t 1 = _
    rw [mfderiv_comp_mfderivWithin t mdifferentiableAt_snd
      (hη.mdifferentiableOn one_ne_zero t ht) (huniq t ht), mfderiv_snd]
    rfl
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (N.cO ∘ η)
          (Icc (0 : ℝ) 1) t 1 =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (η t)
          (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
            η (Icc (0 : ℝ) 1) t 1) := by
    have jU : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (η t) :=
      ((N.acz (η t) (hηN ht)).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds (hηN ht))).mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin t jU
      (hη.mdifferentiableOn one_ne_zero t ht) (huniq t ht)]
    rfl
  have bWB := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
    (contMDiffOn_iff_contDiffOn.mp (contMDiff_snd.comp_contMDiffOn hη)) zero_le_one
  calc
    ENNReal.ofReal (c * |(η 1).2 - (η 0).2|) =
        ENNReal.ofReal c * ‖(η 1).2 - (η 0).2‖ₑ := by
      rw [ENNReal.ofReal_mul hc, Real.enorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal c *
        ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (fun u => (η u).2) (Icc (0 : ℝ) 1) t‖ₑ :=
      mul_le_mul_right bWB _
    _ = ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal c *
          ‖derivWithin (fun u => (η u).2) (Icc (0 : ℝ) 1) t‖ₑ :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
        ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (N.cO ∘ η)
          (Icc (0 : ℝ) 1) t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      rw [Real.enorm_eq_ofReal_abs, hscalar t ht, ← ENNReal.ofReal_mul hc,
        ← hnorm, hderiv t ht]
      apply ENNReal.ofReal_le_ofReal
      exact oM (η t) (hηN ht).2 _
    _ = g.pathELength (N.cO ∘ η) 0 1 := by
      symm
      exact Manifold.pathELength_eq_lintegral_mfderivWithin_Icc
theorem oW6 (N : d9 g)
    {c : ℝ} (hc : 0 ≤ c)
    (oM : ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ v : n6,
        c * |v.2| ≤ g.cV (N.cO z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v))
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγN : MapsTo γ (Icc a b) N.carrier) :
    ENNReal.ofReal (c *
      |(N.dD (γ b)).2 - (N.dD (γ a)).2|) ≤
        g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨σ, h0, h1, hσ, hσN, c1d⟩ :=
    d8p g hab hγ hγN
  let η := N.dD ∘ σ
  have hη : Qf 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 η (Icc (0 : ℝ) 1) :=
    (N.afX.of_le (by simp)).comp hσ hσN
  have hηN : MapsTo η (Icc (0 : ℝ) 1)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    fun t ht => N.aa3 (σ t) (hσN ht)
  have hcancel : EqOn (N.cO ∘ η) σ (Icc (0 : ℝ) 1) :=
    fun _ ht => N.aif (hσN ht)
  have uj : g.pathELength (N.cO ∘ η) 0 1 = g.pathELength σ 0 1 :=
    Manifold.pathELength_congr hcancel
  have hbound := vuT N hc oM hη hηN
  rw [uj, c1d] at hbound
  simpa only [η, Function.comp_apply, h0, h1] using hbound
theorem fhi (N : d9 g)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγN : MapsTo γ (Icc a b) N.carrier) :
    ENNReal.ofReal ((N.scale / 2) *
      |(N.dD (γ b)).2 - (N.dD (γ a)).2|) ≤
        g.pathELength γ a b :=
  oW6 N
    (div_nonneg N.iO.le (by norm_num)) N.vuU hab hγ hγN
end PoincareMT.nF
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle InnerProductSpace
universe u
namespace PoincareMT.nF
open Proofs.nF.fPI
set_option backward.isDefEq.respectTransparency false in
theorem vuH (q : aZ)
    (v : Qa ℝ (Fin 2)) :
    bPv.cV q v = ‖v‖ := by
  calc
    _ = ‖mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q v‖ :=
      vqt q v
    _ = ‖v‖ := by
      rw [norm_eq_sqrt_real_inner, e9Z,
        real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
set_option backward.isDefEq.respectTransparency false in
theorem jEt (N : d9 g)
    {γ : ℝ → aZ} (hγ : Qw 𝓘(ℝ, ℝ) (𝓡 2) 1 γ)
    {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : ℝ) :
    g.pathELength (fun t => N.cO (γ t, s)) a b ≤
      ENNReal.ofReal (4 * N.scale) * bPv.pathELength γ a b := by
  have hderiv (t : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => N.cO (γ t, s)) t 1 =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (γ t, s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1, 0) := by
    have jU : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (γ t, s) :=
      ((N.acz (γ t, s) ⟨mem_univ _, hs⟩).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩)).mdifferentiableAt
          (by simp)
    have hγt : Qi 𝓘(ℝ, ℝ) (𝓡 2) γ t :=
      hγ.contMDiffAt.mdifferentiableAt one_ne_zero
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (N.cO ∘ fun t => (γ t, s)) t 1 = _
    rw [mfderiv_comp t jU (hγt.prodMk mdifferentiableAt_const),
      mfderiv_prodMk hγt mdifferentiableAt_const, mfderiv_const]
    rfl
  rw [g.aUb,
    bPv.aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t _
  rw [hderiv]
  have oM := N.vuI (γ t, s) hs
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
  have hnorm := vuH (γ t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1 : Qa ℝ (Fin 2))
  have djF := oM.trans_eq
    (congrArg (fun r : ℝ => 4 * N.scale * r) hnorm.symm)
  exact (ENNReal.ofReal_le_ofReal djF).trans_eq
    (ENNReal.ofReal_mul (mul_nonneg (by norm_num) N.iO.le))
theorem fht (N : d9 g) {x y : M}
    (hx : x ∈ N.lK) (hy : y ∈ N.lK) :
    ∃ σ : ℝ → M, σ 0 = x ∧ σ 1 = y ∧
      Qw 𝓘(ℝ, ℝ) (𝓡 3) 1 σ ∧ MapsTo σ univ N.lK ∧
      g.pathELength σ 0 1 <
        ENNReal.ofReal ((4 * aJe) * N.scale) ∧
      σ =ᶠ[𝓝 (0 : ℝ)] (fun _ => x) ∧ σ =ᶠ[𝓝 (1 : ℝ)] (fun _ => y) := by
  rw [N.amF] at hx hy
  obtain ⟨⟨p, s⟩, ⟨_, hs⟩, hpx⟩ := hx
  obtain ⟨⟨q, t⟩, ⟨_, ht⟩, hqy⟩ := hy
  have hs0 : s = 0 := hs
  have ht0 : t = 0 := ht
  subst s
  subst t
  obtain ⟨γ, hγ0, hγ1, hγ, caR, vuJ, vuK⟩ :=
    lrz p q
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  let σ : ℝ → M := fun u => N.cO (γ u, 0)
  have hσ : Qw 𝓘(ℝ, ℝ) (𝓡 3) 1 σ := by
    rw [← contMDiffOn_univ]
    apply (N.acz.of_le (by simp)).comp
    · exact (hγ.prodMk contMDiff_const).contMDiffOn
    · intro u _
      exact ⟨mem_univ _, hzero⟩
  refine ⟨σ, by simpa [σ, hγ0] using hpx, by simpa [σ, hγ1] using hqy,
    hσ, ?_, ?_, ?_, ?_⟩
  · intro u _
    rw [N.amF]
    exact ⟨(γ u, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  · have jg : 0 < 4 * N.scale := mul_pos (by norm_num) N.iO
    have hbound := (jEt N hγ hzero 0 1).trans_lt
      (ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr jg))
        ENNReal.ofReal_ne_top caR)
    convert hbound using 1
    rw [← ENNReal.ofReal_mul jg.le]
    congr 1
    ring
  · filter_upwards [vuJ] with u hu
    change N.cO (γ u, 0) = x
    rw [hu]
    exact hpx
  · filter_upwards [vuK] with u hu
    change N.cO (γ u, 0) = y
    rw [hu]
    exact hqy
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
theorem oUc
    (g : RiemannianMetric 3 M) (V : TopologicalSpace.Opens M)
    (DU : aO (ag0 g V))
    (D : aO g) (m : ℕ) (x : V) :
    DU.aah m x = D.aah m (x : M) := by
  let f : V → M := (Subtype.val : V → M)
  have hf : Qf (𝓡 3) (𝓡 3) ∞ f (Set.univ : Set V) :=
    contMDiff_subtype_val.contMDiffOn
  have hinv : ∀ y : V, y ∈ (Set.univ : Set V) →
      (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible := by
    intro y hy
    rw [Poincare.Geometry.Manifold.ahV.a6g V y]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have d7 : ∀ y : V, y ∈ (Set.univ : Set V) →
      ∀ u v : Qd (𝓡 3) y,
        (ag0 g V).inner y u v =
          g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u)
            (mfderiv (𝓡 3) (𝓡 3) f y v) := by
    intro y hy u v
    exact gxB g V y u v
  simpa only [f] using
    (PoincareMT.aO.ckG DU D
      isOpen_univ hf hinv d7 m (x := x) (mem_univ x))
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qo M] [Qv M] [SecondCountableTopology M]
theorem vsQ (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) :
    (m7 g).comap (Subtype.val : U → M) =
      m7 (ag0 g U) := by
  let gU := ag0 g U
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : U → Type _) :=
    ⟨⟨gU.inner, gU.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace U := EMetricSpace.ofRiemannianMetric (𝓡 3) U
  let : WeakPseudoEMetricSpace U :=
    (EMetricSpace.toWeakEMetricSpace U).toWeakPseudoEMetricSpace
  have hlocal (x : U) : ∃ W : Set U, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, ∀ z ∈ W, edist (y : M) (z : M) = edist y z := by
    obtain ⟨W, amu, hxW, _, hdist⟩ :=
      lma g U.isOpen x.property
    refine ⟨(Subtype.val : U → M) ⁻¹' W,
      amu.preimage continuous_subtype_val, hxW, ?_⟩
    intro y hy z hz
    change g.edist y z = gU.edist y z
    rw [a2Z g U, hdist y hy z hz]
  have hH := Measure.vdu
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
    (by norm_num : (0 : ℝ) ≤ 3) hlocal
  change (aO1 3 • (Measure.hausdorffMeasure 3 : Measure M)).comap
    (Subtype.val : U → M) =
      aO1 3 • (Measure.hausdorffMeasure 3 : Measure U)
  rw [Measure.comap_smul]
  exact congrArg (fun μ : Measure U => aO1 3 • μ) hH
theorem oTh (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) {S : Set U} (hS : MeasurableSet S) :
    m7 (ag0 g U) S =
      m7 g ((Subtype.val : U → M) '' S) := by
  rw [← vsQ g U]
  exact Measure.comap_apply _ Subtype.val_injective
    (fun A hA => U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hA)
    _ hS
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
private theorem lq2
    (g : RiemannianMetric 3 M) (p q : M) {R d : ℝ}
    (hR : 0 < R) (hcompact : Qk (closure (g.ball p R)))
    (hd : 0 ≤ d) (hdR : d < R) (hpq : g.edist p q = ENNReal.ofReal d) :
    ∃ α : ℝ → M, ∃ v : Qa ℝ (Fin 3),
      g.og α (Icc (0 : ℝ) 1) ∧ α 0 = p ∧ α 1 = q ∧
      Qr (fun t => extChartAt (𝓡 3) p (α t)) v 0 ∧
      g.cV p v = d ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (α s) (α t) ≤ ENNReal.ofReal (|s - t| * d) := by
  have hq : q ∈ g.ball p R := by
    change g.edist p q < ENNReal.ofReal R
    rw [hpq]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hdR
  obtain ⟨ε, hε, α, hα, hα0, hα1, acW⟩ :=
    g.cro p q hR hcompact hq
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hv := (hα.aQV (t := 0)
    (hI (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)) p
    (by simpa only [hα0] using mem_extChartAt_source (I := 𝓡 3) p)).1
  have hnorm := hα.bxn hε hα0 hv acW
  rw [hpq] at hnorm
  have a3U := congrArg ENNReal.toReal hnorm
  have oM : g.cV p
      (deriv (fun t => extChartAt (𝓡 3) p (α t)) 0) = d := by
    have hB9 : 0 ≤ g.cV p
        (deriv (fun t => extChartAt (𝓡 3) p (α t)) 0) := Real.sqrt_nonneg _
    simpa only [ENNReal.toReal_ofReal hB9,
      ENNReal.toReal_ofReal hd] using a3U
  refine ⟨α, _, fun t ht => hα t (hI ht), hα0, hα1, hv, oM, ?_⟩
  intro s hs t ht
  rw [acW s hs t ht, hpq, ENNReal.ofReal_mul (abs_nonneg _)]
omit [T2Space M] in
private theorem ckU (g : RiemannianMetric 3 M)
    (p : M) (a : ℝ) (v : Qa ℝ (Fin 3)) :
    g.cV p (a • v) = |a| * g.cV p v := by
  simp only [RiemannianMetric.cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
theorem vo7
    (g : RiemannianMetric 3 M) {η : ℝ → M} {a b c R : ℝ}
    (hab : a < b) (hbc : b < c) (hR : 0 < R)
    (hcompact : Qk (closure (g.ball (η b) R)))
    (hleft : b - a < R) (hright : c - b < R)
    (ahG : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t|) :
    ∃ ξ : ℝ → M, g.og ξ (Icc a b) ∧ EqOn ξ η (Icc a b) ∧
      ∀ t ∈ Icc a b,
        g.cV (ξ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ξ t 1) = 1 := by
  have ha : a ∈ Icc a c := ⟨le_rfl, (hab.trans hbc).le⟩
  have hb : b ∈ Icc a c := ⟨hab.le, hbc.le⟩
  have hc : c ∈ Icc a c := ⟨(hab.trans hbc).le, le_rfl⟩
  have hA : 0 < b - a := sub_pos.mpr hab
  have hB : 0 < c - b := sub_pos.mpr hbc
  obtain ⟨α, v, hα, hα0, hα1, hαv, hv, dlj⟩ :=
    lq2 g (η b) (η a) hR hcompact hA.le hleft
      (by simpa only [abs_of_pos hA] using ahG b hb a ha)
  obtain ⟨β, w, hβ, hβ0, hβ1, hβv, hw, c8I⟩ :=
    lq2 g (η b) (η c) hR hcompact hB.le hright
      (by simpa only [abs_of_neg (sub_neg.mpr hbc), neg_sub] using ahG b hb c hc)
  have hnorm : (c - b)⁻¹ • w = -((b - a)⁻¹ • v) := by
    have h := g.fb2 (η b)
      hα hβ hα0 hβ0 hαv hβv (by simpa only [hv] using hA)
      (by simpa only [hw] using hB)
      (by simpa only [hv] using dlj) (by simpa only [hw] using c8I) ?_
    · simpa only [hv, hw] using h
    · rw [hα1, hβ1, hv, hw, ahG a ha c hc,
        abs_of_neg (sub_neg.mpr (hab.trans hbc)), neg_sub]
      congr 1
      ring
  have yA : ∀ t ∈ Icc a b, α ((b - t) / (b - a)) = η t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · simpa only [sub_self, zero_div] using hα0
    have jDP : t ∈ Icc a c := ⟨ht.1, ht.2.trans hbc.le⟩
    have hT : 0 < b - t := sub_pos.mpr htb
    have hTR : b - t < R := (sub_le_sub_left ht.1 b).trans_lt hleft
    obtain ⟨δ, z, hδ, hδ0, hδ1, hδv, hz, vo8⟩ :=
      lq2 g (η b) (η t) hR hcompact hT.le hTR
        (by simpa only [abs_of_pos hT] using ahG b hb t jDP)
    have a3U : (c - b)⁻¹ • w = -((b - t)⁻¹ • z) := by
      have h := g.fb2 (η b)
        hδ hβ hδ0 hβ0 hδv hβv (by simpa only [hz] using hT)
        (by simpa only [hw] using hB)
        (by simpa only [hz] using vo8) (by simpa only [hw] using c8I) ?_
      · simpa only [hz, hw] using h
      · rw [hδ1, hβ1, hz, hw, ahG t jDP c hc,
          abs_of_neg (sub_neg.mpr (htb.trans hbc)), neg_sub]
        congr 1
        ring
    have hvz : ((b - t) / (b - a)) • v = z := by
      have hh := neg_injective (hnorm.symm.trans a3U)
      have hh' := congrArg (fun u : Qa ℝ (Fin 3) => (b - t) • u) hh
      simpa only [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, div_eq_mul_inv] using hh'
    let k := (b - t) / (b - a)
    have hk : k ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos hT hA).le, (div_le_one hA).mpr (sub_le_sub_left ht.1 b)⟩
    have abK : g.og (fun u => α (k * u)) (Icc (0 : ℝ) 1) := by
      intro u hu
      exact hα.comp_mul k u
        ⟨mul_nonneg hk.1 hu.1, mul_le_one₀ hk.2 hu.1 hu.2⟩
    have kSJ : Qr (fun u => extChartAt (𝓡 3) (η b) (α (k * u))) z 0 := by
      have hd : Qr (fun u => extChartAt (𝓡 3) (η b) (α u)) v (k * 0) := by
        simpa only [mul_zero] using hαv
      have hkv : k • v = z := hvz
      simpa only [Function.comp_def, mul_one, hkv] using
        hd.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul k)
    have heq := RiemannianMetric.eKp abK hδ
      (by simpa only [mul_zero] using hα0) hδ0 kSJ hδv
    simpa only [mul_one, hδ1] using heq
  let ξ := fun t => α ((b - t) / (b - a))
  have hξ : g.og ξ (Icc a b) := by
    have heq (t : ℝ) : (b - t) / (b - a) = (-(b - a)⁻¹) * t + b / (b - a) := by
      simp only [div_eq_mul_inv]
      ring
    have hf : ξ = fun t => α ((-(b - a)⁻¹) * t + b / (b - a)) := by
      funext t
      rw [← heq]
    rw [hf]
    intro t ht
    apply hα.bip (-(b - a)⁻¹) (b / (b - a)) t
    change -(b - a)⁻¹ * t + b / (b - a) ∈ Icc (0 : ℝ) 1
    rw [← heq]
    exact ⟨div_nonneg (sub_nonneg.mpr ht.2) hA.le,
      (div_le_one hA).mpr (sub_le_sub_left ht.1 b)⟩
  have hξb : ξ b = η b := yA b ⟨hab.le, le_rfl⟩
  have hξv : Qr (fun t => extChartAt (𝓡 3) (η b) (ξ t))
      (-(b - a)⁻¹ • v) b := by
    have hd : Qr (fun t => extChartAt (𝓡 3) (η b) (α t)) v
        ((b - b) / (b - a)) := by simpa only [sub_self, zero_div] using hαv
    simpa only [ξ, Function.comp_def, Function.comp_apply, Pi.sub_apply, id_eq,
      zero_sub, neg_div, one_div] using
      hd.scomp b (((hasDerivAt_const b b).sub (hasDerivAt_id b)).div_const (b - a))
  have vpa : g.cV (ξ b) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ξ b 1) = 1 := by
    rw [← Poincare.aCt.eH6 g hξ
      (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩) hξb hξv,
      ckU, abs_neg, abs_of_pos (inv_pos.mpr hA), hv,
      inv_mul_cancel₀ hA.ne']
  refine ⟨ξ, hξ, yA, ?_⟩
  intro t ht
  exact (Poincare.aCt.enu g hξ ht
    ⟨hab.le, le_rfl⟩).trans vpa
private theorem oVu
    (g : RiemannianMetric 3 M) {η : ℝ → M} {a b t : ℝ}
    (ht : t ∈ Ico a b)
    (ahG : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
      g.edist (η s) (η r) = ENNReal.ofReal |s - r|) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ξ : ℝ → M,
      g.og ξ {t} ∧ EqOn ξ η (Icc a b ∩ Ioo (t - ρ) (t + ρ)) ∧
      g.cV (ξ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ξ t 1) = 1 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin 3)) M
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  obtain ⟨R, hR, hcompact, _⟩ := oVv g
    isOpen_univ (mem_univ (η t))
  let δ := min ((b - t) / 4) (R / 8)
  have hδ : 0 < δ := lt_min (by linarith [ht.2]) (by positivity)
  have hδb : δ ≤ (b - t) / 4 := min_le_left _ _
  have hδR : δ ≤ R / 8 := min_le_right _ _
  let x := max a (t - δ)
  let y := t + δ
  let z := t + 2 * δ
  have hxt : x ≤ t := max_le ht.1 (by linarith)
  have hax : a ≤ x := le_max_left _ _
  have hxl : t - δ ≤ x := le_max_right _ _
  have hxy : x < y := by dsimp [y]; linarith
  have hyz : y < z := by dsimp [y, z]; linarith
  have hzb : z ≤ b := by dsimp [z]; linarith
  have hyab : y ∈ Icc a b := by
    constructor
    · exact hax.trans hxy.le
    · exact hyz.le.trans hzb
  have hsub : Icc x z ⊆ Icc a b := Icc_subset_Icc hax hzb
  have hty : g.edist (η t) (η y) = ENNReal.ofReal δ := by
    rw [ahG t ⟨ht.1, ht.2.le⟩ y hyab]
    have hh : t - y = -δ := by dsimp [y]; ring
    rw [hh, abs_neg, abs_of_pos hδ]
  have hball : g.ball (η y) (R / 2) ⊆ g.ball (η t) R := by
    intro q hq
    change edist (η t) q < ENNReal.ofReal R
    have hq' : edist (η y) q < ENNReal.ofReal (R / 2) := hq
    calc
      edist (η t) q ≤ edist (η t) (η y) + edist (η y) q := edist_triangle _ _ _
      _ = ENNReal.ofReal δ + edist (η y) q := by
        change g.edist (η t) (η y) + edist (η y) q = _
        rw [hty]
      _ < ENNReal.ofReal δ + ENNReal.ofReal (R / 2) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hq'
      _ = ENNReal.ofReal (δ + R / 2) :=
        (ENNReal.ofReal_add hδ.le (by positivity)).symm
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith)
  have lq3 : Qk (closure (g.ball (η y) (R / 2))) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono hball)
  obtain ⟨ξ, hξ, heq, oM⟩ := vo7 g
    hxy hyz (show 0 < R / 2 by positivity) lq3
    (show y - x < R / 2 by dsimp [y]; linarith)
    (show z - y < R / 2 by dsimp [y, z]; linarith)
    (fun s hs r hr => ahG s (hsub hs) r (hsub hr))
  have htx : t ∈ Icc x y := ⟨hxt, by dsimp [y]; linarith⟩
  refine ⟨δ / 2, by positivity, ξ, ?_, ?_, oM t htx⟩
  · intro s hs
    simpa only [mem_singleton_iff.mp hs] using hξ t htx
  · intro s hs
    apply heq
    refine ⟨max_le hs.1.1 ?_, ?_⟩
    · linarith [hs.2.1]
    · dsimp [y]
      linarith [hs.2.2]
theorem vo3
    (g : RiemannianMetric 3 M) {η : ℝ → M} {a b : ℝ} (hab : a < b)
    (ahG : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
      g.edist (η s) (η r) = ENNReal.ofReal |s - r|)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ξ : ℝ → M,
      g.og ξ {t} ∧ EqOn ξ η (Icc a b ∩ Ioo (t - ρ) (t + ρ)) ∧
      g.cV (ξ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ξ t 1) = 1 := by
  rcases eq_or_lt_of_le ht.2 with htb | htb
  · subst t
    let ηr := fun s => η (a + b - s)
    have hrev (s : ℝ) (hs : s ∈ Icc a b) : a + b - s ∈ Icc a b := by
      constructor <;> linarith [hs.1, hs.2]
    have vpb : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
        g.edist (ηr s) (ηr r) = ENNReal.ofReal |s - r| := by
      intro s hs r hr
      rw [ahG (a + b - s) (hrev s hs) (a + b - r) (hrev r hr)]
      congr 1
      rw [show a + b - s - (a + b - r) = -(s - r) by ring, abs_neg]
    obtain ⟨ρ, hρ, ξ, hξ, heq, oM⟩ := oVu g
      (η := ηr) (t := a) ⟨le_rfl, hab⟩ vpb
    let ζ := fun s => ξ (a + b - s)
    have hζ : g.og ζ {b} := by
      have hf : ζ = fun s => ξ ((-1) * s + (a + b)) := by
        funext s
        dsimp only [ζ]
        congr 1
        ring
      rw [hf]
      intro s hs
      have hs' : s = b := mem_singleton_iff.mp hs
      subst s
      apply hξ.bip (-1) (a + b) b
      change (-1) * b + (a + b) = a
      ring
    have hζb : ζ b = ξ a := by simp only [ζ, add_sub_cancel_right]
    have hd := (hξ.aQV (by simp : a ∈ ({a} : Set ℝ)) (ξ a)
      (mem_extChartAt_source (ξ a))).1
    let v := deriv (fun s => extChartAt (𝓡 3) (ξ a) (ξ s)) a
    have hv : g.cV (ξ a) v = 1 :=
      (Poincare.aCt.eH6 g hξ (by simp) rfl hd).trans oM
    have hd' : Qr (fun s => extChartAt (𝓡 3) (ξ a) (ζ s)) (-v) b := by
      have hh : Qr (fun s => extChartAt (𝓡 3) (ξ a) (ξ s)) v (a + b - b) := by
        simpa only [add_sub_cancel_right] using hd
      simpa only [ζ, Function.comp_def, Function.comp_apply, Pi.sub_apply, id_eq,
        zero_sub, neg_one_smul] using
        hh.scomp b ((hasDerivAt_const b (a + b)).sub (hasDerivAt_id b))
    have vpd : g.cV (ζ b) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ζ b 1) = 1 := by
      rw [← Poincare.aCt.eH6 g hζ
        (by simp : b ∈ ({b} : Set ℝ)) hζb hd']
      have hsmul := ckU g (ξ a) (-1) v
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul, hv] using hsmul
    refine ⟨ρ, hρ, ζ, hζ, ?_, vpd⟩
    intro s hs
    have hr : a + b - s ∈ Icc a b ∩ Ioo (a - ρ) (a + ρ) :=
      ⟨hrev s hs.1, by constructor <;> linarith [hs.2.1, hs.2.2]⟩
    have hh := heq hr
    have fEL : a + b - (a + b - s) = s := by ring
    simpa only [ζ, ηr, fEL] using hh
  · exact oVu g ⟨ht.1, htb⟩ ahG
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
noncomputable def cRF
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) :
    r6 3 N.model.carrier 2 :=
  fun y a => N.scale * bax g N.forward y a -
    N.afY.inner y (a 0) (a 1)
theorem ifM
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) :
    vX (cRF N) := by
  have hpull : vX (bax g N.forward) := by
    constructor
    · intro y
      let A : MultilinearMap ℝ
          (fun _ : Fin 2 => Qd (𝓡 3) y) ℝ :=
        MultilinearMap.mk' (bax g N.forward y)
          (by
            intro a i u v
            fin_cases i <;> simp [bax, map_add])
          (by
            intro a i r v
            fin_cases i <;> simp [bax, map_smul])
      exact ⟨A, fun _ => rfl⟩
    · intro U hU X hX
      let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      have ht := N.aa6.contMDiff_tangentMap (m := ∞) (by simp)
      have h0 := ht.comp_contMDiffOn (hX 0)
      have h1 := ht.comp_contMDiffOn (hX 1)
      exact h0.inner_bundle h1
  have oq : vX
      (fun (y : N.model.carrier)
        (a : Fin 2 → Qd (𝓡 3) y) =>
        N.afY.inner y (a 0) (a 1)) := by
    constructor
    · intro y
      let A : MultilinearMap ℝ
          (fun _ : Fin 2 => Qd (𝓡 3) y) ℝ :=
        MultilinearMap.mk' (fun a => N.afY.inner y (a 0) (a 1))
          (by
            intro a i u v
            fin_cases i <;> simp [map_add])
          (by
            intro a i r v
            fin_cases i <;> simp [map_smul])
      exact ⟨A, fun _ => rfl⟩
    · intro U hU X hX
      let : Bundle.RiemannianBundle
          (Qd (𝓡 3) : N.model.carrier → Type _) :=
        ⟨N.afY.toRiemannianMetric⟩
      exact (hX 0).inner_bundle (hX 1)
  exact (hpull.const_mul N.scale).sub oq
theorem viX
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊)
    (x : N.model.carrier) (j : ℕ) (hj : j ≤ 2)
    (v : Fin (2 + j) → Qd (𝓡 3) x) :
    |N.aCP.aaC (cRF N) j x v| ≤
      epsilon * ∏ i, N.afY.cV x (v i) := by
  have hs := N.aCP.bdw
    (ifM N) j
  obtain ⟨A, hA⟩ := hs.1 x
  have h := bSa N.afY
    (N.aCP.aaC (cRF N) j)
    x A hA v
  have nQ := lpp N horder x j hj
  change N.afY.acp
    (N.aCP.aaC (cRF N) j)
    x < epsilon at nQ
  exact h.trans (mul_le_mul_of_nonneg_right nQ.le
    (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)))
end PoincareMT.nF.iG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
open PoincareMT
open PoincareMT.aO
open PoincareMT.abq
theorem oTJ
    {E : Type*} [Qg E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : Qu ℝ ∞ B)
    (hinv : ∀ y, (B y).IsInvertible)
    (hsymm : ∀ y u v, B y u v = B y v u)
    (afr : ∀ y w, B y y w = inner ℝ y w) :
    aaZ B 0 = 0 := by
  have hdiag (v : E) : aaZ B 0 v v = 0 := by
    simpa using fE8 hB
      hinv hsymm afr v 0
  have hsym (u v : E) :
      aaZ B 0 u v = aaZ B 0 v u := by
    apply cqW
      ((hB.differentiable (by simp)).differentiableAt)
    exact Filter.Eventually.of_forall hsymm
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have huv := hdiag (u + v)
  have huu := hdiag u
  have hvv := hdiag v
  have huv' := hsym u v
  simp only [map_add, add_apply] at huv
  rw [huv'] at huv
  rw [huu, hvv] at huv
  have mD : (aaZ B 0 v) u +
      (aaZ B 0 v) u = 0 := by
    simpa [add_assoc, add_left_comm, add_comm] using huv
  have hs : (2 : ℝ) • ((aaZ B 0 v) u) = 0 := by
    simpa [two_smul] using mD
  have bn2 : (aaZ B 0 v) u = 0 :=
    (smul_eq_zero.mp hs).resolve_left (by norm_num)
  exact huv'.trans bn2
theorem jCY
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (D : aO g)
    (afr : ∀ y w, g.jd y y w = inner ℝ y w) :
    D.bZ4 0 0 = 0 := by
  rw [D.gog 0 0]
  exact oTJ
    (contDiff_iff_contDiffAt.mpr (fun y => g.afL y))
    (fun y => g.akx y)
    (fun y u v => g.symm y u v) afr
theorem viH
    {g : RiemannianMetric 3 M} (D : aO g)
    {T : r6 3 M 2}
    (hT : vX T) (p x : M)
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin 3))
      (Qd (𝓡 3)) p).baseSet)
    (u : Qa ℝ (Fin 3))
    (a : Fin 2 → Qa ℝ (Fin 3))
    (hzero : ∀ i : Fin 2,
      D.bZ4 p x u (a i) = 0) :
    bSb p (D.j7 T) x
        (Fin.cons u a) =
      fderiv ℝ (fun z => bSb p T
        ((extChartAt (𝓡 3) p).symm z) a)
        (extChartAt (𝓡 3) p x) u := by
  have h := D.jjO hT p hx u a
  have hsum : ∑ i, bSb p T x
      (Function.update a i (D.bZ4 p x u (a i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hzero i]
    obtain ⟨A, hA⟩ := hT.1 x
    simp only [bSb, hA]
    apply A.map_coord_zero i
    simp [aOj]
  rw [hsum, sub_zero] at h
  exact h
end PoincareMT.nF.iG
end
section
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.Generalized.asS
theorem u5Z
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T aUx : ℝ)
    (kB : 0 < aUx) (ko : Icc (T - aUx) T ⊆ J)
    {c b : ℝ} (hc : 0 < c) (hcb : c < b) (hb : b < aUx)
    (P : adA F T 0 c) (Q : adA F T c b)
    (RP : a1F P) (RQ : a1F Q)
    (hjoin : P.curve c = Q.curve c) (eta : ℝ) (jh : 0 < eta) :
    ∃ R : adA F T 0 b,
      R.curve 0 = P.curve 0 ∧ R.curve b = Q.curve b ∧
      ag4 F T 0 b R.curve ≤
        ag4 F T 0 c P.curve +
          ag4 F T c b Q.curve + eta := by
  obtain ⟨α, hα, u50⟩ := RP.smooth.lkR
    (Real.sqrt_le_sqrt P.ordered.le) RP.acq RP.adn
  obtain ⟨β, hβ, u51⟩ := RQ.smooth.lkR
    (Real.sqrt_le_sqrt Q.ordered.le) RQ.acq RQ.adn
  let RA : a1F P := {
    curve := α
    domain := univ
    acq := isOpen_univ
    adn := subset_univ _
    smooth := hα.contMDiffOn
    agrees := fun s hs => (u50 hs).trans (RP.agrees s hs)
  }
  let RB : a1F Q := {
    curve := β
    domain := univ
    acq := isOpen_univ
    adn := subset_univ _
    smooth := hβ.contMDiffOn
    agrees := fun s hs => (u51 hs).trans (RQ.agrees s hs)
  }
  have hα0 : α 0 = P.curve 0 := by
    simpa only [RA, Real.sqrt_zero, zero_pow (by decide : 2 ≠ 0)] using
      RA.agrees                                   0 (show 0 ∈ abF 0 c from
        ⟨by simp, Real.sqrt_nonneg c⟩)
  have hαc : α (Real.sqrt c) = P.curve c := by
    simpa only [RA, Real.sq_sqrt hc.le] using
      RA.agrees (Real.sqrt c) (right_mem_Icc.mpr (Real.sqrt_le_sqrt hc.le))
  have hβc : β (Real.sqrt c) = Q.curve c := by
    simpa only [RB, Real.sq_sqrt hc.le] using
      RB.agrees (Real.sqrt c) (left_mem_Icc.mpr (Real.sqrt_le_sqrt hcb.le))
  have hβb : β (Real.sqrt b) = Q.curve b := by
    simpa only [RB, Real.sq_sqrt (hc.trans hcb).le] using
      RB.agrees (Real.sqrt b) (right_mem_Icc.mpr (Real.sqrt_le_sqrt hcb.le))
  obtain ⟨R, hR0, hRb, oOu⟩ := xT.lkU
    F jo T aUx kB ko b (hc.trans hcb) hb α β univ isOpen_univ
      (subset_univ _) hα.contMDiffOn hβ.contMDiffOn (Real.sqrt c)
      ⟨Real.sqrt_pos.mpr hc, Real.sqrt_lt_sqrt hc.le hcb⟩
      (hαc.trans (hjoin.trans hβc.symm)) eta jh
  have hA := acL.idj RA
  have hB := acL.idj RB
  change (∫ s in Real.sqrt 0..Real.sqrt c, xT.aM7 F T α s) =
    ag4 F T 0 c P.curve at hA
  rw [Real.sqrt_zero] at hA
  change (∫ s in Real.sqrt c..Real.sqrt b, xT.aM7 F T β s) =
    ag4 F T c b Q.curve at hB
  rw [hA, hB] at oOu
  exact ⟨R, hR0.trans hα0, hRb.trans hβb, oOu⟩
end PoincareMT.Generalized.asS
end
section
open Set
open scoped ContDiff
namespace PoincareMT.k6
open Proofs.M09
variable {E : Type*} [Qg E] [Qh ℝ E]
theorem vDJ (f g : ℝ → E) {c d s K : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K)
    (hKb : ∀ r ∈ Icc (-1 : ℝ) 1, ‖deriv bvQ r‖ ≤ K)
    (hs : s ∈ Icc (c - d) (c + d))
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    ‖deriv (bAF f g c d) s‖ ^ 2 ≤
      12 * ‖deriv f s‖ ^ 2 + 3 * ‖deriv g s‖ ^ 2 +
        3 * (K / d) ^ 2 * ‖g s - f s‖ ^ 2 := by
  have harg : (s - c) / d ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hd).mpr (by linarith [hs.1]),
      (div_le_iff₀ hd).mpr (by linarith [hs.2])⟩
  have alb : ‖bvQ ((s - c) / d)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (gAh _).1]
    exact (gAh _).2
  have hD : ‖deriv bvQ ((s - c) / d) / d‖ ≤ K / d := by
    rw [norm_div, Real.norm_of_nonneg hd.le]
    exact div_le_div_of_nonneg_right (hKb _ harg) hd.le
  have hterm : ‖(deriv bvQ ((s - c) / d) / d) • (g s - f s)‖ ≤
      (K / d) * ‖g s - f s‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  have hlast : ‖bvQ ((s - c) / d) • (deriv g s - deriv f s)‖ ≤
      ‖deriv g s‖ + ‖deriv f s‖ := by
    rw [norm_smul]
    exact (mul_le_mul alb (norm_sub_le _ _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hnorm : ‖deriv (bAF f g c d) s‖ ≤
      2 * ‖deriv f s‖ + ‖deriv g s‖ + (K / d) * ‖g s - f s‖ := by
    rw [(lvS f g c d s hf hg).deriv]
    have hsum := norm_add_le (deriv f s)
      ((deriv bvQ ((s - c) / d) / d) • (g s - f s))
    have hsum' := norm_add_le
      (deriv f s + (deriv bvQ ((s - c) / d) / d) • (g s - f s))
      (bvQ ((s - c) / d) • (deriv g s - deriv f s))
    linarith
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  nlinarith [sq_nonneg (2 * ‖deriv f s‖ - ‖deriv g s‖),
    sq_nonneg (2 * ‖deriv f s‖ - (K / d) * ‖g s - f s‖),
    sq_nonneg (‖deriv g s‖ - (K / d) * ‖g s - f s‖)]
end PoincareMT.k6
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
open PoincareMT.Proofs.M09
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem vEk
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set (ℝ × E))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v)
    (hsym : ∀ z ∈ U, ∀ v w : E, G z v w = G z w v)
    (s : ℝ) (y : E) (hz : (s, y) ∈ U) (v a w : E) :
    let C := a36 G
    let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun q => fderiv ℝ G (s, q) (1, 0)
    fderiv ℝ H y v a w - H y (C (s, y) v a) w - H y a (C (s, y) v w) =
      G (s, y) (fderiv ℝ C (s, y) (1, 0) v a) w +
        G (s, y) (fderiv ℝ C (s, y) (1, 0) v w) a := by
  let C := a36 G
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun q => fderiv ℝ G (s, q) (1, 0)
  have hGa := hG.contDiffAt (hU.mem_nhds hz)
  have hHa : ContDiffAt ℝ ∞ H y :=
    ((hGa.fderiv_right (m := ∞) (by simp)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  have fMx : ∀ᶠ q in 𝓝 y, ∀ b c : E, H q b c = H q c b := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hz)] with q hq
    apply c1v G (s, q)
      ((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
    filter_upwards [hU.mem_nhds hq] with z hz'
    exact hsym z hz'
  have vEt := c1v H y (hHa.differentiableAt (by simp)) fMx v w a
  have fO := jFW G U hU hG hpos s y hz v a w
  have kJ := jFW G U hU hG hpos s y hz v w a
  change G (s, y) (fderiv ℝ C (s, y) (1, 0) v a) w =
    (1 / 2 : ℝ) * (fderiv ℝ H y v a w + fderiv ℝ H y a v w - fderiv ℝ H y w v a) -
      H y (C (s, y) v a) w at fO
  change G (s, y) (fderiv ℝ C (s, y) (1, 0) v w) a =
    (1 / 2 : ℝ) * (fderiv ℝ H y v w a + fderiv ℝ H y w v a - fderiv ℝ H y a v w) -
      H y (C (s, y) v w) a at kJ
  rw [vEt, fMx.self_of_nhds (C (s, y) v w) a] at kJ
  dsimp only
  change fderiv ℝ H y v a w - H y (C (s, y) v a) w - H y a (C (s, y) v w) = _
  linarith
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem lt1 (D : aO g) (f : M → ℝ) (x : M)
    (hf : Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) :
    ∃ B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ,
      ∀ v w : Qd (𝓡 n) x, D.k8 f x v w = B v w := by
  refine ⟨(g.inner x).comp (D.connection (D.gradient f) x), ?_⟩
  intro v w
  exact D.aHf hf v w
theorem oXI (D : aO g)
    (f : M → ℝ) (x : M) (hf : ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x)
    {ι : Type*} [Fintype ι] :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x),
      D.laplacian f x = ∑ i, D.k8 f x (b i) (b i) := by
  obtain ⟨H, hH⟩ := lt1 D f x hf
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  let L : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ := {
    toFun := fun v => (H v).toLinearMap
    map_add' := by
      intro v w
      ext z
      exact congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => A z) (H.map_add v w)
    map_smul' := by
      intro c v
      ext z
      exact congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => A z) (H.map_smul c v) }
  let B : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
    ((LinearMap.toContinuousLinearMap : (TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
      (TangentSpace (𝓡 n) x →L[ℝ] ℝ)).toLinearMap.comp L).toContinuousLinearMap
  intro b
  have h := Proofs.M09.fiu B (g.orthonormalBasis x) b
  change (∑ i, H (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
    ∑ i, H (b i) (b i) at h
  change (∑ i, D.k8 f x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = _
  exact (Finset.sum_congr rfl (fun i _ => hH _ _)).trans
    (h.trans (Finset.sum_congr rfl (fun i _ => (hH _ _).symm)))
end PoincareMT.k6
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.k6
variable {E F : Type*} [Qg E] [Qh ℝ E]
  [Qg F] [Qh ℝ F]
theorem vDx
    {C : Set ℝ} {U : Set E} (hC : IsOpen C) (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f (C ×ˢ U))
    (B : ℝ × (F × F) → F × F) {s : ℝ} {x : E}
    (hs : s ∈ C) (hx : x ∈ U) (v : E)
    (hB : DifferentiableAt ℝ B
      (s, (f (s, x), deriv (fun r => f (r, x)) s)))
    (azn : ∀ y ∈ U, HasDerivAt
      (fun r => (f (r, y), deriv (fun t => f (t, y)) r))
      (B (s, (f (s, y), deriv (fun t => f (t, y)) s))) s) :
    let Y : ℝ → F := fun r => fderiv ℝ (fun y => f (r, y)) x v
    deriv (deriv Y) s =
      (fderiv ℝ B (s, (f (s, x), deriv (fun r => f (r, x)) s))
        (0, (Y s, deriv Y s))).2 := by
  let L : ℝ → E := fun u => x + u • v
  have hL : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hL0 : L 0 = x := by simp [L]
  let g : ℝ × ℝ → F := fun z => f (z.1, L z.2)
  let V : Set (ℝ × ℝ) := C ×ˢ (L ⁻¹' U)
  have hV : IsOpen V := hC.prod (hU.preimage hL.continuous)
  have hsg : (s, 0) ∈ V := ⟨hs, by simpa only [Set.mem_preimage, hL0] using hx⟩
  have hg : ContDiffOn ℝ ∞ g V := hf.comp
    (contDiff_fst.prodMk (hL.comp contDiff_snd)).contDiffOn
    (fun _ hz => hz)
  have hBg : DifferentiableAt ℝ B
      (s, Proofs.M09.cmB g (s, 0)) := by
    simpa only [Proofs.M09.cmB, g, hL0] using hB
  have vEv : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt
      (fun r => Proofs.M09.cmB g (r, u))
      (B (s, Proofs.M09.cmB g (s, u))) s := by
    filter_upwards [hL.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simpa only [hL0] using hx))] with u hu
    exact azn (L u) hu
  have aRK := Proofs.M09.lv7
    g B V hV hg s hsg hBg vEv
  let Y : ℝ → F := fun r => fderiv ℝ (fun y => f (r, y)) x v
  let Yg : ℝ → F := fun r => deriv (fun u => g (r, u)) 0
  have heq : Yg =ᶠ[𝓝 s] Y := by
    filter_upwards [hC.mem_nhds hs] with r hr
    have hfr : ContDiffOn ℝ ∞ (fun y => f (r, y)) U := hf.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => ⟨hr, hy⟩)
    have hdL : HasDerivAt L v 0 := by
      simpa only [L, id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd := ((hfr.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.comp_hasDerivAt_of_eq 0 hdL hL0.symm).deriv
  have kJ : deriv (deriv Yg) s =
      (fderiv ℝ B (s, Proofs.M09.cmB g (s, 0))
        (0, (Yg s, deriv Yg s))).2 := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, ContinuousLinearMap.coe_snd'] using (aRK.hasFDerivAt.snd).hasDerivAt.deriv
  rw [heq.deriv.deriv_eq, heq.deriv_eq, heq.eq_of_nhds] at kJ
  simpa only [Proofs.M09.cmB, g, hL0] using kJ
end PoincareMT.k6
end
section
open Set Filter Metric
open scoped ContDiff Topology
universe u v
namespace PoincareMT.k6
variable {K : Type v} [PseudoMetricSpace K] [CompactSpace K]
  {E F : Type u} [Qg E] [Qh ℝ E]
  [Qg F] [Qh ℝ F]
def jFV (f : C(K × E, F)) (φ : C(K, E)) : C(K, F) :=
  ⟨fun k => f (k, φ k), f.continuous.comp (continuous_id.prodMk φ.continuous)⟩
omit [Qh ℝ E] [Qh ℝ F] in
theorem vEq (f : C(K × E, F)) :
    Qp (jFV f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_snd.prodMk continuous_eval)
theorem vEr [FiniteDimensional ℝ E]
    (f : C(K × E, F)) (Df : C(K × E, E →L[ℝ] F))
    (hDf : ∀ k x, HasFDerivAt (fun y => f (k, y)) (Df (k, x)) x)
    (φ : C(K, E)) :
    HasFDerivAt (jFV f)
      (Proofs.M09.dSf (jFV Df φ)) φ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let B := closedBall (0 : E) (‖φ‖ + 1)
  let S : Set (K × E) := univ ×ˢ B
  have hcompact : Qk S := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, adh⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous Df.continuous.continuousOn) ε hε
  have iJ : ∀ᶠ ψ : C(K, E) in 𝓝 φ, ‖ψ - φ‖ < min 1 δ := by
    filter_upwards [ball_mem_nhds φ (lt_min zero_lt_one hδ)] with ψ hψ
    simpa only [mem_ball, dist_eq_norm] using hψ
  filter_upwards [iJ] with ψ hψ
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro k
  have hφ : φ k ∈ B := by
    change dist (φ k) 0 ≤ ‖φ‖ + 1
    rw [dist_zero_right]
    exact (φ.norm_coe_le_norm k).trans (le_add_of_nonneg_right zero_le_one)
  have hψk : ‖ψ k - φ k‖ ≤ ‖ψ - φ‖ := (ψ - φ).norm_coe_le_norm k
  have hψB : ψ k ∈ B := by
    change dist (ψ k) 0 ≤ ‖φ‖ + 1
    rw [dist_zero_right]
    calc
      ‖ψ k‖ = ‖(ψ k - φ k) + φ k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ψ k - φ k‖ + ‖φ k‖ := norm_add_le _ _
      _ ≤ 1 + ‖φ‖ := add_le_add
        (hψk.trans (lt_of_lt_of_le hψ (min_le_left _ _)).le) (φ.norm_coe_le_norm k)
      _ = ‖φ‖ + 1 := add_comm _ _
  have ahG : segment ℝ (φ k) (ψ k) ⊆ B :=
    (convex_closedBall (0 : E) (‖φ‖ + 1)).segment_subset hφ hψB
  have hbound : ∀ x ∈ segment ℝ (φ k) (ψ k), ‖Df (k, x) - Df (k, φ k)‖ ≤ ε := by
    intro x hx
    have hdist : dist x (φ k) < δ := by
      rw [dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hx).trans_lt
        (hψk.trans_lt (lt_of_lt_of_le hψ (min_le_right _ _)))
    have hprod : dist (k, x) (k, φ k) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist
    have cQ := adh (k, x) ⟨mem_univ _, ahG hx⟩ (k, φ k) ⟨mem_univ _, hφ⟩ hprod
    exact le_of_lt (by simpa only [dist_eq_norm] using cQ)
  have awd := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x (_ : x ∈ segment ℝ (φ k) (ψ k)) => (hDf k x).hasFDerivWithinAt)
    hbound (convex_segment (φ k) (ψ k))
    (left_mem_segment ℝ (φ k) (ψ k)) (right_mem_segment ℝ (φ k) (ψ k))
  exact awd.trans (mul_le_mul_of_nonneg_left hψk hε.le)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.k6
variable {n : ℕ} (U : TopologicalSpace.Opens (Qa ℝ (Fin n)))
theorem vEc (x y : U) (v : Qa ℝ (Fin n)) :
    Proofs.M09.aaf x v y = v := by
  change (mfderiv (𝓡 n) (𝓡 n)
    (Subtype.val : U → Qa ℝ (Fin n)) y).inverse v = v
  rw [Proofs.M11.cIN]
  change (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).inverse v = v
  simp
theorem vzz {g : RiemannianMetric n U}
    (D : aO g) (f : U → ℝ) (O : Set U) (hO : IsOpen O)
    (hf : Qf (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (y : ℝ → U) {s : ℝ} (hy : Qn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ y s)
    (hp : y s ∈ O) :
    deriv (deriv (fun r => f (y r))) s =
      D.k8 f (y s) (deriv (fun r => (y r).val) s) (deriv (fun r => (y r).val) s) +
        mvfderiv (𝓡 n) f (y s)
          (deriv (deriv (fun r => (y r).val)) s +
            (show EuclideanSpace ℝ (Fin n) from
              D.connection (fun _ : U => deriv (fun r => (y r).val) s) (y s)
                (deriv (fun r => (y r).val) s))) := by
  let p := y s
  let e := chartAt (Qa ℝ (Fin n)) p
  let q : ℝ → Qa ℝ (Fin n) := fun r => (y r).val
  let φ : Qa ℝ (Fin n) → ℝ := fun z => f (e.symm z)
  have hφ : ContDiffAt ℝ ∞ φ p.val := by
    have he : Qn (𝓡 n) (𝓡 n) ∞ e.symm p.val :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (by
        rw [U.dov]
        exact p.property))
    have hp' : e.symm p.val ∈ O := by
      rw [U.fQb]
      exact hp
    exact ((hf.contMDiffAt (hO.mem_nhds hp')).comp p.val he).contDiffAt
  have hq : ContDiffAt ℝ ∞ q s := (contMDiff_subtype_val.contMDiffAt.comp s hy).contDiffAt
  have heq : f =ᶠ[𝓝 p] (fun z => φ (e z)) := Eventually.of_forall (fun z => by
    dsimp only [φ, e]
    rw [U.lv1, U.fQb])
  have fO (v : Qa ℝ (Fin n)) :
      mvfderiv (𝓡 n) f p v = fderiv ℝ φ p.val v :=
    Proofs.M09.fis p f φ
      (hφ.differentiableAt (by simp)) heq v
  have hH := Proofs.M09.gAk D f p O hO hp hf
    (deriv q s) (deriv q s)
  have hconst : Proofs.M09.aaf p (deriv q s) =
      fun _ : U => deriv q s := funext (fun z => vEc U p z _)
  have hDφ := ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have heval : fderiv ℝ (fun z => fderiv ℝ φ z (deriv q s)) p.val (deriv q s) =
      fderiv ℝ (fderiv ℝ φ) p.val (deriv q s) (deriv q s) := by
    simpa using congrArg (fun L => L (deriv q s))
      (hDφ.clm_apply (hasFDerivAt_const (deriv q s) p.val)).fderiv
  change D.k8 f p (deriv q s) (deriv q s) =
    fderiv ℝ (fun z => fderiv ℝ φ z (deriv q s)) p.val (deriv q s) -
      fderiv ℝ φ p.val (D.connection (Proofs.M09.aaf p (deriv q s)) p
        (deriv q s)) at hH
  rw [heval, hconst] at hH
  have hcomp : (fun r => f (y r)) = fun r => φ (q r) := funext (fun r => by
    dsimp only [φ, q, e]
    rw [U.fQb])
  rw [hcomp, Proofs.M09.lv2 φ q s hφ hq]
  change _ = D.k8 f p (deriv q s) (deriv q s) +
    mvfderiv (𝓡 n) f p (deriv (deriv q) s + (show EuclideanSpace ℝ (Fin n) from
      D.connection (fun _ : U => deriv q s) p (deriv q s)))
  rw [hH, fO, map_add]
  ring
end PoincareMT.k6
end
section
open Set
open scoped ContDiff
namespace PoincareMT.k6
variable {E : Type*} [Qg E] [Qh ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [Qg F] [Qh ℝ F] [FiniteDimensional ℝ F]
set_option backward.isDefEq.respectTransparency false in
theorem oXP {q : E × ℝ → F} {U : Set E} {C : Set ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hC : Convex ℝ C) (hCd : UniqueDiffOn ℝ C)
    (hq : Qm ℝ ∞ q (U ×ˢ C)) {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ C)
    (hbij : Function.Bijective (fderiv ℝ (fun z => q (z, t)) x)) :
    ∃ V : Set (E × ℝ), IsOpen V ∧ (x, t) ∈ V ∧
      ∃ g : (E × ℝ) ≃ₜ (F × ℝ),
        EqOn (fun z => (q z, z.2)) g (V ∩ (U ×ˢ C)) ∧
        (∀ z, (g z).2 = z.2) ∧
        Qm ℝ ∞ g.symm (g '' (V ∩ (U ×ˢ C))) := by
  let S := U ×ˢ C
  have hS : UniqueDiffOn ℝ S := hU.uniqueDiffOn.prod hCd
  have hqs := (hq.differentiableOn (by simp) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  let A := fderivWithin ℝ q S (x, t)
  let L : (E × ℝ) →L[ℝ] (F × ℝ) := A.prod (ContinuousLinearMap.snd ℝ E ℝ)
  have hder : HasFDerivWithinAt (fun z : E × ℝ => (q z, z.2)) L S (x, t) :=
    hqs.prodMk hasFDerivAt_snd.hasFDerivWithinAt
  have hpair : HasFDerivAt (fun z : E => (z, t))
      ((ContinuousLinearMap.id ℝ E).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have sO : HasFDerivWithinAt (fun z => q (z, t))
      (A.comp ((ContinuousLinearMap.id ℝ E).prod 0)) U x :=
    hqs.comp x hpair.hasFDerivWithinAt
      (show MapsTo (fun z : E => (z, t)) U (U ×ˢ C) from fun _ hz => ⟨hz, ht⟩)
  have oD (W : E) : (L (W, 0)).1 = fderiv ℝ (fun z => q (z, t)) x W := by
    rw [(sO.hasFDerivAt (hU.mem_nhds hx)).fderiv]
    rfl
  have hbL : Function.Bijective L :=
    (Proofs.M09.jFX L _ (fun _ => rfl) oD).mpr hbij
  let e : (E × ℝ) ≃L[ℝ] (F × ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap hbL).toContinuousLinearEquiv
  have he : (e : (E × ℝ) →L[ℝ] (F × ℝ)) = L := ContinuousLinearMap.ext (fun _ => rfl)
  obtain ⟨V, hV, hxV, g, hgf, hgt, hgs, _⟩ := vEA
    (hUc.prod hC) hS (hq.prodMk contDiffOn_snd) (fun _ _ => rfl) ⟨hx, ht⟩ e
    (he.trans (hder.fderivWithin (hS (x, t) ⟨hx, ht⟩)).symm) (fun _ => rfl)
  exact ⟨V, hV, hxV, g, hgf, hgt, hgs⟩
end PoincareMT.k6
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
variable {E : Type*} [Qg E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
theorem vEB {C : Set ℝ} {U : Set E}
    (hC : UniqueDiffOn ℝ C) (hU : IsOpen U) (α : E × ℝ → E)
    (hα : Qm ℝ ∞ α (U ×ˢ C)) {x₀ : E} (hx₀ : x₀ ∈ U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ C) (hi : ∀ x ∈ U, α (x, t₀) = x) :
    ∀ᶠ r in 𝓝[C] t₀, Function.Bijective (fderiv ℝ (fun x => α (x, r)) x₀) := by
  let f : ℝ × E → E := fun z => α (z.2, z.1)
  have hf : Qm ℝ ∞ f (C ×ˢ U) :=
    hα.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩)
  let D := M08.auF C U f
  have hd (r : ℝ) (hr : r ∈ C) :
      HasFDerivAt (fun x => α (x, r)) (D (r, x₀)) x₀ :=
    M08.bdT hU f hf hr hx₀
  have aro : (fun x => α (x, t₀)) =ᶠ[𝓝 x₀] id := by
    filter_upwards [hU.mem_nhds hx₀] with x hx
    exact hi x hx
  have hD₀ : D (t₀, x₀) = ContinuousLinearMap.id ℝ E := by
    have h := (hd t₀ ht₀).fderiv
    rw [aro.fderiv_eq, fderiv_id] at h
    exact h.symm
  have hc : Ql (fun r => D (r, x₀)) C :=
    (M08.btF hC hU f hf).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr, hx₀⟩)
  have eLD : Function.Injective (D (t₀, x₀)) := by
    rw [hD₀]
    exact Function.injective_id
  have iJ : ∀ᶠ r in 𝓝[C] t₀, Function.Injective (D (r, x₀)) :=
    (hc t₀ ht₀).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds eLD)
  filter_upwards [iJ, self_mem_nhdsWithin] with r hr hrC
  rw [(hd r hrC).fderiv]
  exact ⟨hr, (D (r, x₀)).toLinearMap.injective_iff_surjective.mp hr⟩
theorem vEC {C : Set ℝ} {U : Set E}
    (hU : IsOpen U) (α : E × ℝ → E) (hα : Qm ℝ ∞ α (U ×ˢ C))
    {x₀ : E} (hx₀ : x₀ ∈ U) {r : ℝ} (hr : r ∈ C)
    (hbij : Function.Bijective (fderiv ℝ (fun x => α (x, r)) x₀)) :
    ∃ V : Set E, IsOpen V ∧ α (x₀, r) ∈ V ∧ ∃ β : E × ℝ → E,
      Qm ℝ ∞ β (V ×ˢ C) ∧ ∀ y ∈ V,
        β (y, r) = y ∧ ∃ x ∈ U, ∀ s : ℝ, β (y, s) = α (x, s) := by
  let f := fun x => α (x, r)
  have hf : Qm ℝ ∞ f U :=
    hα.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx => ⟨hx, hr⟩)
  obtain ⟨e, hx, heU, he, bdi, _⟩ :=
    Proofs.M09.ijc f U hU hf x₀ hx₀ hbij
  let β : E × ℝ → E := fun z => α (e.symm z.1, z.2)
  have hβ : Qm ℝ ∞ β (e.target ×ˢ C) :=
    hα.comp ((bdi.comp contDiffOn_fst (fun _ hz => hz.1)).prodMk contDiffOn_snd)
      (fun _ hz => ⟨heU (e.map_target hz.1), hz.2⟩)
  have hcenter : α (x₀, r) ∈ e.target := by
    have h := e.map_source hx
    rwa [he] at h
  refine ⟨e.target, e.open_target, hcenter, β, hβ, ?_⟩
  intro y hy
  refine ⟨?_, e.symm y, heU (e.map_target hy), fun _ => rfl⟩
  change f (e.symm y) = y
  rw [← he]
  exact e.right_inv hy
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type v} [Qb C]
  [Qc (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {K : mO}
  (e : auf G.e9 (G.oZ.interval K) C)
  (g : aPa e)
theorem vKr
    (t : (G.oZ.interval K).Point) (c : C)
    (v : Qd (gI n) (t, c)) :
    G.e9.aou (e.tol9 (t, c))
      (mfderiv (gI n) (gI n) e.tol9 (t, c) v) =
      g.abS t c v.2 := by
  let J := G.oZ.interval K
  have ht : v.1 = J.aWs t v.1 • J.apD t := by
    apply (J.aWs t).injective
    simp only [map_smul, ayA.apD,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hd := mfderiv_prod_eq_add_apply (p := (t, c))
    (e.smooth.mdifferentiableAt (by simp)) (v := (v.1, v.2))
  rw [ht, map_smul, e.bqJ, ← g.abS_eq] at hd
  change G.e9.aou _
    (mfderiv (gI n) (gI n) e.tol9 (t, c) (v.1, v.2)) = _
  rw [ht, hd, map_add, map_smul, iih,
    smul_zero, zero_add, G.e9.bIL]
theorem vKn
    (θ : ℝ → (G.oZ.interval K).Point) (q : ℝ → C)
    {S : Set ℝ} {s : ℝ}
    (hθ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ S s)
    (hq : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (𝓡 n) q S s)
    (hS : Ja ℝ S s) :
    bcs G (fun r => e.tol9 (θ r, q r)) S s =
      g.abS (θ s) (q s) (acy q S s) := by
  have hβ := hθ.prodMk hq
  have hd := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp_mfderivWithin s (e.smooth.mdifferentiableAt (by simp))
      hβ hS.uniqueMDiffWithinAt)
  have hsp := congrArg (fun L => (L (1 : ℝ)).2)
    (mfderivWithin_prodMk hθ hq hS.uniqueMDiffWithinAt)
  change (mfderivWithin (𝓘(ℝ, ℝ)) (gI n)
    (fun r => (θ r, q r)) S s 1).2 = acy q S s at hsp
  unfold bcs
  dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply] at hd
  erw [hd, vKr e g, hsp]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
open Proofs.M09
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
  (α β : ℝ → G.Point)
noncomputable def cbl (c d s : ℝ) : G.Point :=
  (G.jN.cylinder b).tol9 ((lift (β s)).1,
    (G.jN.wA b).bCZ (lift (α s)).2
      (bvQ ((s - c) / d) • ((lift (β s)).2.val - (lift (α s)).2.val)))
theorem vIF (c d s : ℝ)
    (hβ : (G.jN.cylinder b).tol9 (lift (β s)) = β s) :
    G.e9.rW (cbl b lift α β c d s) =
      G.e9.rW (β s) := by
  rw [cbl, (G.jN.cylinder b).asE]
  exact ((G.jN.cylinder b).asE (lift (β s))).symm.trans
    (congrArg G.e9.rW hβ)
theorem vII {c d s : ℝ} (hd : 0 < d) (hs : s ≤ c - d)
    (hα : (G.jN.cylinder b).tol9 (lift (α s)) = α s)
    (htime : (lift (α s)).1 = (lift (β s)).1) :
    cbl b lift α β c d s = α s := by
  have hχ : bvQ ((s - c) / d) = 0 :=
    lw5 ((div_le_iff₀ hd).mpr (by linarith))
  simp only [cbl, hχ, zero_smul, TopologicalSpace.Opens.cIL, ← htime,
    Prod.mk.eta, hα]
theorem vIJ {c d s : ℝ} (hd : 0 < d) (hs : c + d ≤ s)
    (hβ : (G.jN.cylinder b).tol9 (lift (β s)) = β s) :
    cbl b lift α β c d s = β s := by
  have hχ : bvQ ((s - c) / d) = 1 :=
    lw4 ((le_div_iff₀ hd).mpr (by linarith))
  have hshift : (G.jN.wA b).bCZ (lift (α s)).2
      ((lift (β s)).2.val - (lift (α s)).2.val) = (lift (β s)).2 := by
    apply Subtype.ext
    rw [(G.jN.wA b).dCm (by
      simpa only [add_sub_cancel] using (lift (β s)).2.property), add_sub_cancel]
  simp only [cbl, hχ, one_smul, hshift, Prod.mk.eta, hβ]
theorem vIH {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qf (gI n) (gI n) ∞ lift U)
    {k : ℕ∞ω} (hk : k ≤ ∞) {c d s : ℝ}
    (hα : Qn (𝓘(ℝ, ℝ)) (gI n) k α s)
    (hβ : Qn (𝓘(ℝ, ℝ)) (gI n) k β s)
    (hαU : α s ∈ U) (hβU : β s ∈ U)
    (hmem : bAF (fun t => (lift (α t)).2.val)
      (fun t => (lift (β t)).2.val) c d s ∈ G.jN.wA b) :
    Qn (𝓘(ℝ, ℝ)) (gI n) k (cbl b lift α β c d) s := by
  have hA := (((hlift _ hαU).contMDiffAt (hU.mem_nhds hαU)).of_le hk).comp s hα
  have hB := (((hlift _ hβU).contMDiffAt (hU.mem_nhds hβU)).of_le hk).comp s hβ
  have hAv : Qn (𝓘(ℝ, ℝ)) (𝓡 n) k (fun t => (lift (α t)).2.val) s :=
    contMDiff_subtype_val.contMDiffAt.comp s hA.snd
  have hBv : Qn (𝓘(ℝ, ℝ)) (𝓡 n) k (fun t => (lift (β t)).2.val) s :=
    contMDiff_subtype_val.contMDiffAt.comp s hB.snd
  have hχ : Qn (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) k
      (fun t => bvQ ((t - c) / d)) s :=
    ((gAs.of_le hk).comp
      ((contDiff_id.sub contDiff_const).div_const d)).contMDiff.contMDiffAt
  have hshift := hχ.smul (hBv.sub hAv)
  have oD := ((((G.jN.wA b).dCp _ hmem).contMDiffAt
    ((G.jN.wA b).d84.mem_nhds hmem)).of_le hk).comp s
      (hA.snd.prodMk hshift)
  exact ((G.jN.cylinder b).smooth.of_le hk).contMDiffAt.comp s
    (hB.fst.prodMk oD)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6.cIR
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
  {q : zH G T τ₁ τ₂ x y}
  {p : zH G T τ₁ c x (q.curve c)} (D : cIR q p)
theorem lxx {s : ℝ} (hs : s ∈ Icc (c - D.radius) c) :
    (D.lift (p.curve s)).1 = (D.lift (q.curve s)).1 := by
  have aMf : s ∈ Icc (c - D.radius) (c + D.radius) :=
    ⟨hs.1, by linarith [hs.2, D.radius_pos]⟩
  apply Subtype.ext
  rw [D.ijN _ (D.fiG s hs), D.ijN _ (D.d9j s aMf),
    p.ay6 s ⟨D.c1x.le.trans hs.1, hs.2⟩,
    q.ay6 s ⟨D.c1x.le.trans hs.1, aMf.2.trans D.eQ4.le⟩]
theorem o1A (a d : ℝ) {s : ℝ} (hs : s ∈ Icc (c - D.radius) c) :
    Proofs.M09.bAF (fun t => (D.lift (p.curve t)).2.val)
      (fun t => (D.lift (q.curve t)).2.val) a d s ∈ D.euo := by
  apply Proofs.M09.lw3 _ _ _ _ _ _ D.o1B
  · exact D.lxz _ (D.fiG s hs)
  · exact D.lxz _ (D.d9j s
      ⟨hs.1, by linarith [hs.2, D.radius_pos]⟩)
end PoincareMT.k6.cIR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem fQr
    {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
    (R : agU G p) {J : Set ℝ}
    (hsub : J ⊆ nU τ₁ τ₂) {s : ℝ} (hs : s ∈ J)
    (hJ : Ja ℝ J s) :
    bcs G R.curve J s = R.zP s := by
  unfold bcs
  rw [mfderivWithin_subset hsub hJ.uniqueMDiffWithinAt
    ((R.smooth.mono R.adn s (hsub hs)).mdifferentiableWithinAt (by simp))]
  exact (d80 R (hsub hs)).symm
theorem jFo
    {T₁ T₂ τ₁ τ₂ σ₁ σ₂ : ℝ} {x₁ y₁ x₂ y₂ : G.Point}
    {p₁ : zH G T₁ τ₁ τ₂ x₁ y₁} {p₂ : zH G T₂ σ₁ σ₂ x₂ y₂}
    (R₁ : agU G p₁) (R₂ : agU G p₂) {J : Set ℝ}
    (hsub₁ : J ⊆ nU τ₁ τ₂)
    (cmA : J ⊆ nU σ₁ σ₂)
    (heq : EqOn R₁.curve R₂.curve J) {s : ℝ} (hs : s ∈ J)
    (hJ : Ja ℝ J s) :
    HEq (R₁.zP s) (R₂.zP s) := by
  rw [← fQr R₁ hsub₁ hs hJ,
    ← fQr R₂ cmA hs hJ]
  exact d9d heq hs
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.k6
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qc (Qa ℝ (Fin n)) M]
  [Qc (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem vzc (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x),
      D.z6 x = ∑ i, ∑ j, (D.e4 x (e i) (e j)) ^ 2 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) x
  intro e
  have hb := Proofs.M09.lut
    (Proofs.M09.dCn g D.v9
      D.dBG.2.1 x) (g.orthonormalBasis x) e
  simpa only [Proofs.M09.d82, aO.v9,
    Matrix.cons_val_zero, Matrix.cons_val_one, aO.z6] using hb
theorem eQn
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qd (𝓡 n) y,
      g.inner y a b = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y a)
        (mfderiv (𝓡 n) (𝓡 n) f y b))
    {x : M} (hx : x ∈ U) : D.z6 x = D'.z6 (f x) := by
  let e : Qd (𝓡 n) x ≃ₗ[ℝ] Qd (𝓡 n) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
      (g.aXJ h x (fun a b => (d7 x hx a b).symm))
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner (fun a b => (d7 x hx a b).symm)
  rw [vzc D' (f x) ((g.orthonormalBasis x).map e')]
  change (∑ i, ∑ j, (D.e4 x (g.orthonormalBasis x i)
      (g.orthonormalBasis x j)) ^ 2) =
    ∑ i, ∑ j, (D'.e4 (f x) (e (g.orthonormalBasis x i))
      (e (g.orthonormalBasis x j))) ^ 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun r : ℝ => r ^ 2)
    (D.bgB D' hU hf d7 hx _ _)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vxT (q : G.Point) {C : ℝ}
    (m5 : ∀ v w : G.Horizontal q, |arB G.wC q v w| ≤
      C * Real.sqrt (G.e9.q8.inner q v v) *
        Real.sqrt (G.e9.q8.inner q w w)) :
    |afA G.wC q| ≤ (n : ℝ) * C := by
  let S := G.slices (G.e9.rW q)
  let qs : S.Point := aOx G.slices q
  let D := G.wC.at1 (G.e9.rW q)
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : S.Point → Type _) :=
    ⟨S.abN.toRiemannianMetric⟩
  let b := S.abN.orthonormalBasis qs
  have hnorm (i) : G.e9.q8.inner q
      (S.aoE qs (b i)) (S.aoE qs (b i)) = 1 := by
    change G.e9.q8.inner qs.val
      (S.aoE qs (b i)) (S.aoE qs (b i)) = 1
    rw [← S.ahN qs]
    exact b.inner_eq_one i
  have hbound (i) : |D.e4 qs (b i) (b i)| ≤ C := by
    have h := m5 (S.aoE qs (b i)) (S.aoE qs (b i))
    simpa only [arB, S, qs, D, ContinuousLinearEquiv.symm_apply_apply,
      hnorm, Real.sqrt_one, mul_one] using h
  change |∑ i, D.e4 qs (b i) (b i)| ≤ _
  calc
    _ ≤ ∑ i, |D.e4 qs (b i) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qd (𝓡 n) qs)), C :=
      Finset.sum_le_sum (fun i _ => hbound i)
    _ = _ := by
      have hdim : Module.finrank ℝ (Qd (𝓡 n) qs) = n := by
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
        simp
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
variable {T b : ℝ} {x y : G.Point} {p : zH G T 0 b x y}
theorem vxU
    (j5 : aaM.{u} n) (R : agU G p)
    (E : ahK G R.curve (nU 0 b)
      R.zP)
    (aCz : ∀ s ∈ nU 0 b, ∀ W,
      aCy G R E s W = 0)
    {H CR bjh : ℝ} (hH : Real.sqrt b ≤ H) (hCR : 0 ≤ CR) (ckB : 0 ≤ bjh)
    (m5 : ∀ s ∈ nU 0 b, ∀ v w : G.Horizontal (R.curve s),
      |arB G.wC (R.curve s) v w| ≤
        CR * Real.sqrt (G.e9.q8.inner (R.curve s) v v) *
          Real.sqrt (G.e9.q8.inner (R.curve s) w w))
    (oR : ∀ s ∈ nU 0 b, ∀ v : G.Horizontal (R.curve s),
      |aKR G (R.curve s) v.val| ≤
        bjh * Real.sqrt (G.e9.q8.inner (R.curve s) v v))
    {r : ℝ} (hr : r ∈ nU 0 b) :
    Real.sqrt b * (G.e9.q8.inner (R.curve r)
      (R.zP r) (R.zP r) + 1) ≤
      Real.exp ((2 * H ^ 2 * bjh + 4 * H * CR) * Real.sqrt b) *
        (2 * ag5 G p + 4 * ((n : ℝ) * CR) * (Real.sqrt b) ^ 3 +
          Real.sqrt b) := by
  let e : ℝ → ℝ := fun s => G.e9.q8.inner (R.curve s)
    (R.zP s) (R.zP s)
  let d : ℝ → ℝ := fun s => 4 * s ^ 2 *
    aKR G (R.curve s) (R.zP s).val -
      4 * s * arB G.wC (R.curve s)
        (R.zP s) (R.zP s)
  let A := 2 * H ^ 2 * bjh + 4 * H * CR
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg b).trans hH
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : nU 0 b = Icc 0 (Real.sqrt b) := by
    simp only [nU, Real.sqrt_zero]
  have he (s : ℝ) : 0 ≤ e s := by
    exact (G.e9.q8.toRiemannianMetric.toCore (R.curve s)).re_inner_nonneg _
  have hc : Ql e (Icc 0 (Real.sqrt b)) := by
    simpa only [← hC] using (jEU R).continuousOn
  have hd (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt b)) :
      HasDerivWithinAt e (d s) (Icc 0 (Real.sqrt b)) s := by
    simpa only [hC, e, d] using oXV R E
      (hC.symm ▸ hs) (aCz s (hC.symm ▸ hs))
  have hbound (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt b)) : |d s| ≤ A * (e s + 1) := by
    have cPw := m5 s (hC.symm ▸ hs) (R.zP s) (R.zP s)
    have vxV : |arB G.wC (R.curve s)
        (R.zP s) (R.zP s)| ≤ CR * e s := by
      change |arB G.wC (R.curve s)
        (R.zP s) (R.zP s)| ≤
          CR * Real.sqrt (e s) * Real.sqrt (e s) at cPw
      rwa [mul_assoc, Real.mul_self_sqrt (he s)] at cPw
    exact Proofs.M09.lt8 s H CR bjh (e s) _ _ hs.1
      (hs.2.trans hH) hCR ckB (he s) (oR s (hC.symm ▸ hs) _) vxV
  have hRc : Ql (fun s => afA G.wC (R.curve s))
      (Icc 0 (Real.sqrt b)) := by
    simpa only [← hC] using (iib j5 R).continuousOn
  have hR (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt b)) :
      -((n : ℝ) * CR) ≤ afA G.wC (R.curve s) :=
    (abs_le.mp (vxT (R.curve s)
      (m5 s (hC.symm ▸ hs)))).1
  have h := vxW e d
    (fun s => afA G.wC (R.curve s)) (Real.sqrt_nonneg b)
    hA (mul_nonneg (Nat.cast_nonneg n) hCR) hc (fun s _ => he s) hd hbound hRc hR
    (hC ▸ hr)
  have afT : (∫ s in (0 : ℝ)..Real.sqrt b,
      2 * s ^ 2 * afA G.wC (R.curve s) + (1 / 2 : ℝ) * e s) =
      ag5 G p := by
    simpa only [Real.sqrt_zero, bI0, e] using
      fPU R
  rwa [afT] at h
theorem oXT
    (j5 : aaM.{u} n) (R : agU G p)
    (E : ahK G R.curve (nU 0 b)
      R.zP)
    (aCz : ∀ s ∈ nU 0 b, ∀ W,
      aCy G R E s W = 0)
    {δ H CR bjh D : ℝ} (hδ : 0 < δ) (hδb : δ ≤ Real.sqrt b)
    (hH : Real.sqrt b ≤ H) (hCR : 0 ≤ CR) (ckB : 0 ≤ bjh) (hD : 0 ≤ D)
    (hL : ag5 G p ≤ D)
    (m5 : ∀ s ∈ nU 0 b, ∀ v w : G.Horizontal (R.curve s),
      |arB G.wC (R.curve s) v w| ≤
        CR * Real.sqrt (G.e9.q8.inner (R.curve s) v v) *
          Real.sqrt (G.e9.q8.inner (R.curve s) w w))
    (oR : ∀ s ∈ nU 0 b, ∀ v : G.Horizontal (R.curve s),
      |aKR G (R.curve s) v.val| ≤
        bjh * Real.sqrt (G.e9.q8.inner (R.curve s) v v))
    {r : ℝ} (hr : r ∈ nU 0 b) :
    let A := 2 * H ^ 2 * bjh + 4 * H * CR
    let B := Real.exp (A * H) * (2 * D + 4 * ((n : ℝ) * CR) * H ^ 3 + H)
    G.e9.q8.inner (R.curve r)
      (R.zP r) (R.zP r) + 4 * r ^ 2 ≤
      (Real.sqrt (B / δ + 4 * H ^ 2)) ^ 2 := by
  let e := G.e9.q8.inner (R.curve r)
    (R.zP r) (R.zP r)
  let A := 2 * H ^ 2 * bjh + 4 * H * CR
  let C := (n : ℝ) * CR
  let B := Real.exp (A * H) * (2 * D + 4 * C * H ^ 3 + H)
  change e + 4 * r ^ 2 ≤ (Real.sqrt (B / δ + 4 * H ^ 2)) ^ 2
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg b).trans hH
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg n) hCR
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he : 0 ≤ e :=
    (G.e9.q8.toRiemannianMetric.toCore (R.curve r)).re_inner_nonneg _
  have adh := vxU j5 R E aCz hH hCR ckB m5 oR hr
  have hterm : 2 * ag5 G p + 4 * C * (Real.sqrt b) ^ 3 + Real.sqrt b ≤
      2 * D + 4 * C * H ^ 3 + H := by
    gcongr
  have hbound : Real.sqrt b * (e + 1) ≤ B := by
    apply adh.trans
    calc
      _ ≤ Real.exp (A * Real.sqrt b) * (2 * D + 4 * C * H ^ 3 + H) :=
        mul_le_mul_of_nonneg_left hterm (Real.exp_nonneg _)
      _ ≤ B := by
        apply mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hA))
        positivity
  have heB : e ≤ B / δ := by
    rw [le_div_iff₀ hδ]
    have h := (mul_le_mul_of_nonneg_right hδb (by linarith : 0 ≤ e + 1)).trans hbound
    nlinarith
  have hr0 : 0 ≤ r := by simpa only [Real.sqrt_zero] using hr.1
  have hrH : r ≤ H := hr.2.trans hH
  rw [Real.sq_sqrt (by positivity : 0 ≤ B / δ + 4 * H ^ 2)]
  nlinarith [sq_le_sq₀ hr0 hH0 |>.mpr hrH]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x q0 : G.Point}
theorem vx0 (hτ : 0 < τ)
    (htime : G.e9.rW q0 = T - τ)
    {U : Set G.Point} (hU : U ∈ 𝓝 q0) {C : ℝ} (hC : 0 ≤ C) :
    ∃ O : Set G.Point, IsOpen O ∧ q0 ∈ O ∧
      ∀ q ∈ O, ∀ p : zH G T 0 (T - G.e9.rW q) x q,
        ∀ R : agU G p,
          (∀ s ∈ nU 0 (T - G.e9.rW q),
            G.e9.q8.inner (R.curve s)
              (R.zP s) (R.zP s) + 4 * s ^ 2 ≤ C ^ 2) →
          τ < T - G.e9.rW q → p.curve τ ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := vxM G.e9 hU
  have ht : Qw (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have vx2 : Qp G.e9.rW := ht.continuous
  let d : G.Point → ℝ := fun q =>
    C * (Real.sqrt (T - G.e9.rW q) - Real.sqrt τ)
  have hdc : Qp d := continuous_const.mul
    ((Real.continuous_sqrt.comp (continuous_const.sub vx2)).sub continuous_const)
  let O := {q | cbi G.e9 q0 q < ENNReal.ofReal (ε / 2)} ∩
    {q | d q < ε / 2}
  have hO : IsOpen O :=
    (isOpen_lt (vxL G.e9 q0) continuous_const).inter
      (isOpen_lt hdc continuous_const)
  have hq0 : q0 ∈ O := by
    constructor
    · change cbi G.e9 q0 q0 < ENNReal.ofReal (ε / 2)
      rw [lt6]
      exact ENNReal.ofReal_pos.mpr (half_pos hε)
    · change C * (Real.sqrt (T - G.e9.rW q0) - Real.sqrt τ) < ε / 2
      rw [htime, sub_sub_cancel, sub_self, mul_zero]
      exact half_pos hε
  refine ⟨O, hO, hq0, ?_⟩
  intro q hq p R zQ hτb
  let b := T - G.e9.rW q
  have hb : 0 < b := hτ.trans hτb
  have hτr : Real.sqrt τ ∈ nU 0 b := by
    exact ⟨by simpa only [Real.sqrt_zero] using Real.sqrt_nonneg τ,
      Real.sqrt_le_sqrt hτb.le⟩
  have hbr : Real.sqrt b ∈ nU 0 b := by
    exact ⟨by simpa only [Real.sqrt_zero] using Real.sqrt_nonneg b, le_rfl⟩
  have hRτ : R.curve (Real.sqrt τ) = p.curve τ := by
    simpa only [Real.sq_sqrt hτ.le] using R.agrees (Real.sqrt τ) hτr
  have hRb : R.curve (Real.sqrt b) = q := by
    simpa only [Real.sq_sqrt hb.le] using
      (R.agrees (Real.sqrt b) hbr).trans
        (by simpa only [Real.sq_sqrt hb.le] using p.aQy)
  have htail := vxP R hτr.1 le_rfl
    (Real.sqrt_le_sqrt hτb.le) hC (fun s hs => zQ s
      ⟨hτr.1.trans hs.1.le, hs.2.le⟩)
  rw [hRτ, hRb, oXU] at htail
  apply hεU
  calc
    cbi G.e9 q0 (p.curve τ) ≤
        cbi G.e9 q0 q +
          cbi G.e9 q (p.curve τ) :=
      vxK G.e9 q0 q (p.curve τ)
    _ ≤ cbi G.e9 q0 q + ENNReal.ofReal (d q) :=
      add_le_add le_rfl htail
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add hq.1 ((ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr hq.2)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
      congr 1
      ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
noncomputable def aME (V : aoo G p R) (z : ℝ × ℝ) : ℝ :=
  2 * z.1 ^ 2 * afA G.wC (V.wJ z.1 z.2) +
    (1 / 2 : ℝ) * G.e9.q8.inner (V.wJ z.1 z.2)
      (b6d V z.1 z.2) (b6d V z.1 z.2)
private theorem dor (V : aoo G p R) :
    IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
set_option maxHeartbeats 1000000 in
theorem b6e (j5 : aaM.{u} n)
    (V : aoo G p R) :
    Qm ℝ ∞ (aME V)
      (nU τ₁ τ₂ ×ˢ V.afZ) := by
  let S := nU τ₁ τ₂ ×ˢ V.afZ
  let α := fun z : ℝ × ℝ => V.wJ z.1 z.2
  have hα : Qf (𝓘(ℝ, ℝ × ℝ)) (gI n) ∞ α S := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact V.azM.mono V.aA2
  have hA : Qf (𝓘(ℝ, ℝ × ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × ℝ => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (α z) (b6d V z.1 z.2)) S := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact oYt V
  have d7 := G.e9.q8.contMDiff.comp_contMDiffOn hα
  have hpair := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial G.Point ℝ) hA hA
  have hg : Qf (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun z => G.e9.q8.inner (α z)
        (b6d V z.1 z.2) (b6d V z.1 z.2)) S := by
    intro z hz
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      using (Bundle.contMDiffWithinAt_totalSpace.mp (hpair z hz)).2
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hR := (H.bdO.comp_contMDiffOn hα).contDiffOn
  exact ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul hR).add
    (contDiffOn_const.mul hg.contDiffOn)
private theorem eQC {q r : G.Point} (h : q = r) (v w : G.Horizontal r) :
    G.e9.q8.inner q (h.symm ▸ v) (h.symm ▸ w) =
      G.e9.q8.inner r v w := by
  cases h
  rfl
theorem vCS (V : aoo G p R)
    {s u : ℝ} (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hu : u ∈ V.afZ) :
    aME V (s, u) =
      aD5 G (fun r => V.family r u) (V.dbK u) (s ^ 2) * (2 * s) := by
  have hs0 : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt hs.1
  have heq := V.azL s ⟨hs.1.le, hs.2.le⟩ u hu
  unfold aME aD5
  rw [vzE V hs hu, eQC heq, heq,
    Real.sqrt_sq hs0.le]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem jE3 (V : aoo G p R)
    {u : ℝ} (hu : u ∈ V.afZ) :
    a5G V u =
      ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aME V (s, u) := by
  have hle := Real.sqrt_le_sqrt p.ad4.le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.sqrt τ₁) (b := Real.sqrt τ₂)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
    (g := aD5 G (fun r => V.family r u) (V.dbK u))
    (continuous_id.pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (fun s hs => by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg τ₁).trans hs.1.le))
  have afT : a5G V u =
      ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        aD5 G (fun r => V.family r u) (V.dbK u) (s ^ 2) * (2 * s) := by
    simpa only [Real.sq_sqrt p.akW, Real.sq_sqrt (p.akW.trans p.ad4.le),
      Function.comp_def, a5G] using hsub.symm
  exact afT.trans (intervalIntegral.integral_congr_Ioo_of_le hle
    (fun _ hs => (vCS V hs hu).symm))
theorem oZK (j5 : aaM.{u} n)
    (V : aoo G p R) {u : ℝ} (hu : u ∈ V.afZ) :
    Qr (a5G V)
      (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        M08.a2O (nU τ₁ τ₂) V.afZ
          (aME V) (s, u)) u := by
  have h := M08.dzE (Real.sqrt_lt_sqrt p.akW p.ad4)
    (dor V) (aME V)
    (b6e j5 V) hu
  apply h.congr_of_eventuallyEq
  filter_upwards [(dor V).mem_nhds hu] with v hv
  exact jE3 V hv
theorem vCT (j5 : aaM.{u} n)
    (V : aoo G p R) {u : ℝ} (hu : u ∈ V.afZ) :
    Qr (fun v => deriv (a5G V) v)
      (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        M08.a2O (nU τ₁ τ₂) V.afZ
          (M08.a2O (nU τ₁ τ₂) V.afZ
            (aME V)) (s, u)) u := by
  have h := M08.lvG (Real.sqrt_lt_sqrt p.akW p.ad4)
    (dor V) (aME V)
    (b6e j5 V) hu
  apply h.congr_of_eventuallyEq
  filter_upwards [(dor V).mem_nhds hu] with v hv
  exact (oZK j5 V hv).deriv.trans
    (M08.dzE (Real.sqrt_lt_sqrt p.akW p.ad4)
      (dor V) (aME V)
      (b6e j5 V) hv).deriv.symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
noncomputable def cA7 (V : aoo G p R) (s : ℝ) : ℝ :=
  G.e9.q8.inner (R.curve s)
    (R.zP s) (axO V s)
set_option backward.isDefEq.respectTransparency false in
theorem gzZ (V : aoo G p R) :
    Qm ℝ ∞ (cA7 V) (nU τ₁ τ₂) := by
  have d7 := G.e9.q8.contMDiff.comp_contMDiffOn
    (R.smooth.mono R.adn)
  have hpair := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial G.Point ℝ)
    (gzV R) (oYo V)
  have h : Qf (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun s => G.e9.q8.inner (R.curve s)
        (R.zP s) (axO V s))
      (nU τ₁ τ₂) := by
    intro s hs
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      using (Bundle.contMDiffWithinAt_totalSpace.mp (hpair s hs)).2
  exact h.contDiffOn
theorem vCR
    (V : aoo G p R) (D : a0L V)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    HasDerivWithinAt (cA7 V)
      (G.e9.q8.inner (R.curve s)
          (as7 G R.curve (nU τ₁ τ₂)
            R.zP D.bXf s) (axO V s) +
        G.e9.q8.inner (R.curve s) (R.zP s)
          (as7 G R.curve (nU τ₁ τ₂)
            (axO V) D.aD9 s) +
        4 * s * arB G.wC (R.curve s)
          (R.zP s) (axO V s))
      (nU τ₁ τ₂) s :=
  jFB R D.bXf D.aD9 hs
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
  {N : Set ℝ}
  {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b}
theorem lvt (hN : IsOpen N)
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β
      (nU τ₁ τ₂ ∩ N))
    (hrec : ∀ r ∈ nU τ₁ τ₂ ∩ N,
      (G.jN.cylinder b).tol9 (β r) = R.curve r)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂ ∩ N) :
    HEq (R.zP s)
      ((G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin (fun r => (β r).2.val) (nU τ₁ τ₂ ∩ N) s)) := by
  have hS := (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)).inter hN
  have hp := jFD b
    ((hβ s hs).mdifferentiableWithinAt (by simp)) (hS s hs)
  have hc := d9d (G := G)
    (fun r hr => (hrec r hr).symm) hs
  have hleft : bcs G R.curve
      (nU τ₁ τ₂ ∩ N) s = R.zP s := by
    unfold bcs
    rw [mfderivWithin_inter (hN.mem_nhds hs.2)]
    exact (d80 R hs.1).symm
  rw [hleft] at hc
  exact hc.trans (heq_of_eq hp)
theorem vB1
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (x₀ : G.jN.wA b) (hN : IsOpen N)
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β
      (nU τ₁ τ₂ ∩ N))
    (hrec : ∀ r ∈ nU τ₁ τ₂ ∩ N,
      (G.jN.cylinder b).tol9 (β r) = R.curve r)
    (lB : ∀ r ∈ nU τ₁ τ₂ ∩ N, (β r).1.val = T - r ^ 2)
    {Y : ∀ r, G.Horizontal (R.curve r)}
    (E : ahK G R.curve (nU τ₁ τ₂) Y)
    (f : ℝ → Qa ℝ (Fin n))
    (hY : ∀ r ∈ nU τ₁ τ₂ ∩ N,
      HEq (Y r) ((G.jN.metric b).abS (β r).1 (β r).2 (f r)))
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂ ∩ N) :
    HEq (as7 G R.curve (nU τ₁ τ₂) Y E s)
      ((G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin f (nU τ₁ τ₂ ∩ N) s +
          M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N)
            (s, (β s).2.val)
            (derivWithin (fun r => (β r).2.val) (nU τ₁ τ₂ ∩ N) s)
            (f s))) := by
  let S := nU τ₁ τ₂ ∩ N
  let γ := fun r => (G.jN.cylinder b).tol9 (β r)
  let Y' : ∀ r, G.Horizontal (γ r) := fun r =>
    (G.jN.metric b).abS (β r).1 (β r).2 (f r)
  let E₀ := bXg E (K := S) inter_subset_left
  have hγ : EqOn R.curve γ S := fun r hr => (hrec r hr).symm
  let E' := d89 E₀ hγ hY
  have hS := (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)).inter hN
  have hc := lvr b v8 W T x₀ lB E' hs
    (hS s hs) ((hβ s hs).mdifferentiableWithinAt (by simp))
  have zF : as7 G γ S Y' E' s =
      (G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin f S s + M08.aEa W.flow T x₀ S (s, (β s).2.val)
          (derivWithin (fun r => (β r).2.val) S s) (f s)) := by
    apply ((G.jN.metric b).abS (β s).1 (β s).2).symm.injective
    simpa only [Y', ContinuousLinearEquiv.symm_apply_apply] using hc
  exact (heq_of_eq (oZA E
    (hN.mem_nhds hs.2))).trans
      ((eQO E₀ hγ hY hs).trans (heq_of_eq zF))
theorem vB2
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (x₀ : G.jN.wA b) (hN : IsOpen N)
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β
      (nU τ₁ τ₂ ∩ N))
    (hrec : ∀ r ∈ nU τ₁ τ₂ ∩ N,
      (G.jN.cylinder b).tol9 (β r) = R.curve r)
    (lB : ∀ r ∈ nU τ₁ τ₂ ∩ N, (β r).1.val = T - r ^ 2)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂ ∩ N) :
    HEq (as7 G R.curve (nU τ₁ τ₂)
        R.zP E s)
      ((G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin (derivWithin (fun r => (β r).2.val)
            (nU τ₁ τ₂ ∩ N)) (nU τ₁ τ₂ ∩ N) s +
          M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N)
            (s, (β s).2.val)
            (derivWithin (fun r => (β r).2.val) (nU τ₁ τ₂ ∩ N) s)
            (derivWithin (fun r => (β r).2.val) (nU τ₁ τ₂ ∩ N) s))) :=
  vB1 R b v8 W x₀ hN hβ hrec lB E _
    (fun _ hr => lvt R b hN hβ hrec hr) hs
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  {E : Type*} [Qg E] [Qh ℝ E]
  {β : E → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b} {z : E}
theorem vCg
    (hβ : Qi (𝓘(ℝ, E)) (gI n) β z) (v : E) :
    G.e9.aou ((G.jN.cylinder b).tol9 (β z))
      (mfderiv (𝓘(ℝ, E)) (gI n)
        (fun y => (G.jN.cylinder b).tol9 (β y)) z v) =
      (G.jN.metric b).abS (β z).1 (β z).2
        (fderiv ℝ (fun y => (β y).2.val) z v) := by
  have hd := mfderiv_comp_apply z
    ((G.jN.cylinder b).smooth.mdifferentiableAt (by simp)) hβ v
  have hsp := congrArg (fun L => (L v).2) (mfderiv_prodMk hβ.fst hβ.snd)
  change (mfderiv (𝓘(ℝ, E)) (gI n) β z v).2 =
    mfderiv (𝓘(ℝ, E)) (𝓡 n) (fun y => (β y).2) z v at hsp
  have hi : Qi (𝓡 n) (𝓡 n)
      (Subtype.val : G.jN.wA b → Qa ℝ (Fin n)) (β z).2 :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hv := mfderiv_comp_apply z hi hβ.snd v
  rw [Proofs.M11.cIN, mfderiv_eq_fderiv] at hv
  change fderiv ℝ (fun y => (β y).2.val) z v =
    mfderiv (𝓘(ℝ, E)) (𝓡 n) (fun y => (β y).2) z v at hv
  dsimp only [Function.comp_def] at hd
  rw [hd, lvB b, hsp, ← hv]
private theorem lvC {q r : G.Point} (h : q = r)
    {v : Qd (gI n) q} {w : Qd (gI n) r}
    (hv : HEq v w) :
    HEq (G.e9.aou q v) (G.e9.aou r w) := by
  cases h
  cases hv
  rfl
theorem gz9 {γ : E → G.Point}
    (hβ : Qi (𝓘(ℝ, E)) (gI n) β z)
    (hrec : γ =ᶠ[𝓝 z] fun y => (G.jN.cylinder b).tol9 (β y)) (v : E) :
    HEq (G.e9.aou (γ z)
      (mfderiv (𝓘(ℝ, E)) (gI n) γ z v))
      ((G.jN.metric b).abS (β z).1 (β z).2
        (fderiv ℝ (fun y => (β y).2.val) z v)) := by
  have hd := congrArg (fun L : E →L[ℝ] ahC n => L v)
    (hrec.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := gI n))
  exact (lvC hrec.eq_of_nhds (heq_of_eq hd)).trans
    (heq_of_eq (vCg b hβ v))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {α : ℝ × ℝ → G.Point} {J P : Set ℝ} {T s v d : ℝ}
theorem vAL
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    (lB : ∀ z ∈ J ×ˢ P, G.e9.rW (α z) = T - z.1)
    (hs : s ∈ J) (hv : v ∈ P) (agR : 0 < s)
    (E : ahK G (fun r => α (r, v)) J (fun r => bfR α r v))
    (atM :
      G.e9.q8.inner (α (s, v))
          (as7 G (fun r => α (r, v)) J
            (fun r => bfR α r v) E s) (bq3 α s v) -
        (1 / 2 : ℝ) * aKR G (α (s, v))
          (bq3 α s v).val +
        (1 / (2 * s) : ℝ) * G.e9.q8.inner (α (s, v))
          (bfR α s v) (bq3 α s v) +
        2 * arB G.wC (α (s, v))
          (bfR α s v) (bq3 α s v) = 0)
    (hdensity : Qr
      (fun u => aD5 G (fun r => α (r, u)) (fun r => bfR α r u) s)
      d v) :
    Qr
      (fun r => 2 * Real.sqrt r * G.e9.q8.inner (α (r, v))
        (bfR α r v) (bq3 α r v)) d s := by
  obtain ⟨F⟩ := oYP hJ hP hα hv
  obtain ⟨EU⟩ := oYQ hJ hP hα hs
  have aRK := oYR j5 hJ hP hα lB hs hv EU
  have htorsion := lu2 v8
    (hJ.prod hP) hα ⟨hs, hv⟩ (hJ.mem_nhds hs) (hP.mem_nhds hv) F EU
  rw [← htorsion] at aRK
  have heq := hdensity.unique aRK
  have hpair := oYS hJ hP hα lB hs hv agR E F
  have yT : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr agR).ne'
  have aiL : (1 / Real.sqrt s : ℝ) = 2 * Real.sqrt s * (1 / (2 * s)) := by
    field_simp [yT, agR.ne']
    nlinarith [Real.sq_sqrt agR.le]
  convert hpair using 1
  rw [aiL]
  linear_combination heq - 2 * Real.sqrt s * atM
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
theorem jFs {z : ℝ × Qa ℝ (Fin n)}
    (hz : z.2 ∈ (extChartAt (𝓡 n) x).target)
    (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < M08.ac9 F T x z v v := by
  apply M08.eug _ _ v hv
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz
theorem vA7 {z : ℝ × Qa ℝ (Fin n)}
    (hz : z.2 ∈ (extChartAt (𝓡 n) x).target) (v w : Qa ℝ (Fin n)) :
    M08.ac9 F T x z v w = M08.ac9 F T x z w v := by
  apply M08.iiI _ _ v w
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz
theorem iiE {C : Set ℝ} {s : ℝ}
    (hC : C ∈ 𝓝 s) {q : Qa ℝ (Fin n)}
    (hq : q ∈ (extChartAt (𝓡 n) x).target) :
    M08.aEa F T x C (s, q) =
      Proofs.M09.a36 (M08.ac9 F T x) (s, q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have heq : M08.ac9 F T x (s, q)
      (M08.aEa F T x C (s, q) v w) =
      M08.ac9 F T x (s, q)
        (Proofs.M09.a36 (M08.ac9 F T x) (s, q) v w) := by
    ext u
    rw [M08.fQf, M08.jFt F T x C hq,
      M08.jFu,
      M08.c1s
        (isOpen_extChartAt_target (I := 𝓡 n) x) _ hC hq,
      Proofs.M09.eQP,
      Proofs.M09.fQg _ _ (jFs F T x hq)]
    simp only [M08.aAB, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
    ring
  calc
    _ = M08.dow F T x (s, q)
        (M08.ac9 F T x (s, q)
          (M08.aEa F T x C (s, q) v w)) :=
      (M08.fQh F T x hq _).symm
    _ = _ := by rw [heq, M08.fQh F T x hq]
theorem vA8 {C : Set ℝ} {s : ℝ}
    (hC : C ∈ 𝓝 s) {q : Qa ℝ (Fin n)}
    (hq : q ∈ (extChartAt (𝓡 n) x).target) :
    M08.aEa F T x C =ᶠ[𝓝 (s, q)]
      Proofs.M09.a36 (M08.ac9 F T x) := by
  have hs : s ∈ interior C := mem_interior_iff_mem_nhds.mpr hC
  filter_upwards [(isOpen_interior.prod (isOpen_extChartAt_target (I := 𝓡 n) x)).mem_nhds
    (show (s, q) ∈ interior C ×ˢ (extChartAt (𝓡 n) x).target from ⟨hs, hq⟩)] with z hz
  exact iiE F T x (mem_interior_iff_mem_nhds.mp hz.1) hz.2
theorem vAV {C : Set ℝ} {s : ℝ}
    (hC : C ∈ 𝓝 s) {q : Qa ℝ (Fin n)}
    (hq : q ∈ (extChartAt (𝓡 n) x).target) :
    fderivWithin ℝ (M08.aEa F T x C)
      (C ×ˢ (extChartAt (𝓡 n) x).target) (s, q) =
      fderiv ℝ (Proofs.M09.a36 (M08.ac9 F T x))
        (s, q) := by
  rw [fderivWithin_of_mem_nhds (prod_mem_nhds hC
    ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq))]
  exact (vA8 F T x hC hq).fderiv_eq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b} {J : Set ℝ}
theorem vDA
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β J)
    {f : ℝ → Qa ℝ (Fin n)} (hf : Qm ℝ ∞ f J) :
    Qf (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        ((G.jN.cylinder b).tol9 (β s))
        ((G.jN.metric b).abS (β s).1 (β s).2 (f s))) J := by
  let D := G.oZ.interval (G.jN.interval b)
  let U := G.jN.wA b
  have hzero : Qf (𝓘(ℝ, ℝ)) (𝓡∂ 1).tangent ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin 1))
        (E := (Qd (𝓡∂ 1) : D.Point → Type _))
        (β s).1 0) J :=
    (Bundle.contMDiff_zeroSection ℝ
      (Qd (𝓡∂ 1) : D.Point → Type _)).comp_contMDiffOn
        (fun s hs => (hβ s hs).fst)
  have hsp : Qf (𝓘(ℝ, ℝ)) (𝓡 n).tangent ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := (Qd (𝓡 n) : U → Type _)) (β s).2 (f s)) J :=
    fun s hs => U.vDB ((hβ s hs).snd)
      (hf s hs).contMDiffWithinAt
  have hv := (contMDiff_equivTangentBundleProd_symm
    (I := 𝓡∂ 1) (M := D.Point) (I' := 𝓡 n) (M' := U) (n := ∞)).comp_contMDiffOn
      (hzero.prodMk hsp)
  have he := ((G.jN.cylinder b).smooth.contMDiff_tangentMap (m := ∞)
    (by simp)).comp_contMDiffOn hv
  have hp : Qw (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qx (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  apply (hp.comp_contMDiffOn he).congr
  intro s hs
  change Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (E := G.Horizontal) _ _ =
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (E := G.Horizontal)
      ((G.jN.cylinder b).tol9 (β s))
      (G.e9.aou _
        (mfderiv (gI n) (gI n)
          (G.jN.cylinder b).tol9 (β s) (0, f s)))
  rw [lvB b]
noncomputable def eQL {γ : ℝ → G.Point}
    (hrec : ∀ s ∈ J, (G.jN.cylinder b).tol9 (β s) = γ s)
    (f : ℝ → Qa ℝ (Fin n)) (s : ℝ) : G.Horizontal (γ s) := by
  classical
  exact if hs : s ∈ J then
    hrec s hs ▸ ((G.jN.metric b).abS (β s).1 (β s).2 (f s))
  else 0
private theorem vDC {q r : G.Point} (h : q = r) (v : G.Horizontal q) :
    HEq (h ▸ v : G.Horizontal r) v := by
  cases h
  rfl
theorem fig {γ : ℝ → G.Point}
    (hrec : ∀ s ∈ J, (G.jN.cylinder b).tol9 (β s) = γ s)
    (f : ℝ → Qa ℝ (Fin n)) {s : ℝ} (hs : s ∈ J) :
    HEq (eQL b hrec f s)
      ((G.jN.metric b).abS (β s).1 (β s).2 (f s)) := by
  simp only [eQL, dif_pos hs]
  exact vDC (hrec s hs) _
theorem jFd {γ : ℝ → G.Point}
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β J)
    (hrec : ∀ s ∈ J, (G.jN.cylinder b).tol9 (β s) = γ s)
    {f : ℝ → Qa ℝ (Fin n)} (hf : Qm ℝ ∞ f J) :
    Qf (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (γ s) (eQL b hrec f s)) J := by
  apply (vDA b hβ hf).congr
  intro s hs
  exact Bundle.TotalSpace.ext (hrec s hs).symm (fig b hrec f hs)
theorem dR7
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (T : ℝ) (x₀ : G.jN.wA b) {γ : ℝ → G.Point}
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β J)
    (hrec : ∀ s ∈ J, (G.jN.cylinder b).tol9 (β s) = γ s)
    (lB : ∀ s ∈ J, (β s).1.val = T - s ^ 2)
    {Y : ∀ s, G.Horizontal (γ s)} (E : ahK G γ J Y)
    (f : ℝ → Qa ℝ (Fin n))
    (hY : ∀ s ∈ J,
      HEq (Y s) ((G.jN.metric b).abS (β s).1 (β s).2 (f s)))
    {s : ℝ} (hs : s ∈ J) (hJ : Ja ℝ J s) :
    HEq (as7 G γ J Y E s)
      ((G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin f J s + M08.aEa W.flow T x₀ J (s, (β s).2.val)
          (derivWithin (fun r => (β r).2.val) J s) (f s))) := by
  let γ' := fun r => (G.jN.cylinder b).tol9 (β r)
  let Y' : ∀ r, G.Horizontal (γ' r) := fun r =>
    (G.jN.metric b).abS (β r).1 (β r).2 (f r)
  have hγ : EqOn γ γ' J := fun r hr => (hrec r hr).symm
  let E' := d89 E hγ hY
  have hc := lvr b v8 W T x₀ lB E'
    hs hJ ((hβ s hs).mdifferentiableWithinAt (by simp))
  have zF : as7 G γ' J Y' E' s =
      (G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin f J s + M08.aEa W.flow T x₀ J (s, (β s).2.val)
          (derivWithin (fun r => (β r).2.val) J s) (f s)) := by
    apply ((G.jN.metric b).abS (β s).1 (β s).2).symm.injective
    simpa only [Y', ContinuousLinearEquiv.symm_apply_apply] using hc
  exact (eQO E hγ hY hs).trans (heq_of_eq zF)
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
theorem fii
    (hJC : J ⊆ nU τ₁ τ₂)
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β J)
    (hrec : ∀ s ∈ J, (G.jN.cylinder b).tol9 (β s) = R.curve s)
    {s : ℝ} (hs : s ∈ J) (hJ : Ja ℝ J s) :
    HEq (R.zP s)
      ((G.jN.metric b).abS (β s).1 (β s).2
        (derivWithin (fun r => (β r).2.val) J s)) := by
  have hR := R.smooth.mono R.adn
  have hp := jFD b
    ((hβ s hs).mdifferentiableWithinAt (by simp)) hJ
  have hc := d9d (G := G)
    (fun r hr => (hrec r hr).symm) hs
  have hleft : bcs G R.curve J s = R.zP s := by
    unfold bcs
    rw [mfderivWithin_subset hJC hJ.uniqueMDiffWithinAt
      ((hR s (hJC hs)).mdifferentiableWithinAt (by simp))]
    exact (d80 R (hJC hs)).symm
  rw [hleft] at hc
  exact hc.trans (heq_of_eq hp)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {α : ℝ × ℝ → G.Point} {J P : Set ℝ} {T s v d : ℝ}
theorem vC5 (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    (lB : ∀ z ∈ J ×ˢ P, G.e9.rW (α z) = T - z.1)
    (hs : s ∈ J) (hv : v ∈ P) (agR : 0 < s)
    (E : ahK G (fun r => α (r, v)) J (fun r => bfR α r v))
    (boN : Qr
      (fun r => 2 * Real.sqrt r * G.e9.q8.inner (α (r, v))
        (bfR α r v) (bq3 α r v)) d s)
    (hdensity : Qr
      (fun u => aD5 G (fun r => α (r, u)) (fun r => bfR α r u) s)
      d v) :
    G.e9.q8.inner (α (s, v))
        (as7 G (fun r => α (r, v)) J
          (fun r => bfR α r v) E s) (bq3 α s v) -
      (1 / 2 : ℝ) * aKR G (α (s, v)) (bq3 α s v).val +
      (1 / (2 * s) : ℝ) * G.e9.q8.inner (α (s, v))
        (bfR α s v) (bq3 α s v) +
      2 * arB G.wC (α (s, v))
        (bfR α s v) (bq3 α s v) = 0 := by
  obtain ⟨F⟩ := oYP hJ hP hα hv
  obtain ⟨EU⟩ := oYQ hJ hP hα hs
  have aRK := oYR j5 hJ hP hα lB hs hv EU
  have htorsion := lu2 v8
    (hJ.prod hP) hα ⟨hs, hv⟩ (hJ.mem_nhds hs) (hP.mem_nhds hv) F EU
  rw [← htorsion] at aRK
  have hpair := oYS hJ hP hα lB hs hv agR E F
  have heq := (hpair.unique boN).trans (hdensity.unique aRK)
  have yT : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr agR).ne'
  have aiL : (1 / Real.sqrt s : ℝ) = 2 * Real.sqrt s * (1 / (2 * s)) := by
    field_simp [yT, agR.ne']
    nlinarith [Real.sq_sqrt agR.le]
  rw [aiL] at heq
  have hz : 2 * Real.sqrt s *
      (G.e9.q8.inner (α (s, v))
          (as7 G (fun r => α (r, v)) J
            (fun r => bfR α r v) E s) (bq3 α s v) -
        (1 / 2 : ℝ) * aKR G (α (s, v))
          (bq3 α s v).val +
        (1 / (2 * s) : ℝ) * G.e9.q8.inner (α (s, v))
          (bfR α s v) (bq3 α s v) +
        2 * arB G.wC (α (s, v))
          (bfR α s v) (bq3 α s v)) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero yT)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
theorem vCD {U : Set G.Point}
    (hlift : Qf (gI n) (gI n) ∞ lift U)
    (hη : Qu ℝ ∞ η)
    (hsrc : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, R.curve s ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η,
      ∀ v ∈ Ioo (-r) r,
        (lift (R.curve s)).2.val + v • η s ∈ G.jN.wA b := by
  let K := nU τ₁ τ₂ ∩ tsupport η
  let F := fun z : ℝ × ℝ => (lift (R.curve z.1)).2.val + z.2 • η z.1
  have hK : Qk K := isCompact_Icc.inter_right (isClosed_tsupport η)
  have hR : Ql R.curve K :=
    R.smooth.continuousOn.mono (inter_subset_left.trans R.adn)
  have hL : Ql (fun s => lift (R.curve s)) K :=
    hlift.continuousOn.comp hR hsrc
  have hF : Ql F (K ×ˢ univ) :=
    ((continuous_subtype_val.comp_continuousOn hL.snd).comp continuousOn_fst
      (fun _ hz => hz.1)).add
        (continuousOn_snd.smul (hη.continuous.comp continuous_fst).continuousOn)
  obtain ⟨Ω, hΩ, heq⟩ := continuousOn_iff'.mp hF
    (G.jN.wA b) (G.jN.wA b).isOpen
  have hzero : K ×ˢ {(0 : ℝ)} ⊆ Ω := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    have hv0 : v = 0 := mem_singleton_iff.mp hv
    have hz : (s, v) ∈ F ⁻¹' (G.jN.wA b) ∩ (K ×ˢ univ) := by
      refine ⟨?_, hs, mem_univ v⟩
      change (lift (R.curve s)).2.val + v • η s ∈ G.jN.wA b
      simpa only [hv0, zero_smul, add_zero] using (lift (R.curve s)).2.property
    rw [heq] at hz
    exact hz.1
  obtain ⟨r, hr, _, hKr⟩ := M08.gzP hK hΩ hzero zero_lt_one
  refine ⟨r, hr, ?_⟩
  intro s hs v hv
  have hz : (s, v) ∈ Ω ∩ (K ×ˢ univ) := ⟨hKr ⟨hs, hv⟩, hs, mem_univ v⟩
  rw [← heq] at hz
  exact hz.1
theorem vCC (j5 : aaM.{u} n)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qf (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qu ℝ ∞ η)
    (hsrc : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, R.curve s ∈ U) :
    ∃ V : aoo G p R, ∀ s ∈ nU τ₁ τ₂,
      ∀ v, V.wJ s v = bI1 R b lift η (s, v) := by
  obtain ⟨r, hr, hshift⟩ := vCD R b lift η hlift hη hsrc
  have hH := vCE R b lift η hU hlift hright hη hsrc hshift
  have hzero (s : ℝ) (hs : s ∈ nU τ₁ τ₂) :
      bI1 R b lift η (s, 0) = R.curve s := by
    by_cases ht : s ∈ tsupport η
    · rw [eQI R b lift η (hright _ (hsrc s ⟨hs, ht⟩))]
      simp only [c1p, zero_smul, TopologicalSpace.Opens.cIL,
        Prod.mk.eta, hright _ (hsrc s ⟨hs, ht⟩)]
    · exact d83 R b lift η ht
  have lB (s : ℝ) (hs : s ∈ nU τ₁ τ₂) (v : ℝ)
      (_hv : v ∈ Ioo (-r) r) :
      G.e9.rW (bI1 R b lift η (s, v)) = T - s ^ 2 := by
    by_cases ht : s ∈ tsupport η
    · rw [eQI R b lift η (hright _ (hsrc s ⟨hs, ht⟩))]
      simp only [c1p, (G.jN.cylinder b).asE]
      exact ((G.jN.cylinder b).asE (lift (R.curve s))).symm.trans
        ((congrArg G.e9.rW (hright _ (hsrc s ⟨hs, ht⟩))).trans
          (R.ay6 s hs))
    · rw [d83 R b lift η ht, R.ay6 s hs]
  obtain ⟨V, _, hV⟩ := iix j5 R
    (bI1 R b lift η) hr hH lB hzero
  exact ⟨V, hV⟩
end PoincareMT.k6
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M]
theorem y89 {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) (p : M) (z : M × ℝ)
    (hz : z.2 ∈ Set.Ioo 0 iE) :
    ∃ (N : Set (M × ℝ)) (D : ℝ), IsOpen N ∧ z ∈ N ∧
      ∀ w ∈ N, ∀ P : adA F T 0 w.2,
        P.curve 0 = p → P.curve w.2 = w.1 →
        aEx F T 0 w.2 P → ag4 F T 0 w.2 P.curve ≤ D := by
  obtain ⟨U, hU, hzU, _, B, hB, _, arf⟩ :=
    qfk F jo T iE aaJ ko hL p z.1 z.2 hz.1 hz.2
  have hc : ContinuousAt B z := hB.continuousOn.continuousAt (hU.mem_nhds hzU)
  have iJ : {w | B w < B z + 1} ∈ 𝓝 z := hc.eventually_lt_const (lt_add_one _)
  obtain ⟨N, bqs, hN, hzN⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hzU) iJ)
  refine ⟨N, B z + 1, hN, hzN, ?_⟩
  intro w hw P hP0 hPw eOX
  obtain ⟨Q, hQ0, hQw, hQ⟩ := arf w (bqs hw).1
  have hle := eOX Q (hQ0.trans hP0.symm) (hQw.trans hPw.symm)
  rw [hQ] at hle
  exact hle.trans (bqs hw).2.le
theorem y6s {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) (p : M)
    (Q : Set (M × ℝ)) (hQ : Qk Q) (hQt : Q ⊆ Set.univ ×ˢ Set.Ioo 0 iE) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w ∈ Q, ∀ P : adA F T 0 w.2,
      P.curve 0 = p → P.curve w.2 = w.1 →
      aEx F T 0 w.2 P → ag4 F T 0 w.2 P.curve ≤ D := by
  classical
  have hloc (z : Q) := y89 F jo T iE aaJ ko
    hL p z.1 (hQt z.2).2
  choose N D hN hzN hbound using hloc
  obtain ⟨s, hs⟩ := hQ.elim_finite_subcover N hN (by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzN ⟨z, hz⟩⟩)
  refine ⟨∑ z ∈ s, |D z|, Finset.sum_nonneg (fun z _ ↦ abs_nonneg (D z)), ?_⟩
  intro w hw P hP0 hPw eOX
  obtain ⟨z, hzs, hz⟩ := Set.mem_iUnion₂.mp (hs hw)
  exact (hbound z w hz P hP0 hPw eOX).trans ((le_abs_self (D z)).trans
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (D i)) hzs))
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem lOn {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (P : adA F T 0 b) (hmin : aEx F T 0 b P)
    (α β : ℝ → M) (D : Set ℝ) (hD : IsOpen D) (hI : Set.Icc 0 (Real.sqrt b) ⊆ D)
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D)
    (hβ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β D)
    (c : ℝ) (hc : c ∈ Set.Ioo 0 (Real.sqrt b)) (heq : α c = β c)
    (hleft : α 0 = P.curve 0) (hright : β (Real.sqrt b) = P.curve b) :
    ag4 F T 0 b P.curve ≤
      (∫ s in 0..c, aM7 F T α s) +
        ∫ s in c..Real.sqrt b, aM7 F T β s := by
  by_contra h
  let B := (∫ s in 0..c, aM7 F T α s) +
    ∫ s in c..Real.sqrt b, aM7 F T β s
  have o8 : 0 < (ag4 F T 0 b P.curve - B) / 2 := by
    dsimp only [B]
    linarith
  obtain ⟨Q, hQ0, hQb, hQa⟩ := lkU F jo T iE
    aaJ ko b hb hmax α β D hD hI hα hβ c hc heq _ o8
  have hPQ := hmin Q (hQ0.trans hleft) (hQb.trans hright)
  change ag4 F T 0 b Q.curve ≤ B +
    (ag4 F T 0 b P.curve - B) / 2 at hQa
  change ¬ ag4 F T 0 b P.curve ≤ B at h
  linarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
  {E : Type} [Qg E] [Qh ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem y8m
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (f : E × ℝ → M) (Ω : Set (E × ℝ)) (hΩ : IsOpen Ω)
    (hf : Qf (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f Ω)
    (ahG : ∀ s ∈ Set.Icc 0 (Real.sqrt b), ((0 : E), s) ∈ Ω)
    (hbase : ∀ s, f (0, s) = A.wJ Z s)
    (nT : ∀ x, f (x, 0) = p)
    (B : M × ℝ → ℝ)
    (hB : Qn ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞ B (A.gamma Z b, b))
    (hpull : (fun z : E × ℝ ↦ B (f (z.1, Real.sqrt z.2), z.2)) =ᶠ[𝓝 (0, b)]
      (fun z ↦ ag4 F T 0 z.2 (fun t ↦ f (z.1, Real.sqrt t)) /
        (2 * Real.sqrt z.2)))
    (hsurj : Function.Surjective (mfderiv (𝓘(ℝ, E)) (𝓡 n)
      (fun x ↦ f (x, Real.sqrt b)) 0)) :
    (∀ v : Qd (𝓡 n) (A.gamma Z b),
      mvfderiv (𝓡 n) (fun q ↦ B (q, b)) (A.gamma Z b) v =
        (F.metric (T - b)).inner (A.gamma Z b) (jV (A.gamma Z) b) v) ∧
    aTL F T B b (A.gamma Z b) =
      (F.metric (T - b)).inner (A.gamma Z b)
        (jV (A.gamma Z) b) (jV (A.gamma Z) b) ∧
    deriv (fun t ↦ B (A.gamma Z b, t)) b =
      ((F.connection (T - b)).aF (A.gamma Z b) -
        (F.metric (T - b)).inner (A.gamma Z b)
          (jV (A.gamma Z) b) (jV (A.gamma Z) b)) / 2 -
        B (A.gamma Z b, b) / (2 * b) := by
  let c := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have aNQ : c < Real.sqrt iE := Real.sqrt_lt_sqrt hb.le hmax
  have hden : 2 * c ≠ 0 := (mul_pos zero_lt_two hc).ne'
  have hsq : A.wJ Z c = A.gamma Z b := by
    rw [A.azL Z c ⟨hc.le, aNQ⟩, hc2]
  have hfc : f (0, c) = A.gamma Z b := (hbase c).trans hsq
  let k : E → M := fun x ↦ f (x, c)
  let S : E → ℝ := fun x ↦ ag4 F T 0 b (fun t ↦ f (x, Real.sqrt t))
  have hk : Qi (𝓘(ℝ, E)) (𝓡 n) k 0 :=
    ((hf.contMDiffAt (hΩ.mem_nhds (ahG c ⟨hc.le, le_rfl⟩))).comp 0
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).mdifferentiableAt (by simp)
  have hBs : Qi (𝓡 n) (𝓘(ℝ, ℝ)) (fun q ↦ B (q, b)) (k 0) := by
    rw [show k 0 = A.gamma Z b from hfc]
    exact (hB.comp (A.gamma Z b) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
      (by simp)
  have hS : ContDiffAt ℝ ∞ S 0 := by
    have h := f1Y F jo T iE aaJ ko
      f Ω hΩ hf ((0 : E), b) ⟨hb, hmax⟩ (fun r hr ↦ ahG _
        ⟨mul_nonneg hc.le hr.1, mul_le_of_le_one_right hc.le hr.2⟩)
    exact h.comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hN : HasFDerivAt (fun x : E ↦ S x / (2 * c))
      ((2 * c)⁻¹ • fderiv ℝ S 0) 0 := by
    convert! ((hS.differentiableAt (by simp)).hasFDerivAt.const_mul (2 * c)⁻¹) using 1 <;>
      simp only [Function.comp_def, id_eq, div_eq_mul_inv, mul_comm] <;> rfl
  have y8v : (fun x : E ↦ B (k x, b)) =ᶠ[𝓝 0] (fun x ↦ S x / (2 * c)) :=
    hpull.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hcomp := (hBs.hasMFDerivAt.comp 0 hk.hasMFDerivAt).hasFDerivAt
  have hmaps := (hcomp.congr_of_eventuallyEq y8v.symm).unique hN
  have fO (v : E) : fderiv ℝ S 0 v =
      (2 * c) * (F.metric (T - b)).inner (A.gamma Z b)
        (jV (A.gamma Z) b) (mfderiv (𝓘(ℝ, E)) (𝓡 n) k 0 v) := by
    have h := mlG jo hL aaJ ko A Z b hb hmax
      f Ω hΩ hf 0 v ahG (fun s _ ↦ hbase s)
    have hv : (jV (n := n) (fun r : ℝ ↦ f (0 + r • v, c)) 0 :
        Qa ℝ (Fin n)) = mfderiv (𝓘(ℝ, E)) (𝓡 n) k 0 v :=
      d6j k 0 v hk
    have hzero : (jV (n := n) (fun r : ℝ ↦ f (0 + r • v, 0)) 0 :
        Qa ℝ (Fin n)) = 0 := by
      have heq : (fun r : ℝ ↦ f (0 + r • v, 0)) = (fun _ ↦ p) :=
        funext (fun _ ↦ nT _)
      rw [heq]
      simp only [jV, mfderiv_const, zero_apply]
    have ii1 := gMH A Z c ⟨hc, aNQ⟩
    rw [hc2] at ii1
    rw [hv, hzero, map_zero, sub_zero, hsq, ii1, map_smul, smul_apply, smul_eq_mul] at h
    exact h
  have oD (v : Qd (𝓡 n) (A.gamma Z b)) :
      mvfderiv (𝓡 n) (fun q ↦ B (q, b)) (A.gamma Z b) v =
        (F.metric (T - b)).inner (A.gamma Z b) (jV (A.gamma Z) b) v := by
    obtain ⟨x, hx⟩ := hsurj v
    have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L x) hmaps
    change mvfderiv (𝓡 n) (fun q ↦ B (q, b)) (k 0)
      (mfderiv (𝓘(ℝ, E)) (𝓡 n) k 0 x) = (2 * c)⁻¹ * fderiv ℝ S 0 x at heval
    have hx' : (mfderiv (𝓘(ℝ, E)) (𝓡 n) k 0 x : Qa ℝ (Fin n)) = v := hx
    rw [fO x, hx'] at heval
    rw [show k 0 = A.gamma Z b from hfc] at heval
    simpa only [← mul_assoc, inv_mul_cancel₀ hden, one_mul] using heval
  refine ⟨oD, iig F T b B _ _ oD, ?_⟩
  have y8w : (fun t ↦ B (f (0, Real.sqrt t), t)) =ᶠ[𝓝 b]
      (fun t ↦ ag4 F T 0 t (fun r ↦ f (0, Real.sqrt r)) /
        (2 * Real.sqrt t)) :=
    hpull.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have qgb : (fun t ↦ B (A.gamma Z t, t)) =ᶠ[𝓝 b]
      (fun t ↦ A.action Z t / (2 * Real.sqrt t)) := by
    filter_upwards [y8w, isOpen_Ioo.mem_nhds
      (show b ∈ Set.Ioo 0 iE from ⟨hb, hmax⟩)] with t ht htime
    have hft : f (0, Real.sqrt t) = A.gamma Z t := by
      rw [hbase, A.azL Z (Real.sqrt t)
        ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt htime.1.le htime.2⟩,
        Real.sq_sqrt htime.1.le]
    have hact : ag4 F T 0 t (fun r ↦ f (0, Real.sqrt r)) = A.action Z t := by
      apply dEu F T 0 t htime.1.le
      intro r hr
      change f (0, Real.sqrt r) = A.gamma Z r
      rw [hbase, A.azL Z (Real.sqrt r)
        ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt hr.1.le (hr.2.trans htime.2)⟩,
        Real.sq_sqrt hr.1.le]
    simpa only [hft, hact] using ht
  have hswap := (hB.comp (b, A.gamma Z b)
    (contMDiffAt_snd.prodMk contMDiffAt_fst)).mdifferentiableAt (by simp)
  have aak := (mlF A Z b hb hmax).mdifferentiableAt
    (by simp)
  have hchain := gLY (fun z : ℝ × M ↦ B (z.2, z.1))
    (A.gamma Z) b hswap aak
  have adD := (qga jo ko A Z b hb hmax).congr_of_eventuallyEq qgb
  have hd := hchain.unique adD
  have hcenter := qgb.self_of_nhds
  dsimp only at hd hcenter
  rw [oD, ← hcenter] at hd
  linarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => TangentSpace (𝓡 n) p × ℝ
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem y7T
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z0 : Qd (𝓡 n) p)
    (b0 : ℝ) (hb0 : 0 < b0) (cbd : b0 < iE) :
    ∃ N : Set P, IsOpen N ∧ (Z0, b0) ∈ N ∧ N ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ a ∈ N, ∀ (ha : 0 < a.2) (hm : a.2 < iE),
        aEx F T 0 a.2 (A.path a.1 a.2 ha hm) →
        ∃ B : cKD F T p (A.gamma a.1 a.2) a.2,
          |deriv (fun s ↦ B.representative (A.gamma a.1 a.2, s)) a.2| ≤ D ∧
          aTL F T B.representative a.2 (A.gamma a.1 a.2) ≤ D ∧
          ∀ v : Qd (𝓡 n) (A.gamma a.1 a.2),
            (F.connection (T - a.2)).k8 (fun q ↦ B.representative (q, a.2))
              (A.gamma a.1 a.2) v v ≤ D * (F.metric (T - a.2)).inner (A.gamma a.1 a.2) v v := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let e := chartAt E (A.gamma Z0 b0)
  obtain ⟨W, V, C, hW, haW, hWt, hV, hVe, hC, akf⟩ :=
    y7Y jo hL aaJ ko A Z0 b0 hb0 cbd
  let Ψ : P → (P × E) × ℝ := fun a ↦ ((a, e (A.gamma a.1 a.2)), a.2)
  have hcenter := akf (Z0, b0) haW
  obtain ⟨U, hU, hzU, hUsub, D, hD, hbound⟩ := y8c
    F T iE aaJ ko (A.gamma Z0 b0) C (V ×ˢ Set.Ioo 0 iE)
      (hV.prod isOpen_Ioo) hC (Ψ (Z0, b0)) ⟨hcenter.2.1, hb0, cbd⟩
        (e.map_source hcenter.1) hb0 cbd
  have hγ : Qf (𝓘(ℝ, P)) (𝓡 n) ∞ (fun a : P ↦ A.gamma a.1 a.2) W := by
    convert! A.bwt.mono hWt using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have heγ : Qm ℝ ∞ (fun a : P ↦ e (A.gamma a.1 a.2)) W :=
    (contMDiffOn_chart.comp hγ (fun a ha ↦ (akf a ha).1)).contDiffOn
  have hΨ : Ql Ψ W :=
    ((contDiffOn_id.prodMk heγ).prodMk contDiff_snd.contDiffOn).continuousOn
  let N := W ∩ Ψ ⁻¹' U
  have hN : IsOpen N := hΨ.isOpen_inter_preimage hW hU
  refine ⟨N, hN, ⟨haW, hzU⟩, fun a ha ↦ hWt ha.1, D, hD, ?_⟩
  intro a ha hat hmax hmin
  obtain ⟨B, hB⟩ := (akf a ha.1).2.2 hat hmax hmin
  have h := hbound (Ψ a) ha.2
  have hsource := (akf a ha.1).1
  dsimp only [Ψ, e] at h
  change _ ∧ _ ∧ ∀ v : E, _ at h
  rw [(chartAt E (A.gamma Z0 b0)).left_inv hsource] at h
  refine ⟨B, ?_⟩
  rw [hB]
  exact h
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem qf8
    {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) {p : M}
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) (f : M → ℝ)
    (hf : Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (A.gamma Z b))
    (hvalue : f (A.gamma Z b) = A.action Z b / (2 * Real.sqrt b))
    (jG : ∀ᶠ x in 𝓝 (A.gamma Z b), f x ≤ aat F T p x b)
    (v : Qd (𝓡 n) (A.gamma Z b)) :
    mvfderiv (𝓡 n) f (A.gamma Z b) v =
      (F.metric (T - b)).inner (A.gamma Z b) (jV (A.gamma Z) b) v := by
  let q := A.gamma Z b
  let H := Real.sqrt b
  let e := chartAt E q
  let y0 := e q
  let v' : E := v
  have hH : 0 < H := Real.sqrt_pos.mpr hb
  have hden : 2 * H ≠ 0 := (mul_pos zero_lt_two hH).ne'
  have jmI : q ∈ e.source := mem_chart_source E q
  have fnV : y0 ∈ e.target := e.map_source jmI
  have heq : e.symm y0 = q := e.left_inv jmI
  obtain ⟨Φ, U, V, hU, hV, hyV, hVe, hVU, hΦ, hstart, j6, hcenter⟩ :=
    y8A A Z b hb hmax
  let B : E → ℝ := fun y ↦ ag4 F T 0 b (fun t ↦ Φ (y, Real.sqrt t))
  have hB : ContDiffAt ℝ ∞ B y0 := by
    have h := f1Y F jo T iE aaJ ko
      Φ U hU hΦ (y0, b) ⟨hb, hmax⟩ (fun r hr ↦ hVU
        ⟨hyV, mul_nonneg hH.le hr.1, mul_le_of_le_one_right hH.le hr.2⟩)
    exact h.comp y0 (contDiffAt_id.prodMk contDiffAt_const)
  have hB0 : B y0 = A.action Z b := by
    apply dEu F T 0 b hb.le
    intro t ht
    change Φ ((chartAt E (A.gamma Z b)) (A.gamma Z b), Real.sqrt t) = A.gamma Z t
    rw [hcenter (Real.sqrt t) ⟨Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2.le⟩,
      A.azL Z (Real.sqrt t) ⟨Real.sqrt_nonneg t,
        Real.sqrt_lt_sqrt ht.1.le (ht.2.trans hmax)⟩, Real.sq_sqrt ht.1.le]
  have acM (y : E) (hy : y ∈ V) :
      aat F T p (e.symm y) b ≤ B y / (2 * H) := by
    let D := (fun s : ℝ ↦ (y, s)) ⁻¹' U
    have hD : IsOpen D := hU.preimage (continuous_const.prodMk continuous_id)
    have hφ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun s ↦ Φ (y, s)) D :=
      hΦ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fun s hs ↦ hs)
    obtain ⟨P, hP, _⟩ := fND F jo T iE aaJ
      ko b hb hmax (fun s ↦ Φ (y, s)) D hD (fun s hs ↦ hVU ⟨hy, hs⟩) hφ
    have hP0 : P.curve 0 = p := by simpa only [hP, Real.sqrt_zero] using hstart y
    have hPb : P.curve b = e.symm y := by simpa only [hP] using j6 y
    simpa only [hP] using cve hL hb hmax.le P hP0 hPb
  have hinv := (mdifferentiable_chart (I := 𝓡 n) q).mdifferentiableAt_symm fnV
  have hf' : Qi (𝓡 n) (𝓘(ℝ, ℝ)) f (e.symm y0) := by
    rw [heq]
    exact hf.mdifferentiableAt (by simp)
  have hfc : DifferentiableAt ℝ (fun y ↦ f (e.symm y)) y0 :=
    (hf'.comp y0 hinv).differentiableAt
  have iJ : ∀ᶠ y in 𝓝 y0, f (e.symm y) ≤ aat F T p (e.symm y) b := by
    exact hinv.continuousAt.tendsto.eventually
      (p := fun x : M ↦ f x ≤ aat F T p x b) (by
        change ∀ᶠ x in 𝓝 (e.symm y0), f x ≤ aat F T p x b
        rw [heq]
        exact jG)
  have hmin : IsLocalMin (fun y ↦ B y - 2 * H * f (e.symm y)) y0 := by
    have hzero : B y0 - 2 * H * f (e.symm y0) = 0 := by
      rw [heq, hvalue, hB0, mul_div_cancel₀ _ hden, sub_self]
    filter_upwards [hV.mem_nhds hyV, iJ] with y hy hl
    rw [hzero]
    exact sub_nonneg.mpr (by
      simpa only [mul_comm] using
        (le_div_iff₀ (mul_pos zero_lt_two hH)).mp (hl.trans (acM y hy)))
  have hd := hmin.hasFDerivAt_eq_zero
    ((hB.differentiableAt (by simp)).hasFDerivAt.sub (hfc.hasFDerivAt.const_mul (2 * H)))
  have a8G := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd
  change fderiv ℝ B y0 v - (2 * H) * fderiv ℝ (fun y ↦ f (e.symm y)) y0 v = 0 at a8G
  have jU := fcA q f y0 v fnV hf'
  rw [heq, ccs] at jU
  have yP : (jV (n := n) (fun r : ℝ ↦ Φ (y0 + r • v', H)) 0 : E) = v' := by
    have hext : (fun r : ℝ ↦ Φ (y0 + r • v', H)) = fun r ↦ e.symm (y0 + r • v') :=
      funext (fun r ↦ j6 (y0 + r • v'))
    rw [hext, d6j e.symm y0 v' hinv,
      ← aUn q v' y0 fnV, heq, ccs]
  have z5 : (jV (n := n) (fun r : ℝ ↦ Φ (y0 + r • v', 0)) 0 : E) = 0 := by
    have hext : (fun r : ℝ ↦ Φ (y0 + r • v', 0)) = fun _ ↦ p := funext (fun r ↦ hstart _)
    rw [hext]
    simp only [jV, mfderiv_const, zero_apply]
  have fO := mlG jo hL aaJ ko A Z b hb hmax
    Φ U hU hΦ y0 v' (fun s hs ↦ hVU ⟨hyV, hs⟩) hcenter
  have aJh : H ∈ Set.Ioo 0 (Real.sqrt iE) := ⟨hH, Real.sqrt_lt_sqrt hb.le hmax⟩
  have hbase : A.wJ Z H = q := by
    rw [A.azL Z H ⟨hH.le, aJh.2⟩, Real.sq_sqrt hb.le]
  have abx := gMH A Z H aJh
  rw [Real.sq_sqrt hb.le] at abx
  rw [yP, z5, map_zero, sub_zero, hbase, abx, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul] at fO
  rw [← jU, fO] at a8G
  exact (mul_left_cancel₀ hden (sub_eq_zero.mp a8G)).symm
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y6c {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p q : M} (A : apa F T iE p) (B : apa F T iE q)
    (Z : Qd (𝓡 n) p) (W : Qd (𝓡 n) q)
    (c b : ℝ) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (hjoin : A.gamma Z c = B.gamma W c) (η : ℝ) (hη : 0 < η) :
    ∃ P : adA F T 0 b, P.curve 0 = p ∧ P.curve b = B.gamma W b ∧
      ag4 F T 0 b P.curve ≤ A.action Z c + B.action W b - B.action W c + η := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hb : 0 < b := hc.trans hcb
  have aNQ := hcb.trans hmax
  let D := ((fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH) ∩
    ((fun s : ℝ ↦ (W, s)) ⁻¹' B.awH)
  have hD : IsOpen D := (A.aKW.preimage (continuous_const.prodMk continuous_id)).inter
    (B.aKW.preimage (continuous_const.prodMk continuous_id))
  have hI : Set.Icc 0 (Real.sqrt b) ⊆ D := by
    intro s hs
    have aJh := hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact ⟨A.aA2 ⟨Set.mem_univ _, hs.1, aJh⟩,
      B.aA2 ⟨Set.mem_univ _, hs.1, aJh⟩⟩
  have hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) D :=
    A.azM.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hs ↦ hs.1)
  have hβ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (B.wJ W) D :=
    B.azM.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hs ↦ hs.2)
  have hcS : Real.sqrt c ∈ Set.Ioo 0 (Real.sqrt b) :=
    ⟨Real.sqrt_pos.mpr hc, Real.sqrt_lt_sqrt hc.le hcb⟩
  have y9K : A.wJ Z (Real.sqrt c) = B.wJ W (Real.sqrt c) := by
    have hca := A.azL Z (Real.sqrt c)
      ⟨hcS.1.le, Real.sqrt_lt_sqrt hc.le aNQ⟩
    have j3r := B.azL W (Real.sqrt c)
      ⟨hcS.1.le, Real.sqrt_lt_sqrt hc.le aNQ⟩
    simp only [Real.sq_sqrt hc.le] at hca j3r
    exact hca.trans (hjoin.trans j3r.symm)
  obtain ⟨P, hP0, hPb, fNI⟩ := lkU F jo T iE
    aaJ ko b hb hmax (A.wJ Z) (B.wJ W) D hD hI hα hβ
      (Real.sqrt c) hcS y9K η hη
  have y9L : (∫ s in 0..Real.sqrt c, aM7 F T (A.wJ Z) s) =
      A.action Z c := (fp4 A Z c hc aNQ).symm
  have y9M : (∫ s in 0..Real.sqrt b, aM7 F T (B.wJ W) s) =
      B.action W b := (fp4 B W b hb hmax).symm
  have y9N : (∫ s in 0..Real.sqrt c, aM7 F T (B.wJ W) s) =
      B.action W c := (fp4 B W c hc aNQ).symm
  have hi := fVB F jo T iE aaJ ko
    b hb hmax (B.wJ W) D hD hI hβ
  have mlC : Qs (aM7 F T (B.wJ W))
      MeasureTheory.volume 0 (Real.sqrt c) := hi.mono_set (by
    rw [Set.uIcc_of_le (Real.sqrt_nonneg c), Set.uIcc_of_le (Real.sqrt_nonneg b)]
    exact Set.Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hcb.le))
  have mlD : Qs (aM7 F T (B.wJ W))
      MeasureTheory.volume (Real.sqrt c) (Real.sqrt b) := hi.mono_set (by
    rw [Set.uIcc_of_le (Real.sqrt_le_sqrt hcb.le), Set.uIcc_of_le (Real.sqrt_nonneg b)]
    exact Set.Icc_subset_Icc (Real.sqrt_nonneg c) le_rfl)
  have htail : (∫ s in Real.sqrt c..Real.sqrt b, aM7 F T (B.wJ W) s) =
      B.action W b - B.action W c := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals mlC mlD
    rw [y9M, y9N] at hadd
    linarith
  refine ⟨P, hP0.trans (A.bFX Z), ?_, ?_⟩
  · have he := B.azL W (Real.sqrt b)
      ⟨Real.sqrt_nonneg b, Real.sqrt_lt_sqrt hb.le hmax⟩
    exact hPb.trans (by simpa only [Real.sq_sqrt hb.le] using he)
  · rw [y9L, htail] at fNI
    linarith
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {E : Type v} [Qg E] [Qh ℝ E]
def eza (f : E × ℝ → M) : Set (E × ℝ) :=
  {z | ∃ U : Set (E × ℝ), IsOpen U ∧ z ∈ U ∧
    Qf (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U}
theorem y9C (f : E × ℝ → M) {U : Set (E × ℝ)}
    (hU : IsOpen U) (hf : Qf (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U) :
    U ⊆ eza (n := n) f := fun _ hz ↦ ⟨U, hU, hz, hf⟩
theorem qgr (f : E × ℝ → M) :
    IsOpen (eza (n := n) f) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨U, hU, hzU, hf⟩ := hz
  exact Filter.mem_of_superset (hU.mem_nhds hzU) (y9C f hU hf)
theorem qgs (f : E × ℝ → M) :
    Qf (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f (eza (n := n) f) := by
  intro z hz
  obtain ⟨U, hU, hzU, hf⟩ := hz
  exact (hf.contMDiffAt (hU.mem_nhds hzU)).contMDiffWithinAt
theorem y9A {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (Z0 : TangentSpace (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    (Z0, 0) ∈ eza (n := n)
      (fun z ↦ cUc F T b p z.1 z.2) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  obtain ⟨W, d, hW, hZ, hd, _, hf⟩ :=
    y9D F jo T b hb ko p Z0
  exact ⟨W ×ˢ Set.Ioo (-d) d, hW.prod isOpen_Ioo,
    ⟨hZ, neg_lt_zero.mpr hd, hd⟩, hf⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M] [T3Space M] [SecondCountableTopology M]
theorem y6k {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p)
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ δ : ℝ, 0 < δ ∧ δ < iE ∧ ∀ Z : Qd (𝓡 n) p,
      (F.metric T).cV p Z ≤ a → ∀ τ, 0 < τ → τ < δ →
        (Z, τ) ∈ A.ahS := by
  let b := iE / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hbmax : b < iE := by dsimp [b]; linarith
  obtain ⟨R, hR, haR, dcA⟩ := y6l
    F jo T iE aaJ ko acn p A b hb hbmax a ha
  obtain ⟨d, hd, _, cQ⟩ := y6m aaJ A R hR
  refine ⟨min b d, lt_min hb hd, (min_le_left _ _).trans_lt hbmax, ?_⟩
  intro Z hZ τ hτ hτδ
  have hτb : τ ≤ b := (hτδ.trans_le (min_le_left _ _)).le
  have f10 := hτb.trans_lt hbmax
  obtain ⟨hinj, hbij⟩ := cQ τ hτ (hτδ.trans_le (min_le_right _ _))
  have hZR : (F.metric T).cV p Z ≤ R := hZ.trans haR
  have huniq (W : Qd (𝓡 n) p) (j6 : A.gamma W τ = A.gamma Z τ)
      (hmin : aEx F T 0 τ (A.path W τ hτ f10)) : W = Z :=
    hinj (dcA Z hZ τ hτ hτb W j6 hmin) hZR j6
  obtain ⟨W, j6, hmin⟩ := gMI
    jo hL aaJ ko A τ hτ f10 (A.gamma Z τ)
  have hWZ := huniq W j6 hmin
  have iBd : aEx F T 0 τ (A.path Z τ hτ f10) := by
    simpa only [hWZ] using hmin
  exact ⟨(mkU jo hL aaJ ko A Z τ hτ f10).mpr
    ⟨iBd, huniq⟩, hbij Z hZR⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M]
theorem mjG {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) (p : M) (z : M × ℝ)
    (hz : z.2 ∈ Set.Ioo 0 iE) :
    UpperSemicontinuousAt (fun w : M × ℝ ↦ aat F T p w.1 w.2) z := by
  obtain ⟨N, hN, hzN, hNt, B, hB, hBz, arf⟩ :=
    qfk F jo T iE aaJ ko hL p z.1 z.2 hz.1 hz.2
  let C : M × ℝ → ℝ := fun w ↦ B w / (2 * Real.sqrt w.2)
  have hden : 2 * Real.sqrt z.2 ≠ 0 := (mul_pos zero_lt_two (Real.sqrt_pos.mpr hz.1)).ne'
  have hC : ContinuousAt C z :=
    (hB.continuousOn.continuousAt (hN.mem_nhds hzN)).div
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp continuousAt_snd)) hden
  have hCz : C z = aat F T p z.1 z.2 := by
    dsimp only [C]
    rw [hBz, mul_div_cancel_left₀ _ hden]
  intro a ha
  have hCa : C z < a := hCz ▸ ha
  filter_upwards [hN.mem_nhds hzN, hC.eventually_lt_const hCa] with w hw hwa
  obtain ⟨P, hP0, hPw, fNI⟩ := arf w hw
  have hle := cve hL (hNt hw).2.1 (hNt hw).2.2.le P hP0 hPw
  rw [fNI] at hle
  exact hle.trans_lt hwa
theorem y6w {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) (p : M) :
    UpperSemicontinuousOn (fun w : M × ℝ ↦ aat F T p w.1 w.2)
      (Set.univ ×ˢ Set.Ioo 0 iE) := by
  intro z hz
  exact (mjG F jo T iE aaJ ko hL p z hz.2).upperSemicontinuousWithinAt _
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem zaq {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (V : aqx F T a b p) (S : a1F p) :
    EqOn V.ac1 S.curve (abF a b) := by
  have hzero : (0 : ℝ) ∈ V.afZ :=
    ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  intro s hs
  exact (V.azL s hs 0 hzero).trans ((V.at_zero (s ^ 2)).trans (S.agrees s hs).symm)
end PoincareMT.aaE.Variation.Geometry
namespace PoincareMT.oz
open aaE.Variation aaE.Variation.Geometry
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qo M] [Qv M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
theorem zar (K : oz 2 M)
    {τ : ℝ} {p : adA K.flow 0 0 τ} (S : a1F p)
    (E : agB (Icc 0 (Real.sqrt τ)) S.curve
      (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ))))
    (hmin : ∀ q : adA K.flow 0 0 τ, q.curve 0 = p.curve 0 →
      ag4 K.flow 0 0 τ p.curve ≤ ag4 K.flow 0 0 τ q.curve)
    (atM : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      aTN K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) E s)
    (yP : acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) = 0)
    (V : b2D K.flow 0 0 τ p) (D : aHY V.toaqx) :
    0 ≤ by1 V.toaqx D ∧
      Qs (bDB V.toaqx D) volume 0 (Real.sqrt τ) := by
  let C := abF 0 τ
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  let EC : agB C S.curve
      (acy (n := 2) S.curve C) := {
    extension := E.extension
    domain := E.domain
    acq := E.acq
    arY := fun s hs ↦ E.arY s (by
      simpa only [C, abF, Real.sqrt_zero] using hs)
    smooth := E.smooth
    agrees := fun s hs ↦ by
      have h := E.agrees s (by simpa only [C, abF, Real.sqrt_zero] using hs)
      simpa only [C, abF, Real.sqrt_zero] using h }
  have hbase := zaq V.toaqx S
  have qgM (s : ℝ) (hs : s ∈ Ioo (Real.sqrt 0) (Real.sqrt τ))
      (W : Qd (𝓡 2) (V.toaqx.ac1 s)) :
      aUN K.flow 0 V.toaqx.ac1 C
        D.aNZ s W = 0 := by
    have hsC : s ∈ C := Ioo_subset_Icc_self hs
    have hSs := ((S.smooth s (S.adn hsC)).contMDiffAt
      (S.acq.mem_nhds (S.adn hsC))).mdifferentiableAt (by simp)
    have hcongr := iEq K.flow 0 hbase D.aNZ EC hsC
      (hC s hsC) hSs W
    rw [hcongr]
    have h := atM s (by simpa only [Real.sqrt_zero] using hs) W
    simpa only [aUN, ajM, EC, C,
      abF, Real.sqrt_zero] using h
  have zas : acy (n := 2) V.toaqx.ac1 C
      (Real.sqrt τ) = 0 := by
    rw [drx hbase
      (show Real.sqrt τ ∈ C from ⟨Real.sqrt_le_sqrt p.ordered.le, le_rfl⟩)]
    simpa only [C, abF, Real.sqrt_zero] using yP
  have lB (s : ℝ) (_hs : s ∈ C) :
      s ∈ interior ((fun r : ℝ => 0 - r ^ 2) ⁻¹' Iic (0 : ℝ)) := by
    have hpre : ((fun r : ℝ => 0 - r ^ 2) ⁻¹' Iic (0 : ℝ)) = univ := by
      ext r
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      nlinarith [sq_nonneg r]
    rw [hpre, interior_univ]
    exact mem_univ s
  have htime (s : ℝ) (hs : s ∈ Ioo (Real.sqrt 0) (Real.sqrt τ)) :
      0 - s ^ 2 ∈ interior (Iic (0 : ℝ)) := by
    rw [Real.sqrt_zero] at hs
    rw [interior_Iic]
    exact sub_neg.mpr (sq_pos_of_pos hs.1)
  have hdd := iEl K.fqd
    lB htime V.toaqx D qgM
  refine ⟨K.zat hmin V D zas hdd, ?_⟩
  simpa only [Real.sqrt_zero] using
    mkb K.fqd
      lB htime V.toaqx D qgM
theorem zau (K : oz 2 M)
    {τ : ℝ} {p : adA K.flow 0 0 τ} (S : a1F p)
    (E : agB (Icc 0 (Real.sqrt τ)) S.curve
      (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ))))
    (hmin : ∀ q : adA K.flow 0 0 τ, q.curve 0 = p.curve 0 →
      ag4 K.flow 0 0 τ p.curve ≤ ag4 K.flow 0 0 τ q.curve)
    (atM : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      aTN K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) E s)
    (yP : acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) = 0)
    (V : b2D K.flow 0 0 τ p) :
    ∃ D : aHY V.toaqx,
      0 ≤ by1 V.toaqx D ∧
      Qs (bDB V.toaqx D) volume 0 (Real.sqrt τ) := by
  obtain ⟨D⟩ := cgG V.toaqx
  exact ⟨D, K.zar S E hmin atM yP V D⟩
end PoincareMT.oz
end
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M] [T3Space M] [SecondCountableTopology M]
set_option backward.isDefEq.respectTransparency false in
theorem mlx {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (q0 : Qx (𝓡 n) M) :
    Set.Ico 0 (Real.sqrt iE) ⊆ dGo F T iE 0 q0 := by
  have yT : 0 < Real.sqrt iE := Real.sqrt_pos.mpr aaJ
  have qfR : (0 : ℝ) ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨neg_lt_zero.mpr yT, yT⟩
  let A := j3e F jo T iE aaJ ko 0 qfR q0
  let D := dGo F T iE 0 q0
  let γ := fqa F T iE 0 q0
  let deM := max 0 ((F.metric T).inner q0.proj q0.2 q0.2)
  have zW : aQr (n := n) γ 0 = q0 := A.cT9
  have hstart : γ 0 = q0.proj := congrArg Bundle.TotalSpace.proj zW
  have zQ : blb F T γ 0 = (F.metric T).inner q0.proj q0.2 q0.2 := by
    have h := congrArg (fun q : Qx (𝓡 n) M ↦
      (F.metric T).inner q.proj q.2 q.2) zW
    simpa [blb, aQr] using h
  intro S hS
  obtain ⟨c, hSc, aNQ⟩ := exists_between hS.2
  have hc0 : 0 < c := hS.1.trans_lt hSc
  have fZj : c ^ 2 < iE := by
    nlinarith [Real.sq_sqrt aaJ.le]
  obtain ⟨K0, hK0, hbound⟩ := y7B F jo T iE
    aaJ ko acn q0.proj (c ^ 2) deM (sq_pos_of_pos hc0) fZj
    (le_max_left _ _)
  let K := K0 ∩ (Set.Icc 0 S ×ˢ (Set.univ : Set (Qx (𝓡 n) M)))
  have hK : Qk K := hK0.inter_right (isClosed_Icc.prod isClosed_univ)
  have bMF : ∀ z ∈ K, z.1 ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    intro z hz
    exact ⟨(neg_lt_zero.mpr yT).trans_le hz.2.1.1, hz.2.1.2.trans_lt hS.2⟩
  have abP : ∀ s ∈ Set.Icc 0 S, s ∈ D → (s, aQr (n := n) γ s) ∈ K := by
    intro s hs hsD
    refine ⟨hbound γ D A.acq A.blx A.bbc A.isLocal hstart
      (zQ.trans_le (le_max_right _ _)) s hsD hs.1 ?_, hs, Set.mem_univ _⟩
    rw [Real.sqrt_sq hc0.le]
    exact hs.2.trans_lt hSc
  obtain ⟨r, hr, bql⟩ := y7E F jo T iE
    aaJ ko K hK bMF
  have hstep : ∀ s ∈ Set.Icc 0 S, s ∈ D → Set.Ioo (s - r) (s + r) ⊆ D := by
    intro s hs hsD
    obtain ⟨B, hB⟩ := bql (s, aQr (n := n) γ s) (abP s hs hsD)
    exact hB.trans (y7H F jo T iE aaJ
      ko 0 qfR q0 s hsD B)
  exact y7C D A.acq A.bbc S hS.1 r hr hstep
    ⟨hS.1, le_rfl⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem zcf {J : Set ℝ} (F : bY n M J)
    (T a b : ℝ) (hab : a ≤ b) (γ δ : ℝ → M) (d e : ℝ → ℝ)
    (heq : Set.EqOn γ δ (Set.Ioo a b)) (hde : Set.EqOn d e (Set.Ioo a b)) :
    (∫ t in a..b, t * Real.sqrt t * c1z F T γ d t) =
      ∫ t in a..b, t * Real.sqrt t * c1z F T δ e t := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro t ht
  have hlocal : γ =ᶠ[nhds t] δ := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq
  have hderiv := hlocal.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  have hv : (jV (n := n) γ t : Qa ℝ (Fin n)) =
      jV (n := n) δ t :=
    congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) ↦ L 1) hderiv
  have zW : (⟨γ t, jV (n := n) γ t⟩ : Qx (𝓡 n) M) =
      ⟨δ t, jV (n := n) δ t⟩ :=
    Bundle.TotalSpace.ext (heq ht) (heq_of_eq hv)
  have hvalue := congrArg (fun q : Qx (𝓡 n) M ↦
    -e t - (F.connection (T - t)).aF q.1 / t -
      2 * mvfderiv (𝓡 n) (F.connection (T - t)).aF q.1 q.2 +
      2 * (F.connection (T - t)).e4 q.1 q.2 q.2) zW
  unfold c1z
  dsimp only
  rw [hde ht]
  exact congrArg (fun v : ℝ ↦ t * Real.sqrt t * v) hvalue
theorem mk5 {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE b : ℝ}
    (ko : Set.Icc (T - iE) T ⊆ J) {p q : M}
    (r : aZQ F T iE p q b)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (heq : Set.EqOn r.path.curve (A.gamma Z) (Set.Icc 0 b)) :
    bwq F T r.path.curve r.bI3 b =
      bwq F T (A.gamma Z) (cvH F T (A.gamma Z)) b := by
  apply zcf F T 0 b r.ai5.le _ _ _ _
    (heq.mono Set.Ioo_subset_Icc_self)
  intro t ht
  rw [y8B jo ko r ht, heq (Set.Ioo_subset_Icc_self ht)]
  rfl
theorem mkZ {J : Set ℝ} {F : bY n M J}
    {T iE b : ℝ} {p q : M} (r : aZQ F T iE p q b)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (heq : Set.EqOn r.path.curve (A.gamma Z) (Set.Icc 0 b)) :
    r.representative (q, b) = A.action Z b / (2 * Real.sqrt b) := by
  rw [r.cbo (q, b) r.aCc, r.ijW]
  exact congrArg (fun a : ℝ ↦ a / (2 * Real.sqrt b))
    (dEu F T 0 b r.ai5.le _ _ (heq.mono Set.Ioo_subset_Icc_self))
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem qeO {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    bwq F T (A.gamma Z) (cvH F T (A.gamma Z)) b =
      A.action Z b / 2 -
        ((Real.sqrt b) ^ 3 *
          (F.connection (T - (Real.sqrt b) ^ 2)).aF (A.wJ Z (Real.sqrt b)) +
          Real.sqrt b * blb F T (A.wJ Z) (Real.sqrt b) / 4) := by
  let U := ((fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH) ∩
    Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hU : IsOpen U := (A.aKW.preimage
    (continuous_const.prodMk continuous_id)).inter isOpen_Ioo
  have hKU : Set.Icc 0 (Real.sqrt b) ⊆ U := by
    intro s hs
    have aJh := hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact ⟨A.aA2 ⟨Set.mem_univ _, hs.1, aJh⟩,
      (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1, aJh⟩
  have hα := (eTZ A Z).mono
    (show U ⊆ (fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH from Set.inter_subset_left)
  let S : ℝ → ℝ := fun s ↦ (F.connection (T - s ^ 2)).aF (A.wJ Z s)
  let E := blb F T (A.wJ Z)
  have hS : Qm ℝ ∞ S U :=
    ((eXA F jo T iE aaJ ko).comp
      (contMDiffOn_id.prodMk hα) (fun s hs ↦ ⟨hs.2, Set.mem_univ _⟩)).contDiffOn
  have hE : Qm ℝ ∞ E U := mki F T iE aaJ ko
    (A.wJ Z) U hU hα Set.inter_subset_right
  let P : ℝ → ℝ := fun s ↦ s ^ 3 * S s + s * E s / 4
  let D : ℝ → ℝ := fun s ↦ 2 * s ^ 2 * S s + (1 / 2 : ℝ) * E s
  have hP : Qm ℝ ∞ P U :=
    ((contDiffOn_id.pow 3).mul hS).add ((contDiffOn_id.mul hE).div_const 4)
  have hD : Qm ℝ ∞ D U :=
    ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hS).add (contDiffOn_const.mul hE)
  have hPi : Qs (deriv P) MeasureTheory.volume 0 (Real.sqrt b) :=
    ((hP.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn.mono hKU).intervalIntegrable_of_Icc
      (Real.sqrt_nonneg b)
  have hDi : Qs D MeasureTheory.volume 0 (Real.sqrt b) :=
    (hD.continuousOn.mono hKU).intervalIntegrable_of_Icc (Real.sqrt_nonneg b)
  have avp : (∫ s in 0..Real.sqrt b, deriv P s) = P (Real.sqrt b) - P 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hPi
    intro s hs
    have hs' : s ∈ Set.Icc 0 (Real.sqrt b) := by
      simpa only [Set.uIcc_of_le (Real.sqrt_nonneg b)] using hs
    exact ((hP.contDiffAt (hU.mem_nhds (hKU hs'))).differentiableAt (by simp)).hasDerivAt
  have eL3 (s : ℝ) (hs : s ∈ Set.Ioo 0 (Real.sqrt b)) :
      deriv P s = 3 * s ^ 2 * S s + s ^ 3 * deriv S s +
        (E s + s * deriv E s) / 4 := by
    have hSd := ((hS.contDiffAt (hU.mem_nhds (hKU (Set.Ioo_subset_Icc_self hs)))).differentiableAt
      (by simp)).hasDerivAt
    have hEd := ((hE.contDiffAt (hU.mem_nhds (hKU (Set.Ioo_subset_Icc_self hs)))).differentiableAt
      (by simp)).hasDerivAt
    convert! (((hasDerivAt_pow 3 s).mul hSd).add
      (((hasDerivAt_id s).mul hEd).div_const 4)).deriv using 1 <;>
      simp only [P, Nat.cast_ofNat, Nat.reduceSub, one_mul, id_eq]
  have hsq : ∀ s ∈ Set.Ioo (min 0 (Real.sqrt b)) (max 0 (Real.sqrt b)),
      Qr (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    intro s _
    simpa using hasDerivAt_pow 2 s
  have hpos : ∀ s ∈ Set.Ioo (min 0 (Real.sqrt b)) (max 0 (Real.sqrt b)), 0 ≤ 2 * s := by
    intro s hs
    have hs' : 0 < s := by simpa only [min_eq_left (Real.sqrt_nonneg b)] using hs.1
    positivity
  let H := c1z F T (A.gamma Z) (cvH F T (A.gamma Z))
  have apo := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := fun t ↦ t * Real.sqrt t * H t)
    (continuous_pow 2).continuousOn hsq hpos
  simp only [zero_pow two_ne_zero, Real.sq_sqrt hb.le] at apo
  have afT : (∫ s in 0..Real.sqrt b, D s) = A.action Z b :=
    (fp4 A Z b hb hmax).symm
  change (∫ t in 0..b, t * Real.sqrt t * H t) = A.action Z b / 2 - P (Real.sqrt b)
  rw [← apo]
  calc
    (∫ s in 0..Real.sqrt b, (s ^ 2 * Real.sqrt (s ^ 2) * H (s ^ 2)) * (2 * s)) =
        ∫ s in 0..Real.sqrt b, (D s / 2 - deriv P s) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_nonneg b)
      intro s hs
      dsimp only
      rw [Real.sqrt_sq hs.1.le, eL3 s hs,
        qht jo aaJ ko A Z b hb hmax s hs]
      dsimp only [D, S, E]
      ring
    _ = A.action Z b / 2 - P (Real.sqrt b) := by
      rw [intervalIntegral.integral_sub (hDi.div_const 2) hPi,
        intervalIntegral.integral_div, afT, avp]
      simp only [P, zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_div, add_zero, sub_zero]
set_option backward.isDefEq.respectTransparency false in
theorem qfm {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    bwq F T (A.gamma Z) (cvH F T (A.gamma Z)) b =
      A.action Z b / 2 - b * Real.sqrt b *
        ((F.connection (T - b)).aF (A.gamma Z b) +
          (F.metric (T - b)).inner (A.gamma Z b)
            (jV (A.gamma Z) b) (jV (A.gamma Z) b)) := by
  have hs : Real.sqrt b ∈ Set.Ioo 0 (Real.sqrt iE) :=
    ⟨Real.sqrt_pos.mpr hb, Real.sqrt_lt_sqrt hb.le hmax⟩
  have hbase := A.azL Z (Real.sqrt b) ⟨hs.1.le, hs.2⟩
  have em0 := gMH A Z (Real.sqrt b) hs
  have dyC := congrArg (fun t : ℝ ↦
    (jV (A.gamma Z) t : Qa ℝ (Fin n))) (Real.sq_sqrt hb.le)
  have abx : (jV (A.wJ Z) (Real.sqrt b) : Qa ℝ (Fin n)) =
      (2 * Real.sqrt b) • jV (A.gamma Z) b :=
    em0.trans (congrArg (fun v : Qa ℝ (Fin n) ↦ (2 * Real.sqrt b) • v) dyC)
  simp only [Real.sq_sqrt hb.le] at hbase
  rw [qeO jo aaJ ko A Z b hb hmax]
  unfold blb
  rw [Real.sq_sqrt hb.le, hbase, abx]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have bav : Real.sqrt b ^ 3 = b * Real.sqrt b := by rw [pow_succ, Real.sq_sqrt hb.le]
  ring_nf
  rw [bav]
  ring
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T2Space M]
theorem mkJ {J : Set ℝ} {F : bY n M J}
    {T : ℝ} {γ : ℝ → M} {U : Set ℝ} {s0 : ℝ} {v0 : Qd (𝓡 n) (γ s0)}
    (b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (A : bGA F T γ U s0 v0) (s : ℝ) (hs : s ∈ A.domain)
    (B : bGA F T γ U s (A.field s)) :
    ∃ C : bGA F T γ U s0 v0,
      C.domain = A.domain ∪ B.domain ∧
        (∀ t ∈ A.domain, C.field t = A.field t) ∧
        (∀ t ∈ B.domain, C.field t = B.field t) := by
  classical
  have hp := iFo F T b hb ko γ A.field B.field
    (A.domain ∩ B.domain) (A.acq.inter B.acq)
    (A.blx.ordConnected.inter B.blx.ordConnected).isPreconnected
    (fun _ ht ↦ htime (A.aIH ht.1))
    (hγ.mono (fun _ ht ↦ A.aIH ht.1))
    (A.adapted.mono Set.inter_subset_left) (B.adapted.mono Set.inter_subset_right)
    s ⟨hs, B.bbc⟩ B.cn8.symm
  let P : ∀ t, Qd (𝓡 n) (γ t) :=
    fun t ↦ if t ∈ A.domain then A.field t else B.field t
  have heA : ∀ t ∈ A.domain, P t = A.field t := fun t ht ↦ if_pos ht
  have heB : ∀ t ∈ B.domain, P t = B.field t := by
    intro t ht
    by_cases htA : t ∈ A.domain
    · exact (heA t htA).trans (hp t ⟨htA, ht⟩)
    · exact if_neg htA
  have hgA : ∀ t ∈ A.domain, ∀ᶠ r in 𝓝 t, P r = A.field r := by
    intro t ht
    filter_upwards [A.acq.mem_nhds ht] with r hr using heA r hr
  have hgB : ∀ t ∈ B.domain, ∀ᶠ r in 𝓝 t, P r = B.field r := by
    intro t ht
    filter_upwards [B.acq.mem_nhds ht] with r hr using heB r hr
  have hP : aL5 F T γ P (A.domain ∪ B.domain) := by
    apply aL5.fp8
    intro t ht
    rcases ht with ht | ht
    · exact ⟨A.field, A.domain, A.acq, ht, A.adapted, hgA t ht⟩
    · exact ⟨B.field, B.domain, B.acq, ht, B.adapted, hgB t ht⟩
  let C : bGA F T γ U s0 v0 := {
    domain := A.domain ∪ B.domain
    acq := A.acq.union B.acq
    blx := A.blx.union s hs B.bbc B.blx
    bbc := Or.inl A.bbc
    aIH := fun _ ht ↦ ht.elim (fun h ↦ A.aIH h) (fun h ↦ B.aIH h)
    field := P
    adapted := hP
    cn8 := (heA s0 A.bbc).trans A.cn8
  }
  exact ⟨C, rfl, heA, heB⟩
theorem mkK {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (s0 : ℝ) (hs0 : s0 ∈ U) (v0 : Qd (𝓡 n) (γ s0))
    (s : ℝ) (hs : s ∈ cC0 F T γ U s0 v0)
    (B : bGA F T γ U s (dVV F T γ U s0 v0 s)) :
    B.domain ⊆ cC0 F T γ U s0 v0 := by
  let A := iFl F T b hb ko γ U hU htime hγ s0 hs0 v0
  obtain ⟨C, hC, _, _⟩ := mkJ b hb ko htime hγ A s hs B
  intro t ht
  exact C.eep (hC.symm ▸ Or.inr ht)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem mke {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (α : ℝ → M) (A Y W : ∀ s, Qd (𝓡 n) (α s))
    (U : Set ℝ) (hU : IsOpen U) (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hA : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, A s⟩ : Qx (𝓡 n) M)) U)
    (hY : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, Y s⟩ : Qx (𝓡 n) M)) U)
    (hW : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, W s⟩ : Qx (𝓡 n) M)) U) :
    Qm ℝ ∞ (fun s ↦ b7d F T (α s) s (A s) (Y s) (W s)) U := by
  intro t ht
  let p := α t
  let e := chartAt E p
  let V := U ∩ α ⁻¹' e.source
  have hV : IsOpen V := hα.continuousOn.isOpen_inter_preimage hU e.open_source
  have htV : t ∈ V := ⟨ht, mem_chart_source E p⟩
  let y : ℝ → E := fun s ↦ e (α s)
  let a : ℝ → E := fun s ↦ mfderiv (𝓡 n) (𝓡 n) e (α s) (A s)
  let v : ℝ → E := fun s ↦ mfderiv (𝓡 n) (𝓡 n) e (α s) (Y s)
  let w : ℝ → E := fun s ↦ mfderiv (𝓡 n) (𝓡 n) e (α s) (W s)
  have hy : Qm ℝ ∞ y V :=
    (contMDiffOn_chart.comp (hα.mono Set.inter_subset_left) (fun _ hs ↦ hs.2)).contDiffOn
  have ha := fpZ p α A V (hA.mono Set.inter_subset_left)
    (fun _ hs ↦ hs.2)
  have hv := fpZ p α Y V (hY.mono Set.inter_subset_left)
    (fun _ hs ↦ hs.2)
  have hw := fpZ p α W V (hW.mono Set.inter_subset_left)
    (fun _ hs ↦ hs.2)
  let f : ℝ → ℝ := fun s ↦ j2T
    (aqy F T p) (a3n F T p) (s, y s) (a s) (v s) (w s)
  have hf : Qm ℝ ∞ f V := y4Y
    (aqy F T p) (a3n F T p)
    (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ e.target) (isOpen_Ioo.prod e.open_target)
    (bGy F T b hb ko p)
    (dGm F jo T b hb ko p)
    (fun z hz ξ hξ ↦ bUs F T p z hz.2 ξ hξ)
    V (fun s ↦ (s, y s)) a v w (contDiffOn_id.prodMk hy) ha hv hw
    (fun s hs ↦ ⟨htime hs.1, e.map_source hs.2⟩)
  apply ((hf.contDiffAt (hV.mem_nhds htV)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hV.mem_nhds htV] with s hs
  have h := y44 F jo T b hb ko p s (htime hs.1)
    (y s) (e.map_source hs.2) (a s) (v s) (w s)
  change f s = b7d F T (e.symm (e (α s))) s
    (aaf p (a s) (e.symm (e (α s))))
    (aaf p (v s) (e.symm (e (α s))))
    (aaf p (w s) (e.symm (e (α s)))) at h
  rw [e.left_inv hs.2, bms p (α s) (A s) hs.2,
    bms p (α s) (Y s) hs.2,
    bms p (α s) (W s) hs.2] at h
  exact h.symm
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qo M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
theorem ysP
    (S : afB.{u})
    {G : uO.{u}} {T : ℝ}
    (H : zX G T M)
    (he : H.epsilon ≤ S.aiz.dVe) :
    ∃ L : bjx H,
      ∃ N : btY H,
        N.limit = L ∧ anJ * H.epsilon ≤ S.aiz.cKf.l8 := by
  obtain ⟨L⟩ := S.aiz.pUP H he
  exact ⟨L, ⟨L⟩, rfl, S.eV3 he⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.bfZ
variable {S : afB.{u}} (A : bfZ S)
  {p : afC S.constants} {F : kW.{u}}
  {O : adG F} (hp : S.avL p)
  (old : apF p F O)
  {Q : cbO.{u} p} {N : bMu p Q}
  (controls : dcK p F O Q N)
  (hstart : wO p.i ≤ O.H)
  (j6 : O.H < wO (p.i + 1))
include hp old controls hstart j6 in
theorem ys6 :
    F.parameters.h O.H ≤ F.aj5.R₀ ^ (-1 / 2 : ℝ) ∧
      F.parameters.h O.H ≤
        (F.parameters.delta O.H * F.parameters.r O.H) * F.parameters.delta O.H ∧
      F.parameters.h O.H ≤
        (F.parameters.delta O.H * F.parameters.r O.H) / (2 * F.parameters.C) := by
  have hr := controls.eTs O.H ⟨hstart, j6⟩
  have hh : F.parameters.h O.H = S.setup.selector.h
      (F.parameters.delta O.H * F.parameters.r O.H) (F.parameters.delta O.H) := by
    simpa only [hp.ayk] using controls.fUm O.H ⟨hstart, j6⟩
  have hd := F.parameters.avI O.H O.bMv.le
  have bOo := old.iBI hp O.H O.bMv.le
  have hD : 0 < S.bd7 := by rw [← hp.gJD]; exact p.cna 0
  have hre : F.parameters.r O.H ≤ S.setup.epsilon := by
    rw [hr]
    exact N.evT.trans ((p.bd5 _).trans_eq
      (congrArg a76.epsilon hp.ayk))
  have hrpos := F.parameters.r_pos O.H O.bMv.le
  have jD := mul_pos hd hrpos
  have l9M : F.parameters.delta O.H * F.parameters.r O.H ≤
      S.bd7 * S.setup.epsilon := mul_le_mul bOo hre hrpos.le hD.le
  have hm := S.setup.selector.fT5 (F.parameters.delta O.H) hd.le
    jD.le (mul_pos hD S.setup.epsilon_pos).le l9M
  have hm' := S.setup.selector.fT4 (S.bd7 * S.setup.epsilon)
    (mul_pos hD S.setup.epsilon_pos).le hd.le hD.le bOo
  have cQ := le_min_iff.mp (S.ysH _ _ jD hd)
  rw [hh]
  refine ⟨?_, cQ.1, ?_⟩
  · rw [old.aZ0]
    exact hm.trans (hm'.trans S.aiz.iz4)
  · simpa only [old.C_eq, hp.ayk] using cQ.2
noncomputable def gKz
    (hdomain : F.vO = Ico 0 O.H)
    (L : aRq F O.H) (core : Set (F.slice L.start).carrier) :
    aGo F O.H := by
  classical
  have cW := A.yso hp old controls hstart j6
  have jD : F.parameters.delta O.H * F.parameters.r O.H < A.ch5 N.nO := by
    simpa only [cW.1] using cW.2.2
  have hbounds := ys6 hp old controls hstart j6
  exact {
    a6V := O.bMv
    azJ := hdomain
    akS := L
    admissible := old.admissible
    amQ := fun t ht => old.amQ t
      (by simpa only [hdomain, abg] using ht) ht
    canonical := fun t ht => old.ys7 j6.le
      controls.canonical controls.eTs t
      (by simpa only [hdomain, abg] using ht) ht
    asd := fun t ht => controls.asd t
      (by simpa only [hdomain, abg] using ht) ht
    rho := F.parameters.delta O.H * F.parameters.r O.H
    fou := rfl
    rho_pos := mul_pos (F.parameters.avI O.H O.bMv.le)
      (F.parameters.r_pos O.H O.bMv.le)
    iAa := by
      simpa only [cW.1] using
        jD.trans_le ((A.maX N.r_pos).le.trans (A.jZb N.nO))
    r₀ := A.ch5 N.nO
    cnQ := A.iBH N.r_pos
    fZB := jD
    bjz := core
    pUZ := by
      by_cases h : core.Nonempty
      · exact .nonempty h
      · exact .empty (Set.not_nonempty_iff_eq_empty.mp h)
    gJG := by
      rw [old.aZ0]
      exact (old.iBI hp O.H O.bMv.le).trans
        (hp.gJD ▸ p.fZz 0)
    pU2 := hbounds.1
    l6O := hbounds.2.1
    pU3 := hbounds.2.2 }
end PoincareMT.bfZ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
private theorem yor
    (F : ald n X time I) {gamma : ℝ → F.Point}
    {sigma : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C)
    (kN : Qf 𝓘(ℝ, ℝ) (gI n) 1 gamma (Icc a b))
    (oO : Qs sigma volume a b) (hnonneg : ∀ s, 0 ≤ sigma s)
    (aev : ∀ s ∈ Ioo a b, k6.dCj F (gamma s)
      (mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1)
      (mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1) ≤ sigma s) :
    k6.cbi F (gamma a) (gamma b) ≤ ENNReal.ofReal
      (((∫ s in a..b, sigma s) + (b - a) * C ^ 2) / (2 * C)) := by
  let : Bundle.RiemannianBundle (Qd (gI n) : F.Point → Type _) :=
    ⟨(k6.bCY F).toRiemannianMetric⟩
  have hint : Qs (fun s => (sigma s + C ^ 2) / (2 * C)) volume a b :=
    (oO.add intervalIntegrable_const).div_const _
  apply (riemannianEDist_le_pathELength kN rfl rfl hab).trans
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc
    _ ≤ ∫⁻ s in Ioo a b, ENNReal.ofReal ((sigma s + C ^ 2) / (2 * C)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have hnorm : k6.dCj F (gamma s)
          (mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1)
          (mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1) =
            ‖mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1‖ ^ 2 :=
        real_inner_self_eq_norm_sq (mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1)
      have hv := aev s hs
      rw [hnorm] at hv
      apply (le_div_iff₀ (by positivity : 0 < 2 * C)).mpr
      nlinarith [sq_nonneg (‖mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1‖ - C)]
    _ = ENNReal.ofReal (∫ s in a..b, (sigma s + C ^ 2) / (2 * C)) := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      symm
      apply ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint)
      exact ae_of_all _ (fun s => div_nonneg (add_nonneg (hnonneg s) (sq_nonneg C))
        (by positivity))
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_add oO intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
theorem yoc
    (F : ald n X time I) {gamma : ℝ → F.Point}
    {sigma : ℝ → ℝ} {a b C : ℝ} (hab : a < b) (hC : 0 < C)
    (kN : Ql gamma (Icc a b))
    (l7 : Qf 𝓘(ℝ, ℝ) (gI n) 1 gamma (Ioo a b))
    (oO : Qs sigma volume a b) (hnonneg : ∀ s, 0 ≤ sigma s)
    (aev : ∀ s ∈ Ioo a b, k6.dCj F (gamma s)
      (mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1)
      (mfderiv 𝓘(ℝ, ℝ) (gI n) gamma s 1) ≤ sigma s) :
    k6.cbi F (gamma a) (gamma b) ≤ ENNReal.ofReal
      (((∫ s in a..b, sigma s) + (b - a) * C ^ 2) / (2 * C)) := by
  let : Bundle.RiemannianBundle (Qd (gI n) : F.Point → Type _) :=
    ⟨(k6.bCY F).toRiemannianMetric⟩
  let : EMetricSpace F.Point := .ofRiemannianMetric (gI n) F.Point
  let bound := ((∫ s in a..b, sigma s) + (b - a) * C ^ 2) / (2 * C)
  have aj4 (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      k6.cbi F (gamma s) (gamma t) ≤ ENNReal.ofReal bound := by
    have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    have hint := oO.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le hab.le]
      exact Icc_subset_Icc hs.1.le ht.2.le)
    have uj := yor F hst hC (l7.mono hsub)
      hint hnonneg (fun r hr => aev r (hsub ⟨hr.1.le, hr.2.le⟩))
    apply uj.trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add
    · exact intervalIntegral.integral_mono_interval hs.1.le hst ht.2.le
        (ae_of_all _ hnonneg) oO
    · exact mul_le_mul_of_nonneg_right (by linarith [hs.1, ht.2]) (sq_nonneg C)
  have hopen (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      edist (gamma s) (gamma t) ≤ ENNReal.ofReal bound := by
    rcases le_total s t with hst | hts
    · exact aj4 s t hs ht hst
    · rw [edist_comm]
      exact aj4 t s ht hs hts
  have hleft (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      edist (gamma s) (gamma t) ≤ ENNReal.ofReal bound := by
    apply le_on_closure (fun r hr => hopen r hr t ht)
    · simpa only [closure_Ioo hab.ne, Function.comp_def] using
        continuous_edist.comp_continuousOn (kN.prodMk continuousOn_const)
    · exact continuousOn_const
    · simpa only [closure_Ioo hab.ne] using hs
  change edist (gamma a) (gamma b) ≤ ENNReal.ofReal bound
  apply le_on_closure (fun r hr => hleft a ⟨le_rfl, hab.le⟩ r hr)
  · simpa only [closure_Ioo hab.ne, Function.comp_def] using
      continuous_edist.comp_continuousOn (continuousOn_const.prodMk kN)
  · exact continuousOn_const
  · simp only [closure_Ioo hab.ne, mem_Icc, le_refl, and_true]
    exact hab.le
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem yjn
    {F : uO.{u}} (G : boH F)
    (j5 : aaM.{u} 3)
    {C : l5.{u}} [CompactSpace C.carrier]
    {origin scale : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    (aMI : RiemannianMetric 3 C.carrier) {mu A h : ℝ}
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h)
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (z : U)
      (v : Qd (𝓡 3) z.val),
      scale * (mu * aMI.inner z.val v v) ≤ e.abL s hs z.val v v)
    (center : C.carrier) (hsource : (U : Set C.carrier) = aMI.ball center (A * h))
    {T tau a b : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T 0 tau x y)
    (ha : 0 < a) (hab : a < b) (a8a : b ≤ tau) (a1V : b - a ≤ h ^ 2)
    (himage : MapsTo p.curve (Ioo a b) (range (ato G.realization e)))
    (l9j : G.realization.e9.rW (p.curve a) ∈
      (ap5 origin scale e.iO J).domain)
    (hout : p.curve a ∉ range (ato G.realization e))
    (z : (G.realization.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (j6 : p.curve b = ato G.realization e z)
    (hinner : z.2.val ∈ aMI.ball center (A * h / 2)) :
    mu * A ^ 2 / 4 ≤ ∫ t in a..b, bwk p t := by
  obtain ⟨beta, heq, _, l7, lB, hpoint, hint, _⟩ :=
    yjo G j5 e hI aMI hmu hbound p ha hab a8a himage
  obtain ⟨xi, hxi, aap, l9d, _, _⟩ :=
    pYA aMI hab l7 hint
  have cS2 : Ql p.curve (Icc a b) :=
    p.bqM.mono (Icc_subset_Icc ha.le a8a)
  have apV : EqOn (fun t => (beta t).2.val) xi (Ioo a b) := aap.symm
  have cW := yjp G.realization e hab
    cS2 hxi.continuousOn beta heq apV lB l9j hout
  have o9 : xi a ∉ aMI.ball center (A * h) := by
    rw [← hsource]
    rw [frontier, U.isOpen.interior_eq] at cW
    exact cW.2
  have yjq : xi b ∈ aMI.ball center (A * h / 2) := by
    rw [pYB G.realization e hab ⟨hab.le, le_rfl⟩
      cS2 hxi.continuousOn beta heq apV z j6]
    exact hinner
  apply yjr aMI hab hmu hA hh a1V hxi.continuousOn
    l9d (bwk p)
    (ixJ j5 p ha hab.le a8a) _ center yjq o9
  intro t ht
  have acP : xi =ᶠ[𝓝 t] fun r => (beta r).2.val := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact aap hr
  rw [pYM aMI acP]
  exact hpoint t ht
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
local macro "RepairedBoundedDistanceTheory" ".{" u:level "}" : term =>
  `(PoincareMT.esw.{$u})
open PoincareMT.adY
namespace PoincareMT
theorem xeL
    (h03 : ∀ (M : Type u) [Qb M] [T2Space M]
      [SecondCountableTopology M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [CompactSpace M], a6O 3 M)
    (h04 : kD.{u})
    (A : aKf.{u})
    (h27 : c1V.{u})
    (h28 : RepairedBoundedDistanceTheory.{u})
    (h31 : eVw.{u})
    (h32 : fnM.{u}) :
    fM3.{u} := by
  have _ := h04
  exact M45.yoM A h27 h28 h31 h32
    M45.yoN M45.yoO
    (M45.yoP h03) (M45.yoQ h03)
    M45.pEr M45.yoR
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
variable (P : kD.{0}) {g0 : k5}
  (E0 : aHV g0) (F : ao0 g0)
  (e : ahQ g0.metric)
  {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA 3 ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS 3 ≃L[ℝ] Qa ℝ (Fin dS)) (p : aoG e)
include P E0 qH qA qS p
theorem wV3 {T : ℝ}
    (hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1) :
    Qq
      (fun j t => dp7 (qH : FH 3 →L[ℝ] Qa ℝ (Fin dH))
        (aSU e) (cBU e F.flow (j + 1) t))
      (fun _ => 0) atTop (Icc 0 T) := by
  let : Qo cZ := borel _
  let : Qv cZ := ⟨rfl⟩
  have hE :=
    wV4 P E0 F e qH qA qS p hT
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hE) ε hε] with j hj t ht
  have hnn := wV5
    (qH : FH 3 →L[ℝ] Qa ℝ (Fin dH)) (aSU e)
    (cBU e F.flow (j + 1) t)
  have htJ : t ∈ Ico 0 F.lifetime ∩ Ico 0 1 :=
    ⟨⟨ht.1, ht.2.trans_lt hT.1.2⟩, ⟨ht.1, ht.2.trans_lt hT.2.2⟩⟩
  have hle :
      dp7 (qH : FH 3 →L[ℝ] Qa ℝ (Fin dH))
          (aSU e)
          (cBU e F.flow (j + 1) t) ≤
        dEv e qH qA qS F.flow p (j + 1) t := by
    simpa [dp7] using
      wVB e qH qA qS F.flow p htJ (j + 1)
  have hEd : dEv e qH qA qS F.flow p (j + 1) t < ε := by
    have := hj t ht
    rwa [dist_comm, dist_eq_norm, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (lPa e qH qA qS F.flow p (j + 1) t)]
      at this
  rw [dist_comm, dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle.trans_lt hEd
theorem ps4
    {T : ℝ} (hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ k ≥ N, ∀ t ∈ Icc 0 T,
      ∀ x ∈ bo5 e (17 / 5) (23 / 5),
        ‖iteratedFDeriv ℝ m
          (cBU e F.flow (k + 1) t) x‖ < ε := by
  let : Qo cZ := borel _
  let : Qv cZ := ⟨rfl⟩
  let U := aoG e
  have hU : IsOpen U := aj6 e
  have hφ := (c2D e).1.continuous
  have hφc := (bXN e).1
  have hφU := cBY e
  have hK : Qk (bo5 e (17 / 5) (23 / 5)) :=
    dT9 e (by norm_num)
  have hKφ : bo5 e (17 / 5) (23 / 5) ⊆ {y | aSU e y ≠ 0} := by
    intro y hy
    have hy1 : aSU e y = 1 := gFX (e := e) hy
    simp [hy1]
  have hf : ∀ k t, t ∈ Icc (0 : ℝ) T →
      Qm ℝ ∞ (cBU e F.flow (k + 1) t) U :=
    fun k t _ => pvf e F.flow (k + 1) t
  have hbound : ∀ K, Qk K → K ⊆ U → ∀ m' : ℕ, ∃ M : ℝ,
      ∀ k t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m' (cBU e F.flow (k + 1) t) x‖ ≤ M := by
    intro K hKc hKU m'
    obtain ⟨M, hM⟩ :=
      wVA P E0 F e hT hKc m'
    refine ⟨M, fun k t ht x hx => hM (k + 1) t ht x hx (hKU hx)⟩
  have hL :=
    wV3
      P E0 F e qH qA qS p hT
  exact wV6 hU
    (qH : FH 3 →L[ℝ] Qa ℝ (Fin dH)) qH.injective
    hφ hφc hφU hf hbound hL m hK hKφ ε hε
end PoincareMT.nD
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (fVB)
end PoincareMT.Proofs.M09
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem jP9
    {J : Set ℝ} [Qt M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (T iE : ℝ) (hT : T ∈ J) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T)) :
    Nonempty (an6 F T iE) := by
  exact wWe F T iE hT aaJ ko acn
    aXQ
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wNp (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) (e : ahQ g0.metric)
    {t : ℝ} (ht : t ∈ Ico 0 F.lifetime)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : cZ) (u v : Qd (𝓡 3) x) :
    (F.flow.metric t).inner (aav A x)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
        (F.flow.metric t).inner x u v := by
  have h := pwF P E0
    (ao0.lPY F A) F e ⟨ht, ht⟩
  calc
    _ = ((ao0.lPY F A).flow.metric t).inner x u v :=
      (ao0.wZa F A t x u v).symm
    _ = _ := congrArg (fun G : RiemannianMetric 3 cZ => G.inner x u v) h
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afct :
    Qg (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afcu :
    Qh ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
structure aSi (g0 : k5)
    (F : kW.{u}) (a : ℝ) (ha : a ∈ F.lG)
    [Nonempty (F.slice a).carrier] (i : Fin (F.event a ha).w6) where
  alW : F.n5 = g0
  radius : ℝ
  radius_pos : 0 < radius
  eta : ℝ
  bgR : radius < eta⁻¹
  lifetime : ℝ
  ayl : 0 < lifetime
  comparison : azy F.n5
    ((F.event a ha).ah7 i).output ((F.event a ha).ah7 i).metric
    ((F.event a ha).ah7 i).tip (((F.event a ha).vP i).b9.scale) eta
  image_ball : ∀ r : ℝ, 0 < r → r ≤ eta⁻¹ →
    comparison.map '' F.n5.metric.ball 0 r =
      ((F.event a ha).ah7 i).metric.ball ((F.event a ha).ah7 i).tip
        (((F.event a ha).vP i).b9.scale * r)
  chart : Qj (𝓡 3) (𝓡 3) E (F.slice a).carrier ∞
  bxG : chart.source = F.n5.metric.ball 0 radius
  chart_eq : ∀ y, chart y = (F.event a ha).atJ i (comparison.map y)
  region : Set (F.slice a).carrier
  cylinder : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2)
    (Ico 0 lifetime) region
  cC9_subset : chart.target ⊆ region
  cSV : ∀ h y, y ∈ region → HEq (cylinder.forward 0 h y) y
  ordinary : a6X cylinder chart
  bre : (⟨chart.target, chart.open_target⟩ : Opens (F.slice a).carrier)
namespace aSi
variable {g0 : k5} {F : kW.{u}} {a : ℝ}
  {ha : a ∈ F.lG} [Nonempty (F.slice a).carrier]
  {i : Fin (F.event a ha).w6}
noncomputable def coefficients (D : aSi g0 F a ha i) :
    ℝ × E → aaT 3 := fun p =>
  (D.ordinary.flow.metric p.1).c7 (atK D.chart D.bre) p.2
theorem source_eq (D : aSi g0 F a ha i) :
    D.chart.source = g0.metric.ball 0 D.radius := by
  rw [D.bxG, D.alW]
theorem dnu (D : aSi g0 F a ha i) :
    Qm ℝ ∞ D.coefficients (Ico 0 D.lifetime ×ˢ D.chart.source) :=
  bdY D.ordinary.flow D.chart.open_source
    (ebk D.chart D.bre)
theorem jOu (D : aSi g0 F a ha i)
    {x : E} (hx : x ∈ D.chart.source) :
    (mfderiv (𝓡 3) (𝓡 3) (atK D.chart D.bre) x).IsInvertible := by
  have h := (eTI D.chart D.bre).isLocalDiffeomorphAt
    (𝓡 3) (𝓡 3) ∞ hx
  exact ⟨h.mfderivToContinuousLinearEquiv (by simp), rfl⟩
theorem wM7 (D : aSi g0 F a ha i)
    (t : ℝ) {x : E} (hx : x ∈ D.chart.source) :
    (D.coefficients (t, x)).IsInvertible :=
  (D.ordinary.flow.metric t).aVi
    (D.jOu hx).injective
theorem wM8 (D : aSi g0 F a ha i)
    (p : ℝ × E) (v w : E) : D.coefficients p v w = D.coefficients p w v :=
  (D.ordinary.flow.metric p.1).symm _ _ _
theorem prC (D : aSi g0 F a ha i)
    {t : ℝ} (ht : t ∈ Ioo 0 D.lifetime) {x : E} (hx : x ∈ D.chart.source) :
    Qr (fun s => D.coefficients (s, x))
      (a5C 3 (aax (fun y => D.coefficients (t, y)) x)) t := by
  let G := Poincare.Geometry.bY.ad8.asr D.ordinary.flow
    (show Ioo (0 : ℝ) D.lifetime ⊆ Ico 0 D.lifetime from Ioo_subset_Ico_self)
    ordConnected_Ioo (Ioo_infinite D.ayl).nontrivial
  exact eTM G isOpen_Ioo D.chart.open_source
    (ebk D.chart D.bre)
    (fun _ hy => D.jOu hy) ht hx
theorem iqz (D : aSi g0 F a ha i)
    {x : E} (hx : x ∈ D.chart.source) :
    D.coefficients (0, x) = D.comparison.a0U x := by
  have hh := F.parameters.h_pos a (F.ao7 (F.aiI ha))
  have jg : 0 < (F.parameters.h a)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hh)
  let g := aEY (F.metric a) ((F.parameters.h a)⁻¹ ^ 2) jg
  have hg (y) (v w) : g.inner y v w =
      (F.parameters.h a)⁻¹ ^ 2 * (F.metric a).inner y v w := rfl
  have hdomain : D.chart.source ⊆ F.n5.metric.ball 0 D.eta⁻¹ := by
    rw [D.bxG]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal D.bgR.le)
  exact (D.ordinary.iqW ⟨le_rfl, D.ayl⟩
    D.cC9_subset D.cSV g hg D.bre hx).trans
      (gEY F a ha i D.comparison g hg D.chart.open_source hdomain
        (fun y _ => D.chart_eq y) hx)
theorem wM6 (D : aSi g0 F a ha i)
    {x : E} (hx : x ∈ D.chart.source) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => D.coefficients (0, y)) x =
      iteratedFDeriv ℝ m D.comparison.a0U x := by
  have heq : (fun y => D.coefficients (0, y)) =ᶠ[𝓝 x]
      D.comparison.a0U :=
    eventually_of_mem (D.chart.open_source.mem_nhds hx) (fun _ hy => D.iqz hy)
  exact (heq.iteratedFDeriv ℝ m).eq_of_nhds
def dEd (D : aSi g0 F a ha i) :
    azy g0 ((F.event a ha).ah7 i).output
      ((F.event a ha).ah7 i).metric ((F.event a ha).ah7 i).tip
      (((F.event a ha).vP i).b9.scale) D.eta :=
  Eq.mp (congrArg (fun g : k5 =>
    azy g ((F.event a ha).ah7 i).output
      ((F.event a ha).ah7 i).metric ((F.event a ha).ah7 i).tip
      (((F.event a ha).vP i).b9.scale) D.eta) D.alW) D.comparison
end aSi
theorem jNS
    {g0 g1 : k5} (h : g0 = g1)
    {S : l5.{u}} {g : RiemannianMetric 3 S.carrier}
    {tip : S.carrier} {scale eta : ℝ} (Q : azy g0 S g tip scale eta) :
    (Eq.mp (congrArg (fun g' : k5 =>
      azy g' S g tip scale eta) h) Q).a0U =
        Q.a0U := by
  subst g1
  rfl
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae9n : Qg
    (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9o : Qh ℝ
    (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9p : Qg
    (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae9q : Qh ℝ
    (afh 3) := Prod.normedSpace
theorem wIf
    (P : aqZ.{u}) (g0 : k5)
    {C : Set E} (hC : Qk C) {R0 H K accuracy : ℝ}
    (hR0 : 2 < R0) (aBf : C ⊆ g0.metric.ball 0 (R0 - 2))
    (hH : 0 < H) (hK : 0 < K) (aHs : 0 < accuracy) :
    ∃ delta tau : ℝ, 0 < delta ∧ 0 < tau ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (a : ℝ) (ha : a ∈ F.lG) [Nonempty (F.slice a).carrier],
      ∀ (i : Fin (F.event a ha).w6) {R eta B : ℝ}, R0 ≤ R → R < eta⁻¹ → 0 < B →
      ∀ Q : azy F.n5
        ((F.event a ha).ah7 i).output ((F.event a ha).ah7 i).metric
        ((F.event a ha).ah7 i).tip (((F.event a ha).vP i).b9.scale) eta,
      eta ≤ delta →
      (∀ r : ℝ, 0 < r → r ≤ eta⁻¹ → Q.map '' F.n5.metric.ball 0 r =
        ((F.event a ha).ah7 i).metric.ball ((F.event a ha).ah7 i).tip
          (((F.event a ha).vP i).b9.scale * r)) →
      ∀ f : Qj (𝓡 3) (𝓡 3) E (F.slice a).carrier ∞,
      f.source = F.n5.metric.ball 0 R →
      (∀ y, f y = (F.event a ha).atJ i (Q.map y)) →
      ∀ {U : Set (F.slice a).carrier},
      ∀ e : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2) (Ico 0 B) U,
      f.target ⊆ U → (∀ h y, y ∈ U → HEq (e.forward 0 h y) y) →
      ∀ G : a6X e f,
      ∀ p : (⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier),
      ∀ T : ℝ, 0 < T → T < B → T ≤ H → T ≤ tau →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ y, (G.flow.connection s).iQ y ≤ K) →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ C,
        ‖aax ((G.flow.metric s).c7 (atK f p)) x -
          aax g0.metric.jd x‖ ≤ accuracy := by
  obtain ⟨d1, alpha, Z, L, hd1, _halpha, _hZ, hL, hest⟩ :=
    jOk P g0 2 hR0 hH hK
  obtain ⟨d2, hd2, oC⟩ := lLR.{u} g0 hC (half_pos aHs)
  let tau := accuracy / (2 * (L + 1))
  have hden : 0 < 2 * (L + 1) := by positivity
  refine ⟨min d1 d2, tau, lt_min hd1 hd2, div_pos aHs hden, ?_⟩
  intro F hg0 a ha _ i R eta B hR b2b hB Q jh ahJ f bq6 aEP
    U e hfU z5 G p T hT hTB hTH b2c kq s hs x hx
  subst g0
  have hxf : x ∈ f.source := by
    rw [bq6]
    exact (aBf hx).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hbounds := hest F rfl a ha i hR b2b hB Q
    (jh.trans (min_le_left _ _)) ahJ f bq6 aEP e hfU z5 G p
    T hT hTB hTH kq x (aBf hx)
  have htime : ‖aax ((G.flow.metric s).c7 (atK f p)) x -
      aax ((G.flow.metric 0).c7 (atK f p)) x‖ ≤
        L * s := by
    simpa only [sub_zero, abs_of_nonneg hs.1] using ppV
      (fun t => (G.flow.metric t).c7 (atK f p)) x
        (fun j hj => (hbounds.2 j hj).2 0 ⟨le_rfl, hT.le⟩ s hs)
  have hLt : L * s ≤ accuracy / 2 := by
    have hmul := (le_div_iff₀ hden).mp b2c
    have hLs : L * s ≤ L * T := mul_le_mul_of_nonneg_left hs.2 hL
    nlinarith only [hmul, hLs, hT]
  have hh := F.parameters.h_pos a (F.ao7 (F.aiI ha))
  have jg : 0 < (F.parameters.h a)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hh)
  let g := aEY (F.metric a) ((F.parameters.h a)⁻¹ ^ 2) jg
  have hg (y) (w z) : g.inner y w z = (F.parameters.h a)⁻¹ ^ 2 *
      (F.metric a).inner y w z := rfl
  have hfQ : f.source ⊆ F.n5.metric.ball 0 eta⁻¹ := by
    rw [bq6]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal b2b.le)
  have ace : (G.flow.metric 0).c7 (atK f p) =ᶠ[𝓝 x]
      Q.a0U := by
    filter_upwards [f.open_source.mem_nhds hxf] with y hy
    exact (G.iqW ⟨le_rfl, hB⟩ hfU z5 g hg p hy).trans
      (gEY F a ha i Q g hg f.open_source hfQ
        (fun z _ => aEP z) hy)
  have htwo : aax ((G.flow.metric 0).c7 (atK f p)) x =
      aax Q.a0U x := by
    simp only [aax, ace.eq_of_nhds, ace.fderiv_eq,
      (ace.fderiv (𝕜 := ℝ)).fderiv_eq]
  have ahL := (oC _ _ _ _ _ Q (jh.trans (min_le_right _ _))).2 x hx
  calc
    _ ≤ ‖aax ((G.flow.metric s).c7 (atK f p)) x -
        aax ((G.flow.metric 0).c7 (atK f p)) x‖ +
      ‖aax ((G.flow.metric 0).c7 (atK f p)) x -
        aax F.n5.metric.jd x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ accuracy / 2 + accuracy / 2 :=
      add_le_add (htime.trans hLt) (by rwa [htwo])
    _ = accuracy := by ring
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
theorem toi
    (n : ℕ) {k A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin n)) M]
        [Qe (𝓡 n) ∞ M] [T3Space M] [Qz M]
        [NoncompactSpace M]
        (g : RiemannianMetric n M) (D : aO g),
        mC g → (∀ x, D.iQ x ≤ k) →
        ∀ (O : M) (u : M → ℝ), Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
        (∀ x, |u x - (g.edist O x).toReal| ≤ 1) →
        ∀ F : dyD g D,
        (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, |F.toFun x t - u x| ≤ A) →
        (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x v,
          |mvfderiv (𝓡 n) (fun y ↦ F.toFun y t) x v| ≤ A * g.cV x v) →
        ∃ h : dOa g D O, h.bound = C := by
  have hK : (0 : ℝ) < max 1 k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨H, hH, k8⟩ :=
    aO.tha (n := n) hK hA
  refine ⟨max (2 * (A + 1) + 1) (max A H),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ g D hc kq O u hu akM F hvalue awQ
  have hsec := fun x v w ↦ D.nQe x v w k (kq x)
  refine ⟨dOa.toj g D O
    (F.tg5 (by norm_num : (0 : ℝ) < 1)) (by linarith : 0 ≤ A + 1)
    (g.tom O akM
      (hvalue 1 (by norm_num) le_rfl))
    (awQ 1 (by norm_num) le_rfl)
    (D.ton
      (k8 g D hc F u hu hsec hvalue awQ)), rfl⟩
theorem toq
    (n : ℕ) {k A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin n)) M]
        [Qe (𝓡 n) ∞ M] [T3Space M] [Qz M]
        [NoncompactSpace M]
        (g : RiemannianMetric n M) (D : aO g),
        mC g → (∀ x, D.iQ x ≤ k) →
        ∀ (O : M) (u : M → ℝ), Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
        (∀ x, |u x - (g.edist O x).toReal| ≤ 1) →
        ∀ F : dyD g D,
        (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x,
          |F.toFun x t - u x| ≤ A) →
        (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x,
          g.cV x (D.gradient (fun y ↦ F.toFun y t) x) ≤ A) →
        ∃ h : dOa g D O, h.bound = C := by
  obtain ⟨C, hC, tor⟩ :=
    toi n (k := k) hA
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ g D hc kq O u hu akM F hvalue awQ
  apply tor g D hc kq O u hu akM F hvalue
  intro t ht ht1 x v
  exact (D.cq9 (fun y ↦ F.toFun y t) x hA).mp
    (awQ t ht ht1 x) v
theorem kTG (n : ℕ) {k : ℝ} (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin n)) M]
        [Qe (𝓡 n) ∞ M] [T3Space M] [Qz M]
        [NoncompactSpace M]
        (g : RiemannianMetric n M) (D : aO g),
        mC g → (∀ x, D.iQ x ≤ k) →
        ∀ O : M, ∃ h : dOa g D O, h.bound = C := by
  by_cases hn0 : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro M _ _ _ _ _ _ g D
    have hdim := n7t (M := M) (n := 0)
    omega
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hK : (0 : ℝ) < max 1 k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨A, hA, evolve⟩ := tiv n (max 1 k) hn hK
  obtain ⟨C, hC, assemble⟩ :=
    toq n (k := k) hA.le
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ g D hc kq O
  let : Qo M := borel M
  let : Qv M := ⟨rfl⟩
  obtain ⟨u, hu, akM, oR⟩ := g.kSm O
  obtain ⟨F, hF, alz, _, hbound⟩ := evolve M g hc D
    (fun x v w ↦ D.nQe x v w k (kq x))
    O u hu akM
    (fun x ↦ (D.cq9 u x (by norm_num)).mpr (oR x))
  let solution : dyD g D :=
    { toFun := fun x t ↦ F (t, x)
      smooth := hF.comp
        (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun p hp ↦ ⟨hp.2, hp.1⟩)
      n7o := alz }
  exact assemble g D hc kq O u hu akM solution
    (fun t ht ht1 x ↦ (hbound t ⟨ht, ht1⟩ x).1)
    (fun t ht ht1 x ↦ (hbound t ⟨ht, ht1⟩ x).2)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem g8O {r : ℝ} (hr : 0 < r) (x : Plane) :
    tsupport (fun y => azq hr (x - y)) = Metric.closedBall x r := by
  let T : Plane ≃ₜ Plane := (Homeomorph.neg Plane).trans (Homeomorph.addLeft x)
  have hfun : (fun y => azq hr (x - y)) = azq hr ∘ T := by
    ext y
    simp [T, sub_eq_add_neg]
  rw [hfun, tsupport_comp_eq_preimage, sLY]
  ext y
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have hT : T y = x - y := by simp [T, sub_eq_add_neg]
  rw [hT, dist_eq_norm, norm_sub_rev]
theorem e90 {E : Type*} [Qg E]
    {u : Plane → E} {a : Plane} {r : ℝ}
    (hu : MemLp u 2 (volume.restrict (Metric.ball a r))) :
    LocallyIntegrable ((Metric.ball a r).indicator u) volume := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball a r)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball a r) < ⊤)⟩
  exact ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
    (hu.integrable (by norm_num))).locallyIntegrable
theorem sJv {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {p : Fin 2 → Plane → Qa ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Metric.ball 0 2)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2)))
    (hw : ∀ i b, aaK i (fun y => p i y b) (fun y => u y b)
      (Metric.ball 0 2)) {K : ℝ} (hK : 0 ≤ K)
    (zQ : ∀ i : Fin 2, ∀ a ∈ Metric.closedBall (0 : Plane) 1,
      ∀ r ∈ Ioc (0 : ℝ) 1,
        (∫ y in Metric.ball a r, ‖p i y‖ ^ 2) ≤ K * Real.sqrt r)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 16)
    (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (3 / 4)) :
    ‖fderiv ℝ (azq hr ⋆[lsmul ℝ ℝ, volume]
        (Metric.ball (0 : Plane) 2).indicator u) x‖ ≤
      (8 * Real.sqrt Real.pi * Real.sqrt K / Real.pi) *
        Real.sqrt (Real.sqrt r) / r := by
  have hsub : Metric.closedBall x r ⊆ Metric.ball (0 : Plane) 2 := by
    intro y hy
    have hy' := Metric.mem_closedBall.mp hy
    have hx' := Metric.mem_closedBall.mp hx
    exact Metric.mem_ball.mpr (by linarith [dist_triangle y x (0 : Plane)])
  have hx1 : x ∈ Metric.closedBall (0 : Plane) 1 :=
    Metric.closedBall_subset_closedBall (by norm_num) hx
  have huI := e90 hu
  have hpI (i : Fin 2) := e90 (hp i)
  have hcol (i : Fin 2) :
      ‖fderiv ℝ (azq hr ⋆[lsmul ℝ ℝ, volume]
          (Metric.ball (0 : Plane) 2).indicator u) x (EuclideanSpace.single i 1)‖ ≤
        (4 * Real.sqrt Real.pi * Real.sqrt K / Real.pi) *
          Real.sqrt (Real.sqrt r) / r := by
    rw [gmy Metric.isOpen_ball.measurableSet (hw i) huI (hpI i)
      (crc hr) (bOg hr) x
      (by rw [g8O]; exact hsub)]
    have hpi := (hp i).mono_measure
      (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hsub) le_rfl)
    have hind : ∀ᵐ y ∂volume.restrict (Metric.ball x r),
        (Metric.ball (0 : Plane) 2).indicator (p i) y = p i y := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      exact indicator_of_mem (hsub (Metric.ball_subset_closedBall hy)) (p i)
    have hint : (∫ y in Metric.ball x r,
        ‖(Metric.ball (0 : Plane) 2).indicator (p i) y‖) =
        ∫ y in Metric.ball x r, ‖p i y‖ :=
      integral_congr_ae (hind.mono fun y hy => congrArg norm hy)
    have hn := nT7 hr (hpI i) x
    rw [hint] at hn
    have he := zQ i x hx1 r ⟨hr, by linarith⟩
    calc
      _ ≤ 4 / (r ^ 2 * Real.pi) * ∫ y in Metric.ball x r, ‖p i y‖ := hn
      _ ≤ 4 / (r ^ 2 * Real.pi) *
          (Real.sqrt Real.pi * r * Real.sqrt (∫ y in Metric.ball x r, ‖p i y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (nT8 x hr hpi) (by positivity)
      _ ≤ 4 / (r ^ 2 * Real.pi) *
          (Real.sqrt Real.pi * r * Real.sqrt (K * Real.sqrt r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt he) (by positivity)) (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul hK]
        field_simp
  have hb := kLD _ (by positivity) hcol
  exact hb.trans_eq (by ring)
end PoincareMT.q6
end
end
section
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
theorem n5s (c : AffineBasis (Fin 3) ℝ Plane) (w : Plane) :
    (c.coord 1).linear w • (c 1 - c 0) +
      (c.coord 2).linear w • (c 2 - c 0) = w := by
  have h := gpw c (w + c 0)
  have h1 : c.coord 1 (w + c 0) = (c.coord 1).linear w := by
    simpa using (c.coord 1).map_vadd (c 0) w
  have h2 : c.coord 2 (w + c 0) = (c.coord 2).linear w := by
    simpa using (c.coord 2).map_vadd (c 0) w
  rw [h1, h2, add_assoc] at h
  exact add_left_cancel (h.trans (add_comm _ _))
theorem n5t (b : AffineBasis (Fin 3) ℝ Plane)
    (i j k : Fin 3) (hji : j ≠ i) (hjk : j ≠ k) (a : ℝ) :
    b j - b i ≠ a • (b k - b i) := by
  intro h
  have he := congrArg (b.coord j).linear h
  have h1 : (b.coord j).linear (b j - b i) = 1 := by
    change (b.coord j).linear (b j -ᵥ b i) = 1
    rw [AffineMap.linearMap_vsub]
    simp [hji]
  have h2 : (b.coord j).linear (b k - b i) = 0 := by
    change (b.coord j).linear (b k -ᵥ b i) = 0
    rw [AffineMap.linearMap_vsub]
    simp [hji, hjk]
  rw [h1, map_smul, h2, smul_zero] at he
  exact one_ne_zero he
theorem n5l
    (b c : AffineBasis (Fin 3) ℝ Plane) (L : Plane →L[ℝ] Plane)
    (hL : Function.Injective L) (i j k : Fin 3) (hji : j ≠ i) (hjk : j ≠ k)
    (w : Plane) (hw : L (b j - b i) = -w)
    (hk : L (b k - b i) = c 1 - c 0) : (c.coord 2).linear w ≠ 0 := by
  intro hz
  have he : w = (c.coord 1).linear w • (c 1 - c 0) := by
    simpa only [hz, zero_smul, add_zero] using (n5s c w).symm
  apply n5t b i j k hji hjk (-(c.coord 1).linear w)
  apply hL
  rw [map_smul, hw, hk, neg_smul]
  exact congrArg Neg.neg he
theorem n5k
    (b c : AffineBasis (Fin 3) ℝ Plane) (L : Plane →L[ℝ] Plane)
    (hL : Function.Injective L) (i j k : Fin 3) (hji : j ≠ i) (hjk : j ≠ k)
    (w : Plane) (hw : L (b j - b i) = -w)
    (hk : L (b k - b i) = c 2 - c 0) : (c.coord 1).linear w ≠ 0 := by
  intro hz
  have he : w = (c.coord 2).linear w • (c 2 - c 0) := by
    simpa only [hz, zero_smul, zero_add] using (n5s c w).symm
  apply n5t b i j k hji hjk (-(c.coord 2).linear w)
  apply hL
  rw [map_smul, hw, hk, neg_smul]
  exact congrArg Neg.neg he
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
variable {X : Type*} [Qb X]
theorem fGh {A B : Set X} {q : X}
    (h : A =ᶠ[𝓝 q] B) : closure A =ᶠ[𝓝 q] closure B := by
  obtain ⟨U, hU, hUo, hqU⟩ := mem_nhds_iff.mp h
  filter_upwards [hUo.mem_nhds hqU] with z hz
  apply propext
  constructor
  · intro ha
    apply closure_mono (show U ∩ A ⊆ B from fun x hx =>
      (propext_iff.mp (hU hx.1)).mp hx.2)
    exact hUo.inter_closure ⟨hz, ha⟩
  · intro hb
    apply closure_mono (show U ∩ B ⊆ A from fun x hx =>
      (propext_iff.mp (hU hx.1)).mpr hx.2)
    exact hUo.inter_closure ⟨hz, hb⟩
theorem n59 {K A U : Set X}
    (hK : IsClosed K) (l7 : closure (interior K) = K)
    (hU : IsOpen U) (hA : A ⊆ K) (hinterior : U ∩ interior K ⊆ A)
    {q : X} (hq : q ∈ U) : K =ᶠ[𝓝 q] closure A := by
  filter_upwards [hU.mem_nhds hq] with z hz
  apply propext
  constructor
  · intro hk
    apply closure_mono hinterior
    exact hU.inter_closure ⟨hz, l7.symm ▸ hk⟩
  · exact fun hz => closure_minimal hA hK hz
theorem kRC {K U A B : Set X}
    (hK : IsClosed K) (l7 : closure (interior K) = K)
    (hU : IsOpen U) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (fq : ∀ z ∈ U, z ∈ frontier K ↔ z ∉ A ∪ B)
    {q : X} (hqU : q ∈ U) (hq : q ∈ frontier K) :
    K =ᶠ[𝓝 q] closure A ∨ K =ᶠ[𝓝 q] closure B := by
  have hdA : Disjoint A (frontier K) := disjoint_left.mpr fun z hz hf =>
    (fq z (hAU hz)).mp hf (Or.inl hz)
  have hdB : Disjoint B (frontier K) := disjoint_left.mpr fun z hz hf =>
    (fq z (hBU hz)).mp hf (Or.inr hz)
  have hinterior : U ∩ interior K ⊆ A ∪ B := by
    intro z hz
    by_contra hn
    exact ((fq z hz.1).mpr hn).2 hz.2
  rcases kRv hA hK hdA with ha | ha
  · rcases kRv hB hK hdB with hb | hb
    · have hUK : U ⊆ K := by
        intro z hz
        by_cases hf : z ∈ frontier K
        · exact hK.closure_eq ▸ hf.1
        · have hs : z ∈ A ∪ B := by
            by_contra hn
            exact hf ((fq z hz).mpr hn)
          exact interior_subset (hs.elim (fun h => ha h) (fun h => hb h))
      exact False.elim (hq.2 (hU.subset_interior_iff.mpr hUK hqU))
    · apply Or.inl
      apply n59 hK l7 hU
        (fun _ h => interior_subset (ha h)) _ hqU
      intro z hz
      exact (hinterior hz).resolve_right (fun h => hb h (interior_subset hz.2))
  · rcases kRv hB hK hdB with hb | hb
    · apply Or.inr
      apply n59 hK l7 hU
        (fun _ h => interior_subset (hb h)) _ hqU
      intro z hz
      exact (hinterior hz).resolve_left (fun h => ha h (interior_subset hz.2))
    · have hempty : U ∩ interior K ⊆ (∅ : Set X) := by
        intro z hz
        exact False.elim ((hinterior hz).elim
          (fun h => ha h (interior_subset hz.2)) (fun h => hb h (interior_subset hz.2)))
      have hqK : q ∈ K := hK.closure_eq ▸ hq.1
      have bH5 : q ∈ closure (∅ : Set X) :=
        closure_mono hempty (hU.inter_closure ⟨hqU, l7.symm ▸ hqK⟩)
      simp only [closure_empty, mem_empty_iff_false] at bH5
theorem n51
    (c : AffineBasis (Fin 3) ℝ Plane) {K : Set Plane}
    (hK : IsClosed K) (l7 : closure (interior K) = K)
    (hq : c 0 ∈ frontier K)
    (cW : frontier K =ᶠ[𝓝 (c 0)]
      {z | (c.coord 1 z = 0 ∧ 0 ≤ c.coord 2 z) ∨
        (0 ≤ c.coord 1 z ∧ c.coord 2 z = 0)}) :
    (K =ᶠ[𝓝 (c 0)] {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) ∨
      (K =ᶠ[𝓝 (c 0)] {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) := by
  obtain ⟨r, hr, agg⟩ := n5z c cW
  let A := c8u c r ∩ {z | 0 < c.coord 1 z ∧ 0 < c.coord 2 z}
  let B := c8u c r ∩ {z | c.coord 1 z < 0 ∨ c.coord 2 z < 0}
  have fq : ∀ z ∈ c8u c r,
      z ∈ frontier K ↔ z ∉ A ∪ B := by
    intro z hz
    change frontier K z ↔ _
    rw [propext_iff.mp (agg hz)]
    simp only [A, B, mem_ofPred_eq, mem_union, mem_inter_iff, hz, true_and,
      not_or, not_and_or, not_lt]
    constructor
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨Or.inl hx.le, hx.ge, hy⟩
      · exact ⟨Or.inr hy.le, hx, hy.ge⟩
    · rintro ⟨hx | hy, hx', hy'⟩
      · exact Or.inl ⟨le_antisymm hx hx', hy'⟩
      · exact Or.inr ⟨hx', le_antisymm hy hy'⟩
  have hA : closure A =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
    rw [← tb9 c]
    apply fGh
    filter_upwards [kRl c hr] with z hz
    exact propext (and_iff_right hz)
  have hB : closure B =ᶠ[𝓝 (c 0)]
      {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0} := by
    rw [← tca c]
    apply fGh
    filter_upwards [kRl c hr] with z hz
    exact propext (and_iff_right hz)
  rcases kRC hK l7
    (n5x c r) inter_subset_left inter_subset_left
    (tb6 c r) (tb8 c hr)
    fq (n5y c hr) hq with h | h
  · exact Or.inl (h.trans hA)
  · exact Or.inr (h.trans hB)
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qc Plane S] [Qe (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem n3y
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : 0 < z) (hzh : z ≤ (T.bands p i).faces.height t) :
    (T.bands p i).faces.carrier ∪ ((chartAt Plane (T.chart p.1.1 : S)).symm ''
      (T.refined.mesh p.1.1).tobzA.support) ∈
      𝓝 (((T.graphs p).piece i).strip ((T.chains p).atz i) (t, z)) := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  have hU : IsOpen (connectedComponentIn (acU T.decomposition.centers
    T.decomposition.radius)ᶜ p.1.1) := (d4p T.decomposition.centers
      T.decomposition.radius).isOpen_compl.connectedComponentIn
  have hqU := T.gpg p i ⟨ht.1.le, ht.2.le⟩ hz hzh
  have hc := T.taT p i ht ⟨hz.le, hzh⟩
  filter_upwards [hU.mem_nhds hqU, hc] with y hy hcy
  have hcover := T.refined.cover p.1.1 ▸ subset_closure hy
  rcases hcover with h | h
  · exact Or.inl (propext_iff.mp hcy |>.mp h)
  · exact Or.inr h
set_option maxHeartbeats 800000 in
theorem jlr
    (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {q : S} (hq : q ∈ interior ((T.bands p i).faces.carrier ∪
      (chartAt Plane (T.chart p.1.1 : S)).symm ''
        (T.refined.mesh p.1.1).tobzA.support)) :
    avo g T.refinement.coordinates T.refinement.basis q =
      (∑ a : Fin (T.bands p i).faces.interface.count × Bool,
        afF g ((T.bands p i).faces.adI a)
          (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))) q) +
      ∑ u : (T.refined.mesh p.1.1).Triangle,
        afF g (chartAt Plane (T.chart p.1.1 : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨p.1.1, u⟩))) q := by
  rw [T.cYO]
  apply fFN g T.refinement.mesh T.a7z
    T.refinement.face (T.refinement.dyk T.dyl) T.refinement.aCZ
    T.refinement.bmb
    (fun a : Fin (T.bands p i).faces.interface.count × Bool => (.inr (.inl ⟨⟨p, i⟩, a⟩) : T.Parent))
    (fun u : (T.refined.mesh p.1.1).Triangle => (.inr (.inr ⟨p.1.1, u⟩) : T.Parent))
  · intro a b h
    simpa using h
  · intro a b h
    simpa using h
  · intro a b h
    cases h
  · rwa [T.fbm p i, T.go8 p.1.1]
theorem tbZ
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j : Fin (T.bands p i).faces.interface.count) {t : ℝ}
    (ht : t ∈ Ioo ((T.bands p i).faces.cut j.castSucc) ((T.bands p i).faces.cut j.succ)) :
    (chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹'
      T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
        T.caps T.region p.1.1 =ᶠ[𝓝 ((T.bands p i).cGL t)]
      {z | (T.bands p i).aEr j z ≤ 0} := by
  let B := T.bands p i
  let C := (chartAt Plane (T.chart p.1.1 : S)).symm
  have j8 (k : Fin (B.faces.interface.count + 1)) : B.faces.cut k ∈ Icc (0 : ℝ) 1 := by
    constructor
    · simpa only [B.faces.aJ7] using B.faces.aof.monotone (Fin.zero_le k)
    · simpa only [B.faces.aId] using B.faces.aof.monotone (Fin.le_last k)
  have hti : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨((j8 j.castSucc).1.trans_lt ht.1), ht.2.trans_le (j8 j.succ).2⟩
  have hts : t ∈ Icc (0 : ℝ) 1 := ⟨hti.1.le, hti.2.le⟩
  have hs := B.ho4 hts
  have hn := T.kQT p i hti ⟨(B.faces.height_pos hts).le, le_rfl⟩
  have hb : C (B.cGL t) ∈ B.faces.carrier := by
    rw [B.eoK, B.c8o]
    exact mem_image_of_mem _ ⟨hts, (B.faces.height_pos hts).le, le_rfl⟩
  have hlocal := T.n34 p i hs hb
    (by simpa only [B.eoK] using hn.1)
    (by simpa only [B.eoK] using hn.2)
  have himage : C ⁻¹' B.faces.carrier =ᶠ[𝓝 (B.cGL t)] C.symm '' B.faces.carrier := by
    filter_upwards [C.open_source.mem_nhds hs] with z hz
    apply propext
    change C z ∈ B.faces.carrier ↔ z ∈ C.symm '' B.faces.carrier
    constructor
    · intro h
      exact ⟨C z, h, C.left_inv hz⟩
    · rintro ⟨y, hy, rfl⟩
      have hys := T.bxG p.1.1 (T.rE_regions p i hy)
      simpa only [C.right_inv hys] using hy
  exact hlocal.trans (himage.trans (B.tb0 j ht))
theorem s80
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j : Fin (T.bands p i).faces.interface.count) {t : ℝ}
    (ht : t ∈ Ioo ((T.bands p i).faces.cut j.castSucc) ((T.bands p i).faces.cut j.succ)) :
    (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 ((T.bands p i).cGL t)]
      {z | 0 ≤ (T.bands p i).aEr j z} := by
  let B := T.bands p i
  have j8 (k : Fin (B.faces.interface.count + 1)) : B.faces.cut k ∈ Icc (0 : ℝ) 1 := by
    constructor
    · simpa only [B.faces.aJ7] using B.faces.aof.monotone (Fin.zero_le k)
    · simpa only [B.faces.aId] using B.faces.aof.monotone (Fin.le_last k)
  have hts : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(j8 j.castSucc).1.trans ht.1.le, ht.2.le.trans (j8 j.succ).2⟩
  have hqU := T.gpg p i hts (B.faces.height_pos hts) le_rfl
  have hc := T.fFV p.1.1 (B.cGL t)
    (B.ho4 hts) (by rwa [B.eoK])
  have hi := dNF (T.tbZ p i j ht)
  rw [jlh _ (B.gpb j)] at hi
  filter_upwards [hc, hi] with z hcz hiz
  apply propext
  have he : z ∈ (T.refined.mesh p.1.1).tobzA.support ↔
      ¬ interior ((chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹'
        T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
          T.caps T.region p.1.1) z := propext_iff.mp hcz
  rw [hiz] at he
  exact he.trans not_lt
end PoincareMT.Topology.Surface.awe
end
end
section
open Set Function
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adjT
    (ibu : ∀ (F : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
      Qu ℝ ∞ (fun p : ℝ × ℝ => F p.1 (p.2, 0)) →
      (∀ z, Injective (fun u : ℝ => F z (u, 0))) →
      (∀ z u : ℝ, deriv (fun s => F z (s, 0)) u ≠ 0) →
      ∀ {Q : Set (ℝ × ℝ)}, Qk Q →
      (∀ z x, x ∉ Q → F z x = x) →
      (∀ z, z ≤ 1 / 3 ∨ 2 / 3 ≤ z → ∀ u : ℝ, F z (u, 0) = (u, 0)) →
      ∃ G : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
        Qu ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
        (∃ S : Set (ℝ × ℝ), Qk S ∧ ∀ z x, x ∉ S → G z x = x) ∧
        (∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x, G z x = x) ∧
        ∀ z u : ℝ, (G z (F z (u, 0))).2 = 0) :
    kxS := by
  intro h K hK hfix
  obtain ⟨g, b, d, hb, hd, iGa, jVu, N, hN, hNi, hN0, hN1,
    ⟨Q₁, hQ₁, efa, a5W⟩, -⟩ := adjU h hK hfix
  have hgK : ∀ x, x ∉ Q₁ → g x = x := fun x hx => (a5W x hx).1
  obtain ⟨F, hF, -, -, hF0, hF1, ⟨ε, hε, aa9⟩, w8, hinj, hreg,
    ⟨Q₂, hQ₂, arE⟩, -⟩ := adjV g hQ₁ hgK hb hd iGa jVu
  have rP : ∀ z, z ≤ 1 / 3 ∨ 2 / 3 ≤ z → ∀ u : ℝ, F z (u, 0) = (u, 0) :=
    fun z hz u => aa9 z hz (u, 0) (by simpa only [abs_zero] using hε)
  obtain ⟨G, hG, ⟨S, hS, atp⟩, eFm, mJ⟩ :=
    ibu F w8 hinj hreg hQ₂ (fun z x hx => (arE z x hx).1) rP
  obtain ⟨H, hH, hHi, hH0, hH1, S', hS', auH⟩ :=
    adjW g
      (fun x hx => iGa x (lt_of_le_of_lt hx hd)) F G hF hG hQ₂ hS
      (fun z x hx => (arE z x hx).1) atp
      (fun z hz x => hF0 z (by linarith) x)
      (fun z hz x hx => hF1 z (by linarith) x hx) hε
      (fun z hz x hx => aa9 z (hz.imp (fun h => by linarith) (fun h => by linarith)) x hx)
      eFm mJ
  obtain ⟨M, hM, hMi, hM0, hM1, S'', hS'', mCP⟩ :=
    adjX h g N H hN hNi hN0 hN1 hH hHi hH0 hH1
      (hQ₁.union hS')
      (fun t x hx => efa t x (fun h' => hx (Or.inl h')))
      (fun x hx => a5W x (fun h' => hx (Or.inl h')))
      (fun z x hx => auH z x (fun h' => hx (Or.inr h')))
  exact ⟨M, hM, hMi, hM0, hM1, S'', hS'', mCP⟩
theorem adjY : kxS :=
  adjT
    adjZ
end PoincareMT.M25.abJ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQp
    {E : Type*} [DecidableEq E] {s u t : Finset E}
    (hst : s ⊆ t) (hut : u ⊆ t) (hs : s.card = 3) (hu : u.card = 3)
    (ht : t.card = 4) (hsu : s ≠ u) : (s ∩ u).card = 2 := by
  have hc := Finset.card_union_add_card_inter s u
  have hle := Finset.card_le_card (Finset.union_subset hst hut)
  have hint := Finset.card_le_card (Finset.inter_subset_left (s₂ := u) (s₁ := s))
  have hne : (s ∩ u).card ≠ 3 := by
    intro h
    have he : s ∩ u = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub : s ⊆ u := he ▸ Finset.inter_subset_right
    exact hsu (Finset.eq_of_subset_of_card_le hsub (by omega))
  omega
end PoincareMT.aY
end
