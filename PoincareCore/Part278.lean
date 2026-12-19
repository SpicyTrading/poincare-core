/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import PoincareCore.Part274
import PoincareCore.Part275
import PoincareCore.Part276
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContDiffOn
local notation:max "Qh" => IsCompact
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => IsManifold
local notation:max "Ql" => AffineBasis
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nF
private abbrev E := Qb ℝ (Fin 3)
theorem vgB (S : ℝ) :
    ∃ t : Finset (univ ×ˢ Icc (-2 * S) (2 * S) : Set e8),
      (univ ×ˢ Icc (-2 * S) (2 * S) : Set e8) ⊆
        ⋃ z ∈ t, c04 z.val.1 z.val.2 '' Metric.ball (0 : E) 1 := by
  let K : Set e8 := univ ×ˢ Icc (-2 * S) (2 * S)
  let U (z : K) : Set e8 :=
    c04 z.val.1 z.val.2 '' Metric.ball (0 : E) 1
  have hU (z : K) : IsOpen (U z) := by
    apply (c04 z.val.1 z.val.2).isOpen_image_of_subset_source
      Metric.isOpen_ball
    rw [jCO]
    exact subset_univ _
  have hcover : K ⊆ ⋃ z : K, U z := by
    intro z hz
    apply mem_iUnion.mpr
    refine ⟨⟨z, hz⟩, 0, by simp, ?_⟩
    exact vgr z.1 z.2
  exact (isCompact_univ.prod isCompact_Icc).elim_finite_subcover U hU hcover
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
private theorem dox {q r : G.Point} (h : q = r)
    {a : G.Horizontal q} {b : G.Horizontal r} (hab : a.val = b.val) : HEq a b := by
  cases h
  exact heq_of_eq (Subtype.ext hab)
private theorem gAb {q r : G.Point} (h : q = r)
    {a b : G.Horizontal q} {c d : G.Horizontal r} (ha : HEq a c) (hb : HEq b d) :
    G.e9.q8.inner q a b = G.e9.q8.inner r c d := by
  cases h
  cases ha
  cases hb
  rfl
private theorem lvH {q r : G.Point} (h : q = r)
    {a : G.Horizontal q} {b : G.Horizontal r} (ha : HEq a b) :
    aKR G q a.val = aKR G r b.val := by
  cases h
  cases ha
  rfl
private theorem vC2 {q r : G.Point} (h : q = r)
    {a b : G.Horizontal q} {c d : G.Horizontal r} (ha : HEq a c) (hb : HEq b d) :
    arB G.wC q a b = arB G.wC r c d := by
  cases h
  cases ha
  cases hb
  rfl
theorem vC3
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (hmin : ajV p)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂) (W : G.Horizontal (p.curve s)) :
    cRR G p E s W = 0 := by
  obtain ⟨b, U, lift, hU, hsU, hlift, hright, η, hη, hsupp, hsrc, hvalue⟩ :=
    vAc p hs W
  have gz1 : ∀ t ∈ tsupport η,
      (G.jN.cylinder b).tol9 (lift (p.curve t)) = p.curve t :=
    fun t ht => hright _ (hsrc t ht)
  obtain ⟨r, hr, hshift⟩ := jFw p b lift η hU hlift hη hsupp hsrc
  let P := Ioo (-r) r
  have hP : IsOpen P := isOpen_Ioo
  have hzero : (0 : ℝ) ∈ P := ⟨neg_lt_zero.mpr hr, hr⟩
  let α := fun z : ℝ × ℝ => bhw p b lift η z.2 z.1
  have hα : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α
      (Ioo τ₁ τ₂ ×ˢ P) :=
    oY4 p b lift η
      (oZM p j5 hmin) hU hlift hright hη hsrc hshift
  have lB : ∀ z ∈ Ioo τ₁ τ₂ ×ˢ P, G.e9.rW (α z) = T - z.1 := by
    intro z hz
    exact jE8 p b lift η
      (fun t ht => ((G.jN.cylinder b).asE (lift (p.curve t))).symm.trans
        (congrArg G.e9.rW (gz1 t ht))) (Ioo_subset_Icc_self hz.1) z.2
  have hbase : p.curve = fun t => α (t, 0) :=
    (funext (jE7 p b lift η gz1)).symm
  have aev : ∀ t ∈ Ioo τ₁ τ₂,
      HEq (p.zP t) (bfR α t 0) := by
    intro t ht
    apply dox (congrFun hbase t)
    exact (congrArg Subtype.val (eQK p ht)).trans
      (congrArg (fun γ : ℝ → G.Point => (aEb G γ t).val) hbase)
  let EX := eQN E hbase aev
  let J := Ioo τ₁ τ₂ ∩ p.curve ⁻¹' U
  have hJ : IsOpen J := p.a2Y.continuousOn.isOpen_inter_preimage isOpen_Ioo hU
  have hsJ : s ∈ J := ⟨hs, hsU⟩
  obtain ⟨a, c, _, ii0, dCv⟩ := exists_Icc_mem_subset_of_mem_nhds (hJ.mem_nhds hsJ)
  have doA := Icc_mem_nhds_iff.mp ii0
  obtain ⟨d, apV, hdensity⟩ := vC4
    p b lift η (lift (p.curve s)).2 j5 hmin hU hlift hright hJ inter_subset_left
      (fun _ ht => ht.2) (doA.1.trans doA.2) dCv doA hη
  have boN : HasDerivAt
      (fun t => 2 * Real.sqrt t * G.e9.q8.inner (α (t, 0))
        (bfR α t 0) (bq3 α t 0)) d s := by
    apply apV.congr_of_eventuallyEq
    filter_upwards [hJ.mem_nhds hsJ] with t ht
    exact oY6 p b lift η (lift (p.curve s)).2
      hU hlift hright hsrc ht.1 ht.2
  change HasDerivAt
    (fun v => aD5 G (fun t => α (t, v)) (fun t => bfR α t v) s)
    d 0 at hdensity
  have atM := vC5 v8 j5 isOpen_Ioo hP hα lB hs hzero
    (p.akW.trans_lt hs.1) EX boN hdensity
  have hpoint : α (s, 0) = p.curve s := (congrFun hbase s).symm
  have hX := (aev s hs).symm
  have hDX := (iiL E hbase aev s).symm
  have kYr : (bq3 α s 0).val = W.val := by
    rw [oZP isOpen_Ioo hP hα lB hs hzero]
    exact (oZQ p b lift η gz1 s).trans hvalue
  have hZ := dox hpoint kYr
  rw [gAb hpoint hDX hZ, lvH hpoint hZ,
    gAb hpoint hX hZ, vC2 hpoint hX hZ] at atM
  exact atM
theorem iia (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) : oYe G := by
  intro T τ₁ τ₂ x y p hmin
  obtain ⟨E⟩ := vC1 p j5 hmin
  exact ⟨E, fun s hs W => vC3 v8 j5 hmin E hs W⟩
end PoincareMT.k6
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
theorem pYL
    {F : uO.{u}} (G : boH F)
    (j5 : aaM.{u} 3)
    {C : l5.{u}} [CompactSpace C.carrier]
    {origin scale top : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    (aar : (ap5 origin scale e.iO J).domain = Ioo origin top)
    (aMI : RiemannianMetric 3 C.carrier) {mu A h : ℝ}
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (oT : top - origin ≤ h ^ 2)
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (z : U)
      (v : TangentSpace (𝓡 3) z.val),
      scale * (mu * aMI.inner z.val v v) ≤ e.abL s hs z.val v v)
    (center : C.carrier) (hsource : (U : Set C.carrier) = aMI.ball center (A * h))
    {T tau a b : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T 0 tau x y)
    (ha : 0 < a) (hab : a < b) (a8a : b ≤ tau)
    (hout : p.curve a ∉ range (ato G.realization e))
    (z : (G.realization.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (j6 : p.curve b = ato G.realization e z)
    (hinner : z.2.val ∈ aMI.ball center (A * h / 2)) :
    ∃ c ∈ Ico a b,
      p.curve c ∉ range (ato G.realization e) ∧
      MapsTo p.curve (Ioc c b) (range (ato G.realization e)) ∧
      MapsTo p.curve (Icc c b) (closure (range (ato G.realization e))) ∧
      (mu * A ^ 2 / 4 ≤ ∫ t in c..b, bwk p t ∨
        G.realization.e9.rW (p.curve c) = top) := by
  let : Qi (ModelProd (EuclideanHalfSpace 1) (Qb ℝ (Fin 3)))
      F.point := G.realization.e9.chartedSpace
  have hopen : IsOpen (ap5 origin scale e.iO J).domain := by
    rw [aar]
    exact isOpen_Ioo
  have yjU := (yjm G.realization e hI hopen).isOpen_range
  have cS2 : Qj p.curve (Icc a b) :=
    p.bqM.mono (Icc_subset_Icc ha.le a8a)
  obtain ⟨c, hc, cJf, lU, hclosure⟩ :=
    yjs hab cS2 yjU hout ⟨z, j6.symm⟩
  have l9m : closure (range (ato G.realization e)) ⊆
      G.realization.e9.rW ⁻¹' Icc origin top := by
    apply closure_minimal _
      (isClosed_Icc.preimage G.realization.e9.bdJ.continuous)
    rintro v ⟨w, rfl⟩
    change G.realization.e9.rW (ato G.realization e w) ∈
      Icc origin top
    rw [ecJ]
    exact Ioo_subset_Icc_self (aar ▸ w.1.property)
  have pYQ := l9m (hclosure ⟨le_rfl, hc.2.le⟩)
  have afl9 : G.toacL.e9.rW (p.curve c) ≤ top := pYQ.2
  have l9h : origin < G.realization.e9.rW (p.curve b) := by
    rw [j6, ecJ]
    exact (show z.1.val ∈ Ioo origin top from aar ▸ z.1.property).1
  have iA5 := p.ay6 c ⟨ha.le.trans hc.1, hc.2.le.trans a8a⟩
  have foQ := p.ay6 b ⟨ha.le.trans hab.le, a8a⟩
  have yjV : origin < G.realization.e9.rW (p.curve c) := by
    change G.toacL.e9.rW (p.curve c) = T - c at iA5
    change G.toacL.e9.rW (p.curve b) = T - b at foQ
    change origin < G.toacL.e9.rW (p.curve b) at l9h
    change origin < G.toacL.e9.rW (p.curve c)
    linarith [hc.2]
  refine ⟨c, hc, cJf, lU, hclosure, ?_⟩
  by_cases htop : G.realization.e9.rW (p.curve c) < top
  · left
    have yjW : G.realization.e9.rW (p.curve c) ∈
        (ap5 origin scale e.iO J).domain := by
      rw [aar]
      exact ⟨yjV, htop⟩
    have a1V : b - c ≤ h ^ 2 := by
      change origin < G.toacL.e9.rW (p.curve b) at l9h
      linarith
    exact yjn G j5 e hI aMI hmu hA hh hbound
      center hsource p (ha.trans_le hc.1) hc.2 a8a a1V
      (lU.mono_left Ioo_subset_Ioc_self) yjW cJf z j6 hinner
  · exact Or.inr (le_antisymm pYQ.2 (le_of_not_gt htop))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
noncomputable def brt (E : acB G T x)
    (Z : G.Horizontal x) (s : ℝ) : TotalSpace (Qb ℝ (Fin n)) G.Horizontal :=
  TotalSpace.mk' (Qb ℝ (Fin n)) (E := G.Horizontal)
    (E.gamma Z s) (k6.bcs G (E.gamma Z) (Icc 0 s) s)
theorem yh2 (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hZ : (Z, s) ∈ E.domain) (hs : 0 < s) :
    brt E Z s = TotalSpace.mk' (Qb ℝ (Fin n))
      (E := G.Horizontal) ((E.adZ Z s hZ hs).curve s)
      ((E.adZ Z s hZ hs).zP s) := by
  let R := E.adZ Z s hZ hs
  have hC : nU 0 (s ^ 2) = Icc 0 s := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hs.le]
  have hpoint : EqOn (E.gamma Z) R.curve (Icc 0 s) := by
    intro r hr
    exact (k6.cmx E Z hZ hs (hC ▸ hr)).symm
  have hsC : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
  have abx := k6.d9d (G := G) hpoint hsC
  rw [k6.fQr R (by rw [hC]) hsC
    (uniqueDiffOn_Icc hs s hsC)] at abx
  exact TotalSpace.ext (hpoint hsC) abx
theorem yh3 (E : acB G T x)
    {s : ℝ} (hs : 0 < s) :
    Qj (fun Z => brt E Z s) {Z | (Z, s) ∈ E.domain} := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qd (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : RiemannianBundle G.Horizontal := ⟨metric⟩
  intro Z hZ
  obtain ⟨O, hO, hZO, hsub⟩ := E.d8W (Z, s) hZ
  let U : Set (G.Horizontal x) := {W | (W, s) ∈ O}
  have hU : IsOpen U := hO.preimage (continuous_id.prodMk continuous_const)
  have hZU : Z ∈ U := hZO
  have hprefix : U ×ˢ Icc 0 s ⊆ E.domain := by
    intro z hz
    have j6 : (z.1, s) ∈ E.domain :=
      hsub ⟨hz.1, (E.cII hZ).1, (E.cII hZ).2⟩
    exact (E.bIZ z.1).out (E.bkW z.1) j6 hz.2
  have foO : Qf ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
      (gI n) ∞ (fun z : G.Horizontal x × ℝ => E.gamma z.1 z.2)
      (U ×ˢ Icc 0 s) := E.dCi.mono hprefix
  have kN : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, G.Horizontal x)))
      (gI n) ∞ (fun z : ℝ × G.Horizontal x => E.gamma z.2 z.1)
      (Icc 0 s ×ˢ U) :=
    foO.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn
      (fun _ hz => ⟨hz.2, hz.1⟩)
  have zW := k6.o0u (uniqueDiffOn_Icc hs) hU kN
  have nT : Qj (fun W => brt E W s) U :=
    zW.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hW => ⟨⟨hs.le, le_rfl⟩, hW⟩)
  exact (nT.continuousAt (hU.mem_nhds hZU)).continuousWithinAt
theorem pYq
    (E : acB G T x) {K : Set G.Point} (hK : Qh K)
    (C : ℝ) {Zk : ℕ → G.Horizontal x} {Z : G.Horizontal x}
    (hZk : Tendsto Zk atTop (𝓝 Z)) {s : ℝ} (hs : 0 < s)
    (hZ : (Z, s) ∈ E.domain) (akt : ∀ k, (Zk k, s) ∈ E.domain)
    (zW : ∀ k, (brt E (Zk k) s).proj ∈ K ∧
      G.e9.q8.inner (brt E (Zk k) s).proj
        (brt E (Zk k) s).2 (brt E (Zk k) s).2 ≤ C) :
    (brt E Z s).proj ∈ K ∧
      G.e9.q8.inner (brt E Z s).proj
        (brt E Z s).2 (brt E Z s).2 ≤ C := by
  let metric := G.e9.q8.toRiemannianMetric
  let : ∀ q, Qd (G.Horizontal q) := fun q =>
    (metric.toCore q).toNormedAddCommGroupOfTopology
      (metric.continuousAt q) (metric.isVonNBounded q)
  let : ∀ q, InnerProductSpace ℝ (G.Horizontal q) := fun q =>
    .ofCoreOfTopology (metric.toCore q) (metric.continuousAt q) (metric.isVonNBounded q)
  let : RiemannianBundle G.Horizontal := ⟨metric⟩
  let : IsContinuousRiemannianBundle (Qb ℝ (Fin n)) G.Horizontal :=
    ⟨⟨G.e9.q8.inner,
      G.e9.q8.toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  have hi : Continuous
      (fun z : TotalSpace (Qb ℝ (Fin n)) G.Horizontal =>
        G.e9.q8.inner z.proj z.2 z.2) :=
    Continuous.inner_bundle
      (b := fun z : TotalSpace (Qb ℝ (Fin n)) G.Horizontal => z.proj)
      (v := fun z => z.2) (w := fun z => z.2) continuous_id continuous_id
  have hclosed : IsClosed {z : TotalSpace (Qb ℝ (Fin n)) G.Horizontal |
      z.proj ∈ K ∧ G.e9.q8.inner z.proj z.2 z.2 ≤ C} :=
    (hK.isClosed.preimage (FiberBundle.continuous_proj _ _)).inter
      (isClosed_le hi continuous_const)
  have ars : Tendsto Zk atTop (𝓝[{W | (W, s) ∈ E.domain}] Z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hZk, Eventually.of_forall akt⟩
  have ht : Tendsto (fun W => brt E W s)
      (𝓝[{W | (W, s) ∈ E.domain}] Z) (𝓝 (brt E Z s)) :=
    yh3 E hs Z hZ
  exact hclosed.mem_of_tendsto (ht.comp ars)
    (Eventually.of_forall zW)
end PoincareMT.Proofs.wI
end
section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace PoincareMT.M08
export PoincareMT.acL (auF)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bdT)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (btF)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {E : Type*} [Qd E] [Qe ℝ E] [CompleteSpace E]
theorem yiw
    {f : E → E} {D : E → E →L[ℝ] E} {x₀ : E} {R : ℝ} (hR : 0 ≤ R)
    (hder : ∀ z ∈ closedBall x₀ R, HasFDerivAt f (D z) z)
    (hbound : ∀ z ∈ closedBall x₀ R, ‖D z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    SurjOn f (closedBall x₀ R) (closedBall (f x₀) (R / 2)) := by
  have akM : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ E)
      (closedBall x₀ R) (1 / 2 : ℝ≥0) := by
    intro x hx y hy
    have hd (z : E) (hz : z ∈ closedBall x₀ R) :
        HasFDerivWithinAt (fun w => f w - w)
          (D z - ContinuousLinearMap.id ℝ E) (closedBall x₀ R) z :=
      ((hder z hz).sub (hasFDerivAt_id z)).hasFDerivWithinAt
    have hh := (convex_closedBall x₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hd hbound hy hx
    have heq : (f x - x) - (f y - y) = f x - f y - (x - y) := by abel
    simpa only [heq, ContinuousLinearMap.id_apply, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat] using hh
  let inv : (ContinuousLinearMap.id ℝ E).NonlinearRightInverse := {
    toFun := id
    nnnorm := 1
    bound' := by intro y; simp
    right_inv' := by intro y; rfl
  }
  have hsurj := akM.surjOn_closedBall_of_nonlinearRightInverse inv hR Subset.rfl
  have aao : ((inv.nnnorm : ℝ)⁻¹ - (1 / 2 : ℝ≥0)) * R = R / 2 := by
    change ((1 : ℝ)⁻¹ - ((1 / 2 : ℝ≥0) : ℝ)) * R = R / 2
    norm_num
    ring
  rwa [aao] at hsurj
theorem yh6 {C : Set ℝ} {U : Set E}
    (hC : UniqueDiffOn ℝ C) (hU : IsOpen U) (alpha : E × ℝ → E)
    (aal : Qg ℝ ∞ alpha (U ×ˢ C)) {x₀ : E} (hx₀ : x₀ ∈ U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ C) (oC : ∀ x ∈ U, alpha (x, t₀) = x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[C] t₀,
      SurjOn (fun x => alpha (x, t)) U (ball x₀ r) := by
  let f : ℝ × E → E := fun z => alpha (z.2, z.1)
  have hf : Qg ℝ ∞ f (C ×ˢ U) :=
    aal.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩)
  let D := M08.auF C U f
  have hd (t : ℝ) (ht : t ∈ C) (x : E) (hx : x ∈ U) :
      HasFDerivAt (fun y => alpha (y, t)) (D (t, x)) x :=
    M08.bdT hU f hf ht hx
  have hD₀ : D (t₀, x₀) = ContinuousLinearMap.id ℝ E := by
    have heq : (fun y => alpha (y, t₀)) =ᶠ[𝓝 x₀] id := by
      filter_upwards [hU.mem_nhds hx₀] with y hy
      exact oC y hy
    have hh := (hd t₀ ht₀ x₀ hx₀).fderiv
    rw [heq.fderiv_eq, fderiv_id] at hh
    exact hh.symm
  have hc := (M08.btF hC hU f hf).continuousOn
  have iJ : {z : ℝ × E | ‖D z - ContinuousLinearMap.id ℝ E‖ < 1 / 2} ∈
      𝓝[C ×ˢ U] (t₀, x₀) := by
    have hzero : ‖D (t₀, x₀) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 := by
      rw [hD₀, sub_self, norm_zero]
      norm_num
    exact (((hc (t₀, x₀) ⟨ht₀, hx₀⟩).sub continuousWithinAt_const).norm).eventually
      (gt_mem_nhds hzero)
  rw [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx₀)] at iJ
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp iJ
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (hU.mem_nhds hx₀))
  let rho := R / 2
  have jD : 0 < rho := half_pos hR
  have hclosed : closedBall x₀ rho ⊆ B ∩ U := by
    intro z hz
    exact hball ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp [rho]; linarith))
  have hcenter : ContinuousWithinAt (fun t => alpha (x₀, t)) C t₀ :=
    (aal.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx₀, ht⟩)) t₀ ht₀
  have yix : ∀ᶠ t in 𝓝[C] t₀, dist (alpha (x₀, t)) x₀ < rho / 4 := by
    have hh := hcenter.eventually (Metric.ball_mem_nhds (alpha (x₀, t₀)) (by positivity :
      0 < rho / 4))
    simpa only [oC x₀ hx₀, mem_ball] using hh
  refine ⟨rho / 4, by positivity, ?_⟩
  filter_upwards [hA, yix, self_mem_nhdsWithin] with t ht aflW htC
  have hsurj := yiw jD.le
    (fun z hz => hd t htC z (hclosed hz).2)
    (fun z hz => (hAB ⟨ht, (hclosed hz).1⟩).le)
  intro y hy
  have hy' : y ∈ closedBall (alpha (x₀, t)) (rho / 2) := by
    apply Metric.mem_closedBall.mpr
    have adp := dist_triangle y x₀ (alpha (x₀, t))
    rw [dist_comm x₀] at adp
    have lHP := Metric.mem_ball.mp hy
    linarith
  obtain ⟨z, hz, heq⟩ := hsurj hy'
  exact ⟨z, (hclosed hz).2, heq⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x y : G.Point}
private theorem ynr {a b : G.Point} (h : a = b) (v : G.Horizontal a) :
    G.e9.q8.inner b (h ▸ v) (h ▸ v) =
      G.e9.q8.inner a v v := by
  cases h
  rfl
theorem l93 {Z : G.Horizontal x}
    (Q : aIj G T tau x y Z) :
    G.e9.q8.inner (Q.adZ.curve 0)
      (Q.adZ.zP 0) (Q.adZ.zP 0) =
        4 * G.e9.q8.inner x Z Z := by
  obtain ⟨hzero, aev⟩ := Q.bSZ
  rw [← ynr hzero, aev]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
end PoincareMT.Proofs.wI
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v w
namespace PoincareMT.M32
theorem l38 {X : Type u} {Y : Type v} {Z : Type w}
    (e : X ≃ Y) (U : Set Y) (a : X → Z) (b : Y → Z)
    (hab : ∀ x, a x = b (e x)) :
    Set.range (fun x : e ⁻¹' U => a x.1) = Set.range (fun y : U => b y.1) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨e x, x.property⟩, (hab x).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨⟨e.symm y, by simp [y.property]⟩, ?_⟩
    simpa using hab (e.symm y)
variable {M : Type u} {N : Type v}
  [Qc M] [Qi (Qb ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M] [T3Space M] [MeasurableSpace M] [BorelSpace M]
  [Qc N] [Qi (Qb ℝ (Fin 3)) N]
  [Qk (𝓡 3) ∞ N] [T3Space N] [MeasurableSpace N] [BorelSpace N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞}
  (a9k : aI5 g h e 1)
include a9k
theorem eVJ (D : aO g) (D' : aO h) (x : M) :
    D.aF x = D'.aF (e x) := by
  simpa only [div_one] using (a9k.scalar_eq D D' x).symm
theorem l31 (D : aO g) (D' : aO h)
    (U : Set N) (a : ℝ → ℝ) :
    Set.range (fun x : e ⁻¹' U => a (D.aF x.1)) =
      Set.range (fun y : U => a (D'.aF y.1)) :=
  l38 e.toEquiv U (fun x => a (D.aF x))
    (fun y => a (D'.aF y))
    (fun x => congrArg a (eVJ a9k D D' x))
theorem jV8
    (D : aO g) (D' : aO h) (U : Set N) :
    aem g D (e ⁻¹' U) = aem h D' U := by
  unfold aem
  exact congrArg sSup (l31 a9k D D' U id)
theorem jWb (x : M) (r : ℝ) : g.ball x r = e ⁻¹' h.ball (e x) r := by
  have hi : e '' g.ball x r = h.ball (e x) r := by simpa using a9k.ceW x r
  rw [← hi]
  exact (Set.preimage_image_eq _ (show Function.Injective e from e.injective)).symm
theorem pRk (U : Set N) :
    m7 g (e ⁻¹' U) = m7 h U := by
  have hr : Real.rpow 1 (((3 : ℕ) : ℝ) / 2) = 1 := Real.one_rpow _
  simpa only [hr, ENNReal.ofReal_one, one_mul,
    Set.image_preimage_eq _ (show Function.Surjective e from e.surjective)] using
    (a9k.b4V (e ⁻¹' U)).symm
theorem pRl (U : Set N) (x y : M) :
    adk g (e ⁻¹' U) x y = adk h U (e x) (e y) := by
  unfold adk
  congr 1
  ext L
  constructor
  · rintro ⟨γ, hγ, h0, h1, hU, rfl⟩
    refine ⟨e ∘ γ, (e.contMDiff.of_le (by simp)).comp_contMDiffOn hγ,
      by simp [h0], by simp [h1], ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hU ⟨s, hs, rfl⟩
    · simpa using (a9k.fFG 0 1 (by norm_num) γ hγ).symm
  · rintro ⟨γ, hγ, h0, h1, hU, rfl⟩
    have hγ' := (e.symm.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
    refine ⟨e.symm ∘ γ, hγ', by simp [h0], by simp [h1], ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      simpa using hU ⟨s, hs, rfl⟩
    · simpa [Function.comp_def] using a9k.fFG 0 1 (by norm_num) (e.symm ∘ γ) hγ'
theorem l30 (U : Set N) :
    aog g (e ⁻¹' U) = aog h U := by
  unfold aog
  congr 1
  ext L
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(⟨e x, x.property⟩, ⟨e y, y.property⟩),
      (pRl a9k U x y).symm⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    refine ⟨(⟨e.symm x, by simp [x.property]⟩,
      ⟨e.symm y, by simp [y.property]⟩), ?_⟩
    simpa using pRl a9k U (e.symm x) (e.symm y)
theorem xX6 (he : ame g h e 1)
    (D : aO g) (D' : aO h) (x : M) :
    aje g D x = aje h D' (e x) := by
  let L := e.mfderivToContinuousLinearEquiv (by simp) x
  have hL (v : TangentSpace (𝓡 3) x) : L v = mfderiv (𝓡 3) (𝓡 3) e x v := rfl
  have hscalar : D'.aF ∘ e = D.aF := by
    funext y
    exact (eVJ a9k D D' y).symm
  have hd (v : TangentSpace (𝓡 3) x) :
      mvfderiv (𝓡 3) D'.aF (e x) (L v) =
        mvfderiv (𝓡 3) D.aF x v := by
    rw [hL, ← mvfderiv_comp_apply x
      (D'.atH.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _), hscalar]
  unfold aje
  congr 1
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨⟨L v, ?_⟩, congrArg abs (hd v)⟩
    rw [hL, he, one_mul]
    exact v.property
  · rintro ⟨v, rfl⟩
    have hv : g.inner x (L.symm v.1) (L.symm v.1) = 1 := by
      have hi := he x (L.symm v.1) (L.symm v.1)
      change h.inner (e x) (L (L.symm v.1)) (L (L.symm v.1)) = _ at hi
      simpa only [L.apply_symm_apply, one_mul, v.property] using hi.symm
    refine ⟨⟨L.symm v.1, hv⟩, ?_⟩
    simpa only [L.apply_symm_apply] using congrArg abs (hd (L.symm v.1)).symm
theorem xX7 (he : ame g h e 1)
    (D : aO g) (D' : aO h) (x : M) :
    D.laplacian D.aF x + 2 * D.z6 x =
      D'.laplacian D'.aF (e x) + 2 * D'.z6 (e x) := by
  have hs : D'.aF ∘ e = D.aF := by
    funext y
    exact (eVJ a9k D D' y).symm
  have hinv (y : M) : (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible :=
    ⟨(e.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv
      (x := y) (mem_univ y), rfl⟩
  have hm (y : M) (v w : TangentSpace (𝓡 3) y) :
      g.inner y v w = h.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w) := by
    simpa only [one_mul] using (he y v w).symm
  have ab7 := D.b89 D' (e.contMDiff x)
    (Eventually.of_forall hinv) (Eventually.of_forall hm)
    (D'.atH (e x))
  rw [hs] at ab7
  have awc := k6.eQn D D' isOpen_univ
    e.contMDiff.contMDiffOn (fun y _ => hm y) (mem_univ x)
  rw [ab7, awc]
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt Poincare.Analysis.Calculus
variable {g : RiemannianMetric 3 cZ}
noncomputable def ewt (e : ahQ g)
    {J : Set ℝ} (F : bY 3 cZ J) (j : ℕ) (t : ℝ)
    (q : aZ) (p : n6) :
    n6 →L[ℝ] n6 →L[ℝ] ℝ :=
  (F.metric t).aiY
      (amH e j ∘ btS e q) p -
    ewu t p
theorem pvc (e : ahQ g)
    {J : Set ℝ} (F : bY 3 cZ J) (j : ℕ) (t : ℝ)
    (q : aZ) {p : n6} (hp : 2 < p.2) :
    ewt e F j t q p =
      (cBU e F j t (btS e q p)).bilinearComp
        (fderiv ℝ (btS e q) p)
        (fderiv ℝ (btS e q) p) := by
  have hp0 : 0 < p.2 := lt_trans (by norm_num : (0 : ℝ) < 2) hp
  have hj : 0 < p.2 + (j : ℝ) := add_pos_of_pos_of_nonneg hp0 (Nat.cast_nonneg j)
  have hf := (pvd e q hp0).mdifferentiableAt (by simp)
  have hτ₀ := flZ e (j : ℝ)
    (z := ((chartAt (Qb ℝ (Fin 2)) q).symm p.1, p.2)) hp0 hj
  have hτ := hτ₀.mdifferentiableAt (by simp)
  have hd := mfderiv_comp p hτ hf
  have hm (v w : n6) :=
    wVf e t q hp v w
  have heq (v w : n6) :
      ewt e F j t q p v w =
        cBU e F j t (btS e q p)
          (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p v)
          (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p w) := by
    simp only [ewt, sub_apply,
      RiemannianMetric.cGz]
    rw [hd]
    change _ = (F.metric t).c7 (amH e j)
        (btS e q p)
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p v)
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p w) -
      bJt e t (btS e q p)
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p v)
        (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p w)
    exact congrArg (fun z => (F.metric t).c7 (amH e j)
      (btS e q p)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p v)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (btS e q) p w) - z)
      (hm v w).symm
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have h := heq v w
  simp only [mfderiv_eq_fderiv] at h
  convert! h using 1
theorem wVg (e : ahQ g)
    {J : Set ℝ} (F : bY 3 cZ J) (j : ℕ) (t : ℝ)
    (q : aZ) {p : n6} (hp : 2 < p.2) (m : ℕ) :
    iteratedFDeriv ℝ m (ewt e F j t q) p =
      iteratedFDeriv ℝ m (fun y =>
        (cBU e F j t (btS e q y)).bilinearComp
          (fderiv ℝ (btS e q) y)
          (fderiv ℝ (btS e q) y)) p := by
  have heq : ewt e F j t q =ᶠ[𝓝 p] fun y =>
      (cBU e F j t (btS e q y)).bilinearComp
        (fderiv ℝ (btS e q) y) (fderiv ℝ (btS e q) y) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with y hy
    exact pvc e F j t q hy
  exact (heq.iteratedFDeriv ℝ m).self_of_nhds
theorem pve
    (P : kD.{0}) {g0 : k5}
    (E0 : aHV g0) (F : ao0 g0)
    (e : ahQ g0.metric)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qb ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] Qb ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] Qb ℝ (Fin dS)) (p₀ : aoG e)
    {T : ℝ} (hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc 0 T, ∀ q : aZ,
      ∀ r ∈ Icc (17 / 5 : ℝ) (23 / 5),
        ‖iteratedFDeriv ℝ m (ewt e F.flow (k + 1) t q) (0, r)‖ <
          ε := by
  classical
  choose D hDb using fun j : Fin (m + 2) => wVh e j
  let D₀ : ℝ := 1 + ∑ j : Fin (m + 2), max (D j) 0
  have hD₀ : 1 ≤ D₀ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have wVi (j : ℕ) (hj : j ≤ m + 1) (q : aZ) (r : ℝ)
      (hr : r ∈ Icc (17 / 5 : ℝ) (23 / 5)) :
      ‖iteratedFDeriv ℝ j (btS e q) (0, r)‖ ≤ D₀ := by
    let i : Fin (m + 2) := ⟨j, by omega⟩
    have hle : max (D i) 0 ≤ ∑ l : Fin (m + 2), max (D l) 0 :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    exact (hDb i q r hr).trans ((le_max_left _ _).trans (hle.trans (by dsimp [D₀]; linarith)))
  obtain ⟨C, hC, hbound⟩ := dEs
    (E := n6) (F := cZ) (G := ℝ) m hD₀
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  choose N hN using fun j : Fin (m + 1) =>
    ps4
      P E0 F e qH qA qS p₀ hT j hδ
  refine ⟨Finset.univ.sup N, ?_⟩
  intro k hk t ht q r hr
  have hx : btS e q (0, r) ∈ bo5 e (17 / 5) (23 / 5) :=
    ⟨((chartAt (Qb ℝ (Fin 2)) q).symm 0, r), ⟨mem_univ _, hr⟩, rfl⟩
  have hxU := fU5 e (by norm_num : (3 : ℝ) < 17 / 5)
    (by norm_num : (23 / 5 : ℝ) < 5) hx
  have hf : ContDiffAt ℝ ∞ (btS e q) (0, r) :=
    contMDiffAt_iff_contDiffAt.mp (pvd e q
      (by change 0 < r; linarith [hr.1]))
  have hB := (pvf e F.flow (k + 1) t).contDiffAt
    ((aj6 e).mem_nhds hxU)
  have hb := hbound (btS e q)
    (cBU e F.flow (k + 1) t) (0, r) hf hB
    (fun j hj => wVi j hj q r hr) δ hδ.le (fun j hj => ?_)
  · rw [wVg e F.flow (k + 1) t q
      (by change 2 < r; linarith [hr.1]) m]
    calc
      _ ≤ C * δ := hb
      _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one C) hδ
      _ = ε := by dsimp [δ]; field_simp
  · let i : Fin (m + 1) := ⟨j, by omega⟩
    exact (hN i k ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hk) t ht _ hx).le
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wNX
    (P : kD.{0}) {g0 : k5}
    (E0 : aHV g0) (F : ao0 g0)
    (e : ahQ g0.metric) (hL : F.lifetime < 1) :
    ∃ a H : ℝ, 0 < a ∧ ∀ T ∈ Ioo 0 F.lifetime,
      ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc 0 T,
        ∀ x ∈ bo5 e (17 / 5) (23 / 5),
          (∀ j ≤ 2, ‖iteratedFDeriv ℝ j ((F.flow.metric t).c7
            (amH e (k + 1 : ℕ))) x‖ ≤ H) ∧
          (∀ v : cZ, a * ‖v‖ ^ 2 ≤
            (F.flow.metric t).c7
              (amH e (k + 1 : ℕ)) x v v) := by
  classical
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let qH : FH 3 ≃L[ℝ] Qb ℝ (Fin (Module.finrank ℝ (FH 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let qA : FA 3 ≃L[ℝ] Qb ℝ (Fin (Module.finrank ℝ (FA 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let qS : FS 3 ≃L[ℝ] Qb ℝ (Fin (Module.finrank ℝ (FS 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let p : aoG e := Classical.choice inferInstance
  have hcompact : Qh (bo5 e (17 / 5) (23 / 5)) :=
    dT9 e (by norm_num)
  have hsubset : bo5 e (17 / 5) (23 / 5) ⊆ aoG e :=
    fU5 e (by norm_num) (by norm_num)
  obtain ⟨a, M, ha, _hM, oq⟩ := lNz e hL hcompact 2
  let d : ℝ := min 1 (a / 2)
  have hd : 0 < d := lt_min zero_lt_one (half_pos ha)
  refine ⟨a / 2, M + 1, half_pos ha, ?_⟩
  intro T hT
  have hT' : T ∈ Ico 0 F.lifetime ∩ Ico 0 1 :=
    ⟨⟨hT.1.le, hT.2⟩, ⟨hT.1.le, hT.2.trans hL⟩⟩
  choose N hN using fun j : Fin 3 =>
    ps4
      P E0 F e qH qA qS p hT' j.val hd
  refine ⟨∑ j, N j, ?_⟩
  intro k hk t ht x hx
  have hxU := hsubset hx
  have htL : t ∈ Icc 0 F.lifetime := ⟨ht.1, ht.2.trans hT.2.le⟩
  have htI : t ∈ Ico 0 1 := ⟨ht.1, htL.2.trans_lt hL⟩
  have hkpos : -3 < ((k + 1 : ℕ) : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (k + 1)
    linarith
  have hcA : ContDiffAt ℝ ∞ ((F.flow.metric t).c7
      (amH e (k + 1 : ℕ))) x :=
    (F.flow.metric t).aii
      (((dcW e hkpos) x hxU).contMDiffAt
        ((aj6 e).mem_nhds hxU))
  have hcB : ContDiffAt ℝ ∞ (bJt e t) x :=
    ((fVi e).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt
  have yJ (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j ((F.flow.metric t).c7
          (amH e (k + 1 : ℕ))) x -
        iteratedFDeriv ℝ j (bJt e t) x‖ < d := by
    let i : Fin 3 := ⟨j, by omega⟩
    have hi : N i ≤ k :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)).trans hk
    have hh := hN i k hi t ht x hx
    change ‖iteratedFDeriv ℝ j
      ((F.flow.metric t).c7 (amH e (k + 1 : ℕ)) -
        bJt e t) x‖ < d at hh
    rwa [iteratedFDeriv_sub_apply (hcA.of_le (by exact_mod_cast le_top))
      (hcB.of_le (by exact_mod_cast le_top))] at hh
  constructor
  · intro j hj
    have hb := (oq t htL p x hx hxU).1 j hj
    rw [lNA e t htI p j x hxU] at hb
    have he := (yJ j hj).le.trans (min_le_left 1 (a / 2))
    calc
      ‖iteratedFDeriv ℝ j ((F.flow.metric t).c7
          (amH e (k + 1 : ℕ))) x‖ ≤
          ‖iteratedFDeriv ℝ j ((F.flow.metric t).c7
              (amH e (k + 1 : ℕ))) x -
            iteratedFDeriv ℝ j (bJt e t) x‖ +
          ‖iteratedFDeriv ℝ j (bJt e t) x‖ :=
            norm_le_norm_sub_add _ _
      _ ≤ M + 1 := by linarith
  · intro v
    have hb := (oq t htL p x hx hxU).2 v
    rw [lNB e t htI p x hxU] at hb
    have he := hN ⟨0, by decide⟩ k
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
        (Finset.mem_univ ⟨0, by decide⟩)).trans hk) t ht x hx
    rw [norm_iteratedFDeriv_zero] at he
    have heval := (cBU e F.flow (k + 1) t x).le_opNorm₂ v v
    have hnorm : ‖cBU e F.flow (k + 1) t x‖ ≤ a / 2 :=
      he.le.trans (min_le_right 1 (a / 2))
    have hbound := heval.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)) (norm_nonneg v))
    simp only [cBU, Pi.sub_apply,
      sub_apply, Real.norm_eq_abs] at hbound
    have hlo := (abs_le.mp hbound).1
    nlinarith [sq_nonneg ‖v‖]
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
noncomputable local instance afbn :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbo :
    Qe ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
structure wKg {g0 : k5} {F : kW.{u}}
    {a : ℝ} {ha : a ∈ F.lG} [Nonempty (F.slice a).carrier]
    {i : Fin (F.event a ha).w6} (D : aSi g0 F a ha i)
    (R0 alpha Z K0 : ℝ) (m : ℕ) where
  chart : PartialDiffeomorph (𝓡 3) (𝓡 3) E
    (⟨D.chart.target, D.chart.open_target⟩ : Opens (F.slice a).carrier) ∞
  source_eq : chart.source = g0.metric.ball 0 R0
  map_eq : (chart : E → (⟨D.chart.target, D.chart.open_target⟩ : Opens (F.slice a).carrier)) =
    atK D.chart D.bre
  lMn : ∀ x ∈ chart.source,
    (∀ w : E, alpha * ‖w‖ ^ 2 ≤ (D.ordinary.flow.metric 0).c7 chart x w w) ∧
    (∀ w : E, (D.ordinary.flow.metric 0).c7 chart x w w ≤ Z * ‖w‖ ^ 2) ∧
    ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j ((D.ordinary.flow.metric 0).c7 chart) x‖ ≤ Z
  wKh : ∀ y ∈ chart.target, ∀ j ≤ m,
    (D.ordinary.flow.connection 0).aah j y ≤ K0
  buffer : ∀ x ∈ g0.metric.ball 0 (R0 - 2),
    Qh (closure ((D.ordinary.flow.metric 0).ball (chart x) 1)) ∧
      closure ((D.ordinary.flow.metric 0).ball (chart x) 1) ⊆ chart.target
theorem wKi (g0 : k5)
    {R0 : ℝ} (hR0 : 2 < R0) (m : ℕ) :
    ∃ delta alpha Z K0 : ℝ, 0 < delta ∧ 0 < alpha ∧ 1 ≤ Z ∧ 1 ≤ K0 ∧
      ∀ (F : kW.{u}) (a : ℝ) (ha : a ∈ F.lG)
        [Nonempty (F.slice a).carrier] (i : Fin (F.event a ha).w6),
      ∀ D : aSi g0 F a ha i,
      R0 ≤ D.radius → D.eta ≤ delta → Nonempty (wKg D R0 alpha Z K0 m) := by
  let K := {x : E | g0.metric.edist 0 x ≤ ENNReal.ofReal R0}
  have hK : Qh K := M36.byJ g0 (by linarith)
  obtain ⟨delta, alpha, Z, K0, hdelta, aal, hZ, hK0, hbounds⟩ :=
    lMk.{u, u} g0 hK m
  refine ⟨delta, alpha, Z, K0, hdelta, aal, hZ, hK0, ?_⟩
  intro F a ha _ i D hR jh
  have hg0 := D.alW
  subst g0
  let W := F.n5.metric.ball 0 R0
  let V := F.n5.metric.ball 0 (R0 - 2)
  have hW : IsOpen W := by
    dsimp [W]
    rw [M36.bf2 F.n5 (by linarith : 0 < R0)]
    exact Metric.isOpen_ball
  have hVW : V ⊆ W := fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hWf : W ⊆ D.chart.source := by
    rw [D.bxG]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal hR)
  let chart := ebj (eTI D.chart D.bre) hW hWf
  let N : l5.{u} :=
    ⟨(⟨D.chart.target, D.chart.open_target⟩ : Opens (F.slice a).carrier), inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  have hWK : W ⊆ K := by
    intro x hx
    change F.n5.metric.edist 0 x ≤ ENNReal.ofReal R0
    exact hx.le
  obtain ⟨qO, kq, _⟩ := hbounds _ _ _ _ _ D.comparison jh
    N (D.ordinary.flow.metric 0) (D.ordinary.flow.connection 0) chart hWK
      (fun x hx => D.iqz (hWf hx))
  have hh := F.parameters.h_pos a (F.ao7 (F.aiI ha))
  have jg : 0 < (F.parameters.h a)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hh)
  let g := aEY (F.metric a) ((F.parameters.h a)⁻¹ ^ 2) jg
  have hg (y) (v w) : g.inner y v w =
      (F.parameters.h a)⁻¹ ^ 2 * (F.metric a).inner y v w := rfl
  have himage (r : ℝ) (hr : 0 < r) (hrR : r ≤ D.radius) :
      D.chart '' F.n5.metric.ball 0 r = g.ball ((F.event a ha).caps i).tip r :=
    lMl F a ha i hr (hrR.trans_lt D.bgR) D.comparison
      (D.image_ball r hr (hrR.trans D.bgR.le)) g hg D.chart
      (fun x _ => D.chart_eq x)
  have iq4 : chart.target = Subtype.val ⁻¹' (D.chart '' W) :=
    lLL D.chart D.bre hWf
  have d7 (y : (⟨D.chart.target, D.chart.open_target⟩ : Opens (F.slice a).carrier)) (w) :
      g.inner y.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val y w)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val y w) ≤ (D.ordinary.flow.metric 0).inner y w w := by
    rw [D.ordinary.jOC ⟨le_rfl, D.ayl⟩
      D.cC9_subset D.cSV, hg]
  refine ⟨⟨chart, rfl, rfl, qO, kq, ?_⟩⟩
  intro y hy
  have hval : (chart y).1 = D.chart y :=
    cBQ D.chart D.bre (hWf (hVW hy))
  have hinner : D.chart y ∈ g.ball ((F.event a ha).caps i).tip (R0 - 2) := by
    rw [← himage (R0 - 2) (by linarith) (by linarith)]
    exact mem_image_of_mem D.chart hy
  have lU : closure (g.ball (chart y).1 1) ⊆ D.chart '' W := by
    rw [hval, himage R0 (by linarith) hR]
    exact g.gE9 (by linarith) zero_le_one (by linarith) hinner
  have hcompact : Qh (closure (g.ball (chart y).1 1)) :=
    (F.aLV a (F.aiI ha)).of_isClosed_subset
      isClosed_closure (subset_univ _)
  refine ⟨lMm _ g (D.ordinary.flow.metric 0) d7
    (chart y) 1 hcompact
      (lU.trans (by rintro _ ⟨z, hz, rfl⟩; exact D.chart.map_source (hWf hz))), ?_⟩
  rw [iq4]
  exact (jOD _ g (D.ordinary.flow.metric 0) d7
    (chart y) 1).trans (preimage_mono lU)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afap :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaq :
    Qe ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afar :
    Qd (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afas :
    Qe ℝ (afh 3) := Prod.normedSpace
namespace aSi
variable {g0 : k5} {F : kW.{u}} {a : ℝ}
  {ha : a ∈ F.lG} [Nonempty (F.slice a).carrier]
  {i : Fin (F.event a ha).w6}
theorem wJg (D : aSi g0 F a ha i)
    (t : ℝ) {x : E} (hx : x ∈ D.chart.source) :
    (D.ordinary.flow.connection t).aF (atK D.chart D.bre x) =
      aFc (aax (fun y => D.coefficients (t, y)) x) := by
  symm
  exact fUN
    (D.ordinary.flow.metric t) (D.ordinary.flow.connection t) D.chart.open_source
    (ebk D.chart D.bre)
    (fun _ hy => D.jOu hy) hx
theorem wFF (D : aSi g0 F a ha i)
    (t : ℝ) {M : ℝ}
    (hbound : ∀ x ∈ D.chart.source,
      aFc (aax (fun y => D.coefficients (t, y)) x) ≤ M) :
    ∀ y, (D.ordinary.flow.connection t).aF y ≤ M := by
  intro y
  have hx := D.chart.map_target y.2
  have h := (D.wJg t hx).trans_le (hbound _ hx)
  have heq : atK D.chart D.bre (D.chart.invFun y.1) = y := by
    apply Subtype.ext
    exact (cBQ D.chart D.bre hx).trans (D.chart.right_inv y.2)
  change (D.ordinary.flow.connection t).aF
    (atK D.chart D.bre (D.chart.invFun y.1)) ≤ M at h
  simpa only [heq] using h
end aSi
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
structure c2w (g0 : k5)
    (F : kW.{u}) (a : ℝ) (ha : a ∈ F.lG)
    [Nonempty (F.slice a).carrier] (i : Fin (F.event a ha).w6) (B : ℝ)
    extends aSi g0 F a ha i where
  target_eq : chart.target = region
  iqr : region =
    (F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * radius)
  cSU : lifetime ≤ B
  maximal : ∀ d : ℝ, lifetime < d → d ≤ B →
    ¬ ∃ e : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2)
      (Ico 0 d) region, ∀ hs x, x ∈ region → HEq (e.forward 0 hs x) x
namespace c2w
variable {g0 : k5} {F : kW.{u}} {a B : ℝ}
  {ha : a ∈ F.lG} [Nonempty (F.slice a).carrier]
  {i : Fin (F.event a ha).w6}
theorem aKS (D : c2w g0 F a ha i B) : IsOpen D.region :=
  D.target_eq ▸ D.chart.open_target
theorem pou (D : c2w g0 F a ha i B) : D.region.Nonempty := by
  rw [← D.target_eq]
  exact ⟨D.bre.1, D.bre.2⟩
end c2w
theorem pov
    (P : aqZ.{u})
    {g0 : k5} (F : kW.{u})
    (a : ℝ) (ha : a ∈ F.lG) [Nonempty (F.slice a).carrier]
    (i : Fin (F.event a ha).w6) (hg0 : F.n5 = g0)
    (ab5 : ai7 F)
    {B R eta : ℝ} (hB : 0 < B) (hR : 0 < R) (aSS : R < eta⁻¹)
    (htime : ∀ s ∈ Ico 0 B,
      a + s / ((F.parameters.h a)⁻¹ ^ 2) ∈ F.vO)
    (Q : azy F.n5
      ((F.event a ha).ah7 i).output ((F.event a ha).ah7 i).metric
      ((F.event a ha).ah7 i).tip (((F.event a ha).vP i).b9.scale) eta)
    (ahJ : ∀ r : ℝ, 0 < r → r ≤ eta⁻¹ →
      Q.map '' F.n5.metric.ball 0 r =
        ((F.event a ha).ah7 i).metric.ball ((F.event a ha).ah7 i).tip
          (((F.event a ha).vP i).b9.scale * r)) :
    ∃ D : c2w g0 F a ha i B,
      D.radius = R ∧ D.eta = eta ∧ D.comparison.map = Q.map := by
  have hh := F.parameters.h_pos a (F.ao7 (F.aiI ha))
  have jg : 0 < (F.parameters.h a)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hh)
  obtain ⟨chart, hsource, hmap, htarget, _hconnected⟩ :=
    jNK F a ha i hR aSS Q (ahJ R hR aSS.le)
  let U := (F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R)
  have hU : IsOpen U := by
    simpa only [U, ← htarget] using chart.open_target
  obtain ⟨b0, hb0, wFw, e0, he0⟩ := pof F jg hB htime U
  obtain ⟨c, hc, hcB, e, he, _hagree, hmax⟩ :=
    wE2 e0 hb0 wFw.le he0
  have jNL : chart.target ⊆ U := htarget ▸ Subset.rfl
  obtain ⟨G⟩ := jNH P ab5 e hU hc chart jNL
  have hzero : (0 : cZ) ∈ chart.source := by
    rw [hsource, M36.bf2 F.n5 hR]
    exact Metric.mem_ball_self
      ((M36.bPU F.n5 R).mpr hR)
  let point : (⟨chart.target, chart.open_target⟩ : Opens (F.slice a).carrier) :=
    ⟨chart 0, chart.map_source hzero⟩
  let D : c2w g0 F a ha i B :=
    { alW := hg0
      radius := R
      radius_pos := hR
      eta := eta
      bgR := aSS
      lifetime := c
      ayl := hc
      comparison := Q
      image_ball := ahJ
      chart := chart
      bxG := hsource
      chart_eq := hmap
      region := U
      cylinder := e
      cC9_subset := jNL
      cSV := he
      ordinary := G
      bre := point
      target_eq := htarget
      iqr := rfl
      cSU := hcB
      maximal := hmax }
  exact ⟨D, rfl, rfl, rfl⟩
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afcr :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afcs :
    Qe ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem lMK (g0 : k5)
    {C : Set E} (hC : Qh C) :
    ∃ R : ℝ, 0 < R ∧ C ⊆ g0.metric.ball 0 R := by
  obtain ⟨delta, hdelta, hdomain⟩ := flw g0 hC 0
  exact ⟨delta⁻¹, inv_pos.mpr hdelta, (hdomain delta hdelta le_rfl).2⟩
variable {g0 : k5} {F : ℕ → kW.{u}}
  {a : ℕ → ℝ} {ha : ∀ k, a k ∈ (F k).lG}
  [∀ k, Nonempty ((F k).slice (a k)).carrier]
  {i : ∀ k, Fin ((F k).event (a k) (ha k)).w6}
theorem jOV
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop) (R : ℝ) :
    ∀ᶠ k in atTop, g0.metric.ball 0 R ⊆ (D k).chart.source := by
  filter_upwards [hR.eventually (eventually_ge_atTop R)] with k hk
  rw [(D k).source_eq]
  exact fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hk)
theorem lK1
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    {C : Set E} (hC : Qh C) :
    ∀ᶠ k in atTop, C ⊆ (D k).chart.source := by
  obtain ⟨R, _hR, hCR⟩ := lMK g0 hC
  exact (jOV D hR R).mono fun _ h => hCR.trans h
theorem wM5
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    {T : ℝ} (bcr : ∀ᶠ k in atTop, T < (D k).lifetime) (R : ℝ) :
    ∀ᶠ k in atTop, Qg ℝ ∞ (D k).coefficients
      (Ioo 0 T ×ˢ g0.metric.ball 0 R) := by
  filter_upwards [bcr, jOV D hR R] with k hk hsource
  exact (D k).dnu.mono
    (prod_mono (fun _ ht => ⟨ht.1.le, ht.2.trans hk⟩) hsource)
theorem jOW
    (P : aqZ.{u})
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {T K : ℝ} (hT : 0 < T) (hK : 0 < K)
    (bcr : ∀ᶠ k in atTop, T < (D k).lifetime)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    {R : ℝ} (aja : 0 < R) (m : ℕ) :
    ∃ alpha Z L : ℝ, 0 < alpha ∧ 1 ≤ Z ∧ 0 ≤ L ∧ ∀ᶠ k in atTop,
      ∀ x ∈ g0.metric.ball 0 R,
        (∀ t ∈ Icc (0 : ℝ) T, ∀ v : E,
          alpha * ‖v‖ ^ 2 ≤ (D k).coefficients (t, x) v v) ∧
        ∀ j ≤ m,
          (∀ t ∈ Icc (0 : ℝ) T,
            ‖iteratedFDeriv ℝ j (fun y => (D k).coefficients (t, y)) x‖ ≤ Z) ∧
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
            ‖iteratedFDeriv ℝ j (fun y => (D k).coefficients (t, y)) x -
              iteratedFDeriv ℝ j (fun y => (D k).coefficients (s, y)) x‖ ≤ L * |t - s|) := by
  obtain ⟨delta, alpha, Z, L, hdelta, aal, hZ, hL, aWf⟩ :=
    jOk P g0 m (R0 := R + 2) (by linarith) hT hK
  refine ⟨alpha, Z, L, aal, hZ, hL, ?_⟩
  filter_upwards [hR.eventually (eventually_ge_atTop (R + 2)),
    jh.eventually (gt_mem_nhds hdelta), bcr, kq] with k hkR hP4 fUS chw
  intro x hx
  have hx' : x ∈ (F k).n5.metric.ball 0 ((R + 2) - 2) := by
    simpa only [(D k).alW, add_sub_cancel_right] using hx
  exact aWf (F k) (D k).alW (a k) (ha k) (i k)
    hkR (D k).bgR (D k).ayl (D k).comparison hP4.le
    (D k).image_ball (D k).chart (D k).bxG (D k).chart_eq
    (D k).cylinder (D k).cC9_subset (D k).cSV
    (D k).ordinary (D k).bre T hT fUS le_rfl chw x hx'
theorem lL5
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    (m : ℕ) {C : Set E} (hC : Qh C) :
    TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun y => (D k).coefficients (0, y)))
      (iteratedFDeriv ℝ m g0.metric.jd) atTop C := by
  have hconv := gE2 g0
    (fun k => (((F k).event (a k) (ha k)).ah7 (i k)).output)
    (fun k => (((F k).event (a k) (ha k)).ah7 (i k)).metric)
    (fun k => (((F k).event (a k) (ha k)).ah7 (i k)).tip)
    (fun k => (((F k).event (a k) (ha k)).vP (i k)).b9.scale)
    (fun k => (D k).eta) (fun k => (D k).dEd) jh m hC
  apply hconv.congr
  filter_upwards [lK1 D hR hC] with k hk
  intro x hx
  dsimp only [aSi.dEd]
  rw [jNS (D k).alW (D k).comparison]
  exact ((D k).wM6 (hk hx) m).symm
theorem prB
    (P : aqZ.{u})
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {T K : ℝ} (hT : 0 < T) (hK : 0 < K)
    (bcr : ∀ᶠ k in atTop, T < (D k).lifetime)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    (m : ℕ) {C : Set E} (hC : Qh C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k in atTop, ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ m (fun y => (D k).coefficients (t, y)) x -
        iteratedFDeriv ℝ m (fun y => (D k).coefficients (0, y)) x‖ ≤ L * t := by
  obtain ⟨R, aja, hCR⟩ := lMK g0 hC
  obtain ⟨alpha, Z, L, _halpha, _hZ, hL, hbound⟩ :=
    jOW P D hR jh hT hK bcr kq aja m
  refine ⟨L, hL, ?_⟩
  filter_upwards [hbound] with k hk
  intro t ht x hx
  have h := ((hk x (hCR hx)).2 m le_rfl).2
    0 ⟨le_rfl, hT.le⟩ t ⟨ht.1.le, ht.2.le⟩
  simpa only [sub_zero, abs_of_pos ht.1] using h
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afbR :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbS :
    Qe ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {g0 : k5} {F : ℕ → kW.{u}}
  {a : ℕ → ℝ} {ha : ∀ k, a k ∈ (F k).lG}
  [∀ k, Nonempty ((F k).slice (a k)).carrier]
  {i : ∀ k, Fin ((F k).event (a k) (ha k)).w6}
theorem wKJ
    (P : aqZ.{u})
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {H K : ℝ} (hH : 0 < H) (hK : 0 < K)
    (bcr : ∀ k, (D k).lifetime ≤ H)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    {R : ℝ} (aja : 0 < R) (m : ℕ) :
    ∃ alpha Z L : ℝ, 0 < alpha ∧ 1 ≤ Z ∧ 0 ≤ L ∧ ∀ᶠ k in atTop,
      ∀ x ∈ g0.metric.ball 0 R,
        (∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ v : E,
          alpha * ‖v‖ ^ 2 ≤ (D k).coefficients (t, x) v v) ∧
        ∀ j ≤ m,
          (∀ t ∈ Ico (0 : ℝ) (D k).lifetime,
            ‖iteratedFDeriv ℝ j (fun y => (D k).coefficients (t, y)) x‖ ≤ Z) ∧
          (∀ s ∈ Ico (0 : ℝ) (D k).lifetime, ∀ t ∈ Ico (0 : ℝ) (D k).lifetime,
            ‖iteratedFDeriv ℝ j (fun y => (D k).coefficients (t, y)) x -
              iteratedFDeriv ℝ j (fun y => (D k).coefficients (s, y)) x‖ ≤ L * |t - s|) := by
  obtain ⟨delta, alpha, Z, L, hdelta, aal, hZ, hL, aWf⟩ :=
    jOk P g0 m (R0 := R + 2) (by linarith) hH hK
  refine ⟨alpha, Z, L, aal, hZ, hL, ?_⟩
  filter_upwards [hR.eventually (eventually_ge_atTop (R + 2)),
    jh.eventually (gt_mem_nhds hdelta), kq] with k hkR hP4 chw
  intro x hx
  have hx' : x ∈ (F k).n5.metric.ball 0 ((R + 2) - 2) := by
    simpa only [(D k).alW, add_sub_cancel_right] using hx
  have hpair (s : ℝ) (hs : s ∈ Ico (0 : ℝ) (D k).lifetime)
      (t : ℝ) (ht : t ∈ Ico (0 : ℝ) (D k).lifetime) :
      (∀ v : E, alpha * ‖v‖ ^ 2 ≤ (D k).coefficients (s, x) v v) ∧
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => (D k).coefficients (s, y)) x‖ ≤ Z ∧
        ‖iteratedFDeriv ℝ j (fun y => (D k).coefficients (t, y)) x -
          iteratedFDeriv ℝ j (fun y => (D k).coefficients (s, y)) x‖ ≤ L * |t - s| := by
    let T := (max s t + (D k).lifetime) / 2
    have hmax : max s t < (D k).lifetime := max_lt hs.2 ht.2
    have cbd : 0 ≤ max s t := hs.1.trans (le_max_left _ _)
    have hT : 0 < T := by dsimp [T]; linarith only [hmax, cbd]
    have hTB : T < (D k).lifetime := by dsimp [T]; linarith only [hmax]
    have hsT : s ≤ T := by
      have hsm : s ≤ max s t := le_max_left _ _
      dsimp [T]
      linarith only [hmax, hsm]
    have htT : t ≤ T := by
      have htm : t ≤ max s t := le_max_right _ _
      dsimp [T]
      linarith only [hmax, htm]
    have h := aWf (F k) (D k).alW (a k) (ha k) (i k)
      hkR (D k).bgR (D k).ayl (D k).comparison hP4.le
      (D k).image_ball (D k).chart (D k).bxG (D k).chart_eq
      (D k).cylinder (D k).cC9_subset (D k).cSV
      (D k).ordinary (D k).bre T hT hTB (hTB.le.trans (bcr k))
      (fun q hq y => chw q ⟨hq.1, hq.2.trans_lt hTB⟩ y) x hx'
    exact ⟨h.1 s ⟨hs.1, hsT⟩, fun j hj =>
      ⟨(h.2 j hj).1 s ⟨hs.1, hsT⟩, (h.2 j hj).2 s ⟨hs.1, hsT⟩ t ⟨ht.1, htT⟩⟩⟩
  exact ⟨fun s hs => (hpair s hs s hs).1, fun j hj =>
    ⟨fun s hs => ((hpair s hs s hs).2 j hj).1,
      fun s hs t ht => ((hpair s hs t ht).2 j hj).2⟩⟩
theorem wJa
    (P : aqZ.{u})
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {H K : ℝ} (hH : 0 < H) (hK : 0 < K)
    (bcr : ∀ k, (D k).lifetime ≤ H)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    (m : ℕ) {C : Set E} (hC : Qh C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k in atTop,
      ∀ s ∈ Ico (0 : ℝ) (D k).lifetime, ∀ t ∈ Ico (0 : ℝ) (D k).lifetime,
      ∀ x ∈ C,
        ‖iteratedFDeriv ℝ m (fun y => (D k).coefficients (t, y)) x -
          iteratedFDeriv ℝ m (fun y => (D k).coefficients (s, y)) x‖ ≤ L * |t - s| := by
  obtain ⟨delta, hdelta, hdomain⟩ := flw g0 hC 0
  have hsub : C ⊆ g0.metric.ball 0 delta⁻¹ := (hdomain delta hdelta le_rfl).2
  obtain ⟨alpha, Z, L, _halpha, _hZ, hL, hest⟩ :=
    wKJ P D hR jh hH hK bcr kq
      (inv_pos.mpr hdelta) m
  refine ⟨L, hL, ?_⟩
  filter_upwards [hest] with k hk
  intro s hs t ht x hx
  exact ((hk x (hsub hx)).2 m le_rfl).2 s hs t ht
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH.aSi
open aaI
local notation "E" => cZ
noncomputable local instance afbX :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbY :
    Qe ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {g0 : k5} {F : kW.{u}} {a : ℝ}
  {ha : a ∈ F.lG} [Nonempty (F.slice a).carrier]
  {i : Fin (F.event a ha).w6}
theorem wK5
    (D₁ D₂ : aSi g0 F a ha i)
    (hmap : D₁.comparison.map = D₂.comparison.map) (x : E) :
    D₁.chart x = D₂.chart x := by
  rw [D₁.chart_eq, D₂.chart_eq, hmap]
theorem wK6
    (D₁ D₂ : aSi g0 F a ha i)
    (hmap : D₁.comparison.map = D₂.comparison.map)
    {s : ℝ} (hs₁ : s ∈ Ico 0 D₁.lifetime) (hs₂ : s ∈ Ico 0 D₂.lifetime)
    {x : E} (hx₁ : x ∈ D₁.chart.source) (hx₂ : x ∈ D₂.chart.source) :
    D₁.cylinder.forward s hs₁ (D₁.chart x) =
      D₂.cylinder.forward s hs₂ (D₂.chart x) := by
  have hI : Icc 0 s ⊆ Ico 0 D₁.lifetime := fun _ ht => ⟨ht.1, ht.2.trans_lt hs₁.2⟩
  have hJ : Icc 0 s ⊆ Ico 0 D₂.lifetime := fun _ ht => ⟨ht.1, ht.2.trans_lt hs₂.2⟩
  have hy₁ : D₁.chart x ∈ D₁.region := D₁.cC9_subset (D₁.chart.map_source hx₁)
  have lC := D₁.wK5 D₂ hmap x
  have hy₂ : D₁.chart x ∈ D₂.region := by
    rw [lC]
    exact D₂.cC9_subset (D₂.chart.map_source hx₂)
  have oC : D₁.cylinder.forward 0 (hI ⟨le_rfl, hs₁.1⟩) (D₁.chart x) =
      D₂.cylinder.forward 0 (hJ ⟨le_rfl, hs₁.1⟩) (D₁.chart x) :=
    eq_of_heq ((D₁.cSV _ _ hy₁).trans (D₂.cSV _ _ hy₂).symm)
  have h := ebb D₁.cylinder D₂.cylinder hs₁.1 hI hJ
    (D₁.chart x) hy₁ hy₂ oC
  simpa only [lC] using h
theorem wK7
    (D₁ D₂ : aSi g0 F a ha i)
    (hmap : D₁.comparison.map = D₂.comparison.map)
    {s : ℝ} (hs₁ : s ∈ Ico 0 D₁.lifetime) (hs₂ : s ∈ Ico 0 D₂.lifetime)
    {x : E} (hx₁ : x ∈ D₁.chart.source) (hx₂ : x ∈ D₂.chart.source) :
    D₁.coefficients (s, x) = D₂.coefficients (s, x) := by
  have heq : D₁.cylinder.forward s hs₁ ∘ D₁.chart =ᶠ[𝓝 x]
      D₂.cylinder.forward s hs₂ ∘ D₂.chart := by
    filter_upwards [D₁.chart.open_source.mem_nhds hx₁,
      D₂.chart.open_source.mem_nhds hx₂] with y hy₁ hy₂
    exact D₁.wK6 D₂ hmap hs₁ hs₂ hy₁ hy₂
  unfold coefficients
  rw [D₁.ordinary.lLU D₁.cC9_subset D₁.bre s hs₁ hx₁,
    D₂.ordinary.lLU D₂.cC9_subset D₂.bre s hs₂ hx₂]
  congr 1
  exact fUP _ heq
theorem wFt
    (D₁ D₂ : aSi g0 F a ha i)
    (hmap : D₁.comparison.map = D₂.comparison.map)
    {s : ℝ} (hs₁ : s ∈ Ico 0 D₁.lifetime) (hs₂ : s ∈ Ico 0 D₂.lifetime)
    {x : E} (hx₁ : x ∈ D₁.chart.source) (hx₂ : x ∈ D₂.chart.source) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => D₁.coefficients (s, y)) x =
      iteratedFDeriv ℝ m (fun y => D₂.coefficients (s, y)) x := by
  have heq : (fun y => D₁.coefficients (s, y)) =ᶠ[𝓝 x]
      (fun y => D₂.coefficients (s, y)) := by
    filter_upwards [D₁.chart.open_source.mem_nhds hx₁,
      D₂.chart.open_source.mem_nhds hx₂] with y hy₁ hy₂
    exact D₁.wK7 D₂ hmap hs₁ hs₂ hy₁ hy₂
  exact (heq.iteratedFDeriv ℝ m).eq_of_nhds
end PoincareMT.rH.aSi
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae96 : Qd
    (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae97 : Qe ℝ
    (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae98 : Qd
    (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae99 : Qe ℝ
    (afh 3) := Prod.normedSpace
theorem wFH
    (P : aqZ.{u})
    {g0 : k5} (standard : agj g0)
    (constants : agd) {epsilon C r A : ℝ}
    (hepsilon : 0 < epsilon) (hC : 0 < C) (hr : 0 < r) (hA : 0 < A) :
    ∃ R0 tau : ℝ, A < R0 ∧ 2 < R0 ∧ 0 < tau ∧
      ∀ R : ℝ, R0 ≤ R → ∃ aKn : ℝ, 0 < aKn ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      F.aj5 = constants → F.parameters.epsilon = epsilon →
      F.parameters.C = C →
      ∀ (O : adG F) (setup : a76 constants)
        {start nO : ℝ},
      cbR setup F O start nO aKn →
      ∀ (a : ℝ) (ha : a ∈ F.lG) [Nonempty (F.slice a).carrier],
      F.parameters.delta a ≤ aKn → ∀ i : Fin (F.event a ha).w6,
      ∀ B c d : ℝ, 0 < c → d ≤ B →
      (∀ s ∈ Ico 0 B,
        a + s / ((F.parameters.h a)⁻¹ ^ 2) ∈ abg O ∩ Ici start) →
      apl F (abg O) r → ai7 F →
      ∀ outer : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2)
        (Ico 0 c) ((F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R)),
      (∀ hs x, x ∈ (F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R) →
        HEq (outer.forward 0 hs x) x) →
      (∀ b : ℝ, c < b → b ≤ B →
        ¬ ∃ e' : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2)
          (Ico 0 b) ((F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R)),
          ∀ hs x, x ∈ (F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R) →
            HEq (e'.forward 0 hs x) x) →
      ∀ {V : Set (F.slice a).carrier},
      V ⊆ (F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R) →
      V.Nonempty →
      ∀ inner : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2) (Ico 0 d) V,
      (∀ hs x, x ∈ V → HEq (inner.forward 0 hs x) x) → min d tau ≤ c := by
  obtain ⟨x, u, v, _hcompact, ad6⟩ :=
    jNP standard hC (theta := 0) le_rfl zero_lt_one
  have hJ := ad6 0 ⟨le_rfl, le_rfl⟩
  change aax (standard.flow.base.flow.metric 0).jd x ∈
    bk6 C u v at hJ
  rw [standard.flow.base.aPW] at hJ
  obtain ⟨length, center, N, accuracy, aHs, aby⟩ :=
    jNQ standard (theta := 0) le_rfl zero_lt_one
  let b6M := range (ah5.azv N)
  have pqd : Qh b6M :=
    isCompact_range (ah5.azv N).continuous
  obtain ⟨S, _hS, hAS, hsub⟩ := iqx g0
    (pqd.union (isCompact_singleton (x := x))) A
  let R0 := S + 3
  have hR0 : 2 < R0 := by
    have hS : 0 < S := hA.trans hAS
    dsimp [R0]
    linarith only [hS]
  have fUE : A < R0 := by dsimp [R0]; linarith
  have lU : b6M ∪ {x} ⊆ g0.metric.ball 0 (R0 - 2) := by
    intro y hy
    exact (hsub hy).trans_le (ENNReal.ofReal_le_ofReal (by dsimp [R0]; linarith))
  have hx : x ∈ g0.metric.ball 0 (R0 - 2) := lU (Or.inr (mem_singleton x))
  have pqe : b6M ⊆ g0.metric.ball 0 (R0 - 2) :=
    fun _ hy => lU (Or.inl hy)
  obtain ⟨d0, aGF, M, hd0, bSO, hM, hbound⟩ :=
    wII P g0 standard.bf0 C x u v hJ hR0 hx
  let K := 13 * max (2 * M) (Real.exp 4)
  have hK : 0 < K :=
    mul_pos (by norm_num) ((by linarith : 0 < 2 * M).trans_le (le_max_left _ _))
  obtain ⟨d1, biY, hd1, btj, htwo⟩ :=
    wIf P g0 pqd hR0 pqe
      (H := 1) zero_lt_one hK aHs
  obtain ⟨dh, hdh, ju⟩ := lK5 hepsilon hr
  let tau := min 1 (min aGF biY)
  have kB : 0 < tau := lt_min zero_lt_one (lt_min bSO btj)
  have cnl : tau ≤ 1 := min_le_left _ _
  have wIJ : tau ≤ aGF := (min_le_right _ _).trans (min_le_left _ _)
  have wIK : tau ≤ biY := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R0, tau, fUE, hR0, kB, ?_⟩
  intro R hR
  have aja : 0 < R := by linarith
  let pqf := {y : E | g0.metric.edist 0 y ≤ ENNReal.ofReal R}
  have jOp : Qh pqf := M36.byJ g0 aja.le
  obtain ⟨d2, alpha, Z, hd2, _halpha, hZ, hcoeff⟩ :=
    jNR.{u} g0 jOp 0
  have cSX : 0 < Z := zero_lt_one.trans_le hZ
  let eta := min (min d0 (min d1 d2) / 2) (1 / (2 * (R + 1)))
  have jh : 0 < eta := lt_min (half_pos (lt_min hd0 (lt_min hd1 hd2))) (by positivity)
  have lL2 : eta ≤ min d0 (min d1 d2) :=
    (min_le_left _ _).trans (half_le_self (le_of_lt (lt_min hd0 (lt_min hd1 hd2))))
  have aqQ : eta ≤ d0 := lL2.trans (min_le_left _ _)
  have a0o : eta ≤ d1 := lL2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have feG : eta ≤ d2 := lL2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have aSS : R < eta⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ jh]
    have hle : eta * (2 * (R + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * (R + 1))).mp (min_le_right _ _)
    nlinarith
  obtain ⟨dc, hdc, mK⟩ :=
    lK7.{u} g0 constants jh
  have hk : (0 : ℝ) < 1 / 4 := by norm_num
  let dr := iqy.{u} g0 (H := 1) aja hK cSX hk
  have hdr : 0 < dr := lK8.{u} g0 (H := 1) aja hK cSX hk
  refine ⟨min dc (min dh dr), lt_min hdc (lt_min hdh hdr), ?_⟩
  intro F hg0 bsQ oQ hconstant O setup start nO aSb
    a ha _ hdelta i B c d hc hdB lB ae8 ab5 outer z5 hstop
    V hVU hV inner iqY
  by_contra hnot
  have csA : c < min d tau := lt_of_not_ge hnot
  have hcd : c < d := csA.trans_le (min_le_left _ _)
  have dSh : c < tau := csA.trans_le (min_le_right _ _)
  have hcB : c < B := hcd.trans_le hdB
  have jOq : c ≤ 1 := dSh.le.trans cnl
  have ha0 := F.ao7 (F.aiI ha)
  have hh := F.parameters.h_pos a ha0
  obtain ⟨cQ, ap3⟩ := ju F.parameters oQ a ha0
    (hdelta.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hq : F.parameters.h a ^ 2 * (r⁻¹ ^ 2) ≤ 1 := by
    simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow] using ap3
  obtain ⟨Q, _hlink, ahJ⟩ := mK F hg0 bsQ a ha
    (hdelta.trans (min_le_left _ _)) i
  have dEg (s : ℝ) (hs : s ∈ Ico (0 : ℝ) c)
      (y : (F.slice (a + s / ((F.parameters.h a)⁻¹ ^ 2))).carrier)
      (hy : r⁻¹ ^ 2 ≤ (F.connection (a + s / ((F.parameters.h a)⁻¹ ^ 2))).aF y) :
      ajR F (a + s / ((F.parameters.h a)⁻¹ ^ 2)) y
        F.parameters.epsilon C := by
    rw [← hconstant]
    exact ae8 _ (lB s ⟨hs.1, hs.2.trans hcB⟩).1
      (outer.afN (mem_image_of_mem _ hs)) y hy
  obtain ⟨f, bq6, ebm, aEP, G, p, dcT⟩ :=
    hbound F hg0 a ha i hR aSS hc cQ hq Q aqQ ahJ outer z5
      dEg ab5
  have kq (s : ℝ) (hs : s ∈ Ico (0 : ℝ) c) (y) :
      (G.flow.connection s).iQ y ≤ K := by
    let T := (s + c) / 2
    have hT : 0 < T := by dsimp [T]; linarith only [hs.1, hc]
    have hTc : T < c := by dsimp [T]; linarith only [hs.2]
    have hsT : s ≤ T := by dsimp [T]; linarith only [hs.2]
    exact (dcT T hT hTc (hTc.le.trans (dSh.le.trans wIJ))).2
      s ⟨hs.1, hsT⟩ y |>.2
  subst g0
  have hfQ : f.source ⊆ F.n5.metric.ball 0 eta⁻¹ := by
    rw [bq6]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal aSS.le)
  have ahL : ∀ y ∈ f.source,
      ‖(G.flow.metric 0).c7 (atK f p) y‖ ≤ Z := by
    apply wIz F a ha i hc Q outer z5 f
      (le_of_eq ebm) hfQ aEP G p
    intro y hy
    have hyR : y ∈ F.n5.metric.ball 0 R := bq6 ▸ hy
    have hyK : y ∈ pqf := by
      change F.n5.metric.edist 0 y ≤ ENNReal.ofReal R
      exact le_of_lt hyR
    simpa only [norm_iteratedFDeriv_zero] using
      ((hcoeff _ _ _ _ _ Q feG).2 y hyK).2 0 le_rfl
  have hball (z : aZ) :
      ah5.azv N z ∈ F.n5.metric.ball 0 R :=
    (pqe (mem_range_self z)).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have wIL (z : aZ) (J : afh 3)
      (hJ : ‖J - aax F.n5.metric.jd
        (ah5.azv N z)‖ ≤ accuracy) :
      (z, J) ∈ dpQ (ah5.azv N) (1 / 4) := by
    apply aby 0 ⟨le_rfl, le_rfl⟩ z J
    simpa only [anL.metric, standard.flow.base.aPW] using hJ
  have iJ (s : ℝ) (hs : s ∈ Ico (0 : ℝ) c) (_hs0 : (0 : ℝ) ≤ s)
      (z : aZ) :
      ‖aax ((G.flow.metric s).c7 (atK f p))
        (ah5.azv N z) -
        aax F.n5.metric.jd
          (ah5.azv N z)‖ ≤ accuracy := by
    let T := (s + c) / 2
    have hT : 0 < T := by dsimp [T]; linarith only [hs.1, hc]
    have hTc : T < c := by dsimp [T]; linarith only [hs.2]
    have hsT : s ≤ T := by dsimp [T]; linarith only [hs.2]
    apply htwo F rfl a ha i hR aSS hc Q a0o ahJ f bq6 aEP outer
      (le_of_eq ebm) z5 G p T hT hTc (hTc.le.trans jOq)
      (hTc.le.trans (dSh.le.trans wIK)) _ s ⟨hs.1, hsT⟩ _ (mem_range_self z)
    intro t ht y
    exact kq t ⟨ht.1, ht.2.trans_lt hTc⟩ y
  have hremove := (lLb P aja hK cSX hk ab5 O setup
    aSb ((min_le_right dc (min dh dr)).trans (min_le_right dh dr)) hh
    outer hc hcB jOq lB z5 hstop f bq6 ebm G p kq ahL
    N hball (fun z => aax F.n5.metric.jd
      (ah5.azv N z)) hc wIL iJ).2
  exact lL0 outer inner hc hcd hVU hV iqY hremove
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
def c7F {E : Type*} [Qd E] [Qe ℝ E]
    (p : Fin 2 → E) : Plane →L[ℝ] E :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (p 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (p 1)
theorem kK5 {E : Type*} [Qd E] [Qe ℝ E]
    (L : Plane →L[ℝ] E) :
    c7F (fun i => L (EuclideanSpace.single i 1)) = L := by
  ext x
  have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  change x 0 • L (EuclideanSpace.single 0 1) + x 1 • L (EuclideanSpace.single 1 1) = L x
  nth_rw 3 [hx]
  simp
theorem sJn {m : ℕ} {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hz : Tendsto r atTop (𝓝 0)) {g : Plane → Qb ℝ (Fin m)}
    (hg : AEStronglyMeasurable g volume) {x : Plane} (hc : ContinuousAt g x) :
    Tendsto (fun q : ℕ × Plane =>
      (azq (hr q.1) ⋆[lsmul ℝ ℝ, volume] g) q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  exact ContDiffBump.convolution_tendsto_right
    (φ := fun q : ℕ × Plane => bxz (hr q.1))
    (g := fun _ : ℕ × Plane => g) (hz.comp tendsto_fst)
    (Eventually.of_forall fun _ => hg) (hc.tendsto.comp tendsto_snd) tendsto_snd
theorem sJo {m : ℕ}
    {u : Plane → Qb ℝ (Fin m)}
    {p : Fin 2 → Plane → Qb ℝ (Fin m)}
    {a : Plane} {R : ℝ} (hR : 0 < R)
    (hu : MemLp u 2 (volume.restrict (Metric.ball a R)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball a R)))
    (hw : ∀ i b, aaK i (fun y => p i y b) (fun y => u y b)
      (Metric.ball a R))
    (huc : Qj u (Metric.ball a R))
    (hpc : ∀ i, Qj (p i) (Metric.ball a R))
    (x : Plane) (hx : x ∈ Metric.ball a (R / 2)) :
    HasFDerivAt u (c7F (fun i => p i x)) x := by
  let O : Set Plane := Metric.ball a R
  let U := O.indicator u
  let P : Fin 2 → Plane → Qb ℝ (Fin m) := fun i => O.indicator (p i)
  have hU : LocallyIntegrable U volume := e90 hu
  have hP (i) : LocallyIntegrable (P i) volume := e90 (hp i)
  have hsub : Metric.ball a (R / 2) ⊆ O := Metric.ball_subset_ball (by linarith)
  have hUc (y : Plane) (hy : y ∈ O) : ContinuousAt U y := by
    have he : U =ᶠ[𝓝 y] u := eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy)
      (fun z hz => indicator_of_mem hz u)
    exact (huc.continuousAt (Metric.isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq he
  have hPc (i : Fin 2) (y : Plane) (hy : y ∈ O) : ContinuousAt (P i) y := by
    have he : P i =ᶠ[𝓝 y] p i := eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy)
      (fun z hz => indicator_of_mem hz (p i))
    exact ((hpc i).continuousAt (Metric.isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq he
  let r : ℕ → ℝ := fun j => (R / 16) * (1 / 16 : ℝ) ^ j
  have hr (j : ℕ) : 0 < r j := mul_pos (by positivity) (pow_pos (by norm_num) _)
  have hr1 (j : ℕ) : r j ≤ R / 16 := by
    dsimp only [r]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num))
  have hrz : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)).const_mul (R / 16)
  let v : ℕ → Plane → Qb ℝ (Fin m) := fun j =>
    azq (hr j) ⋆[lsmul ℝ ℝ, volume] U
  let V : ℕ → Plane → Plane →L[ℝ] Qb ℝ (Fin m) := fun j y =>
    c7F (fun i => (azq (hr j) ⋆[lsmul ℝ ℝ, volume] P i) y)
  have hv (j : ℕ) : ContDiff ℝ ∞ (v j) :=
    (bOg (hr j)).contDiff_convolution_left (lsmul ℝ ℝ)
      (crc (hr j)) hU
  have hd (j : ℕ) (y : Plane) (hy : y ∈ Metric.ball a (R / 2)) :
      fderiv ℝ (v j) y = V j y := by
    have hsupport : tsupport (fun z => azq (hr j) (y - z)) ⊆ O := by
      rw [g8O (hr j) y]
      intro z hz
      have hz' := Metric.mem_closedBall.mp hz
      have hy' := Metric.mem_ball.mp hy
      exact Metric.mem_ball.mpr (by linarith [dist_triangle z y a, hr1 j])
    rw [← kK5 (fderiv ℝ (v j) y)]
    apply congrArg c7F
    funext i
    exact gmy Metric.isOpen_ball.measurableSet (hw i)
      hU (hP i) (crc (hr j)) (bOg (hr j)) y hsupport
  have hcol (i : Fin 2) := sJn hr hrz
    (hP i).aestronglyMeasurable (hPc i x (hsub hx))
  have hT (i : Fin 2) :=
    ((ContinuousLinearMap.smulRightL ℝ Plane (Qb ℝ (Fin m))
      (EuclideanSpace.proj (𝕜 := ℝ) i)).continuous.tendsto (P i x)).comp (hcol i)
  have hV : Tendsto (fun q : ℕ × Plane => V q.1 q.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (c7F (fun i => p i x))) := by
    simpa only [V, c7F, ContinuousLinearMap.smulRightL_apply_apply,
      Function.comp_apply, P, indicator_of_mem (hsub hx)] using (hT 0).add (hT 1)
  have sJp : TendstoUniformlyOnFilter V
      (fun _ => c7F (fun i => p i x)) atTop (𝓝 x) :=
    (tendsto_const_nhds.prodMk hV).mono_right (by
      rw [← nhds_prod_eq]
      exact nhds_le_uniformity _)
  apply hasFDerivAt_of_tendstoUniformlyOnFilter sJp
  · filter_upwards [tendsto_snd.eventually (Metric.isOpen_ball.mem_nhds hx)] with q hq
    rw [← hd q.1 q.2 hq]
    exact ((hv q.1).differentiable (by simp) q.2).hasFDerivAt
  · filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    have h := ContDiffBump.convolution_tendsto_right
      (φ := fun j => bxz (hr j)) (g := fun _ : ℕ => U) hrz
      (Eventually.of_forall fun _ => hU.aestronglyMeasurable)
      ((hUc y (hsub hy)).tendsto.comp tendsto_snd) (tendsto_const_nhds (x := y))
    simpa only [v, U, azq, indicator_of_mem (hsub hy)] using! h
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem sJu {m : ℕ}
    {u : Plane → Qb ℝ (Fin m)}
    {p : Fin 2 → Plane → Qb ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Metric.ball 0 2)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2)))
    (hw : ∀ i b, aaK i (fun y => p i y b) (fun y => u y b)
      (Metric.ball 0 2)) {K : ℝ} (hK : 0 ≤ K)
    (zQ : ∀ i : Fin 2, ∀ a ∈ Metric.closedBall (0 : Plane) 1,
      ∀ r ∈ Ioc (0 : ℝ) 1,
        (∫ y in Metric.ball a r, ‖p i y‖ ^ 2) ≤ K * Real.sqrt r) :
    ∃ U : Plane → Qb ℝ (Fin m),
      Qj U (Metric.closedBall 0 (1 / 2)) ∧
      U =ᵐ[volume.restrict (Metric.ball 0 (1 / 2))] u ∧
      ∀ x ∈ Metric.closedBall (0 : Plane) (1 / 2),
        ∀ y ∈ Metric.closedBall (0 : Plane) (1 / 2),
        dist (U x) (U y) ≤ (640 * Real.sqrt Real.pi * Real.sqrt K / Real.pi) *
          Real.sqrt (Real.sqrt (dist x y)) := by
  let r : ℕ → ℝ := fun j => (1 / 16 : ℝ) ^ (j + 1)
  have hr (j : ℕ) : 0 < r j := pow_pos (by norm_num) _
  have hr1 (j : ℕ) : r j ≤ 1 / 16 := by
    dsimp only [r]
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num))
  have hrs (j : ℕ) : r (j + 1) ≤ r j := by
    change (1 / 16 : ℝ) ^ ((j + 1) + 1) ≤ (1 / 16 : ℝ) ^ (j + 1)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
  have aiw (j : ℕ) : Real.sqrt (Real.sqrt (r j)) = (1 / 2 : ℝ) ^ (j + 1) := by
    have heq : r j = (((1 / 2 : ℝ) ^ (j + 1)) ^ 2) ^ 2 := by
      dsimp only [r]
      calc
        _ = ((1 / 2 : ℝ) ^ 4) ^ (j + 1) := by norm_num
        _ = _ := by simp only [← pow_mul]; congr 1; omega
    rw [heq, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (pow_nonneg (by norm_num) _)]
  have jg (j : ℕ) : Real.sqrt (Real.sqrt (r j)) / r j = (8 : ℝ) ^ (j + 1) := by
    rw [aiw]
    change (1 / 2 : ℝ) ^ (j + 1) / (1 / 16 : ℝ) ^ (j + 1) = _
    rw [← div_pow]
    norm_num
  let U0 := (Metric.ball (0 : Plane) 2).indicator u
  have hU0 : LocallyIntegrable U0 volume := e90 hu
  let v : ℕ → Plane → Qb ℝ (Fin m) := fun j =>
    azq (hr j) ⋆[lsmul ℝ ℝ, volume] U0
  let C := 64 * Real.sqrt Real.pi * Real.sqrt K / Real.pi
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hv (j : ℕ) : ContDiff ℝ ∞ (v j) :=
    (bOg (hr j)).contDiff_convolution_left (lsmul ℝ ℝ)
      (crc (hr j)) hU0
  have hd (j : ℕ) (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (3 / 4)) :
      ‖fderiv ℝ (v j) x‖ ≤ C * (8 : ℝ) ^ j := by
    have h := sJv hu hp hw hK zQ (hr j) (hr1 j) x hx
    change ‖fderiv ℝ (v j) x‖ ≤
      (8 * Real.sqrt Real.pi * Real.sqrt K / Real.pi) *
        Real.sqrt (Real.sqrt (r j)) / r j at h
    rw [mul_div_assoc, jg, pow_succ] at h
    exact h.trans_eq (by dsimp only [C]; ring)
  have hlip (j : ℕ) (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (3 / 4))
      (y : Plane) (hy : y ∈ Metric.closedBall (0 : Plane) (3 / 4)) :
      dist (v j x) (v j y) ≤ C * (8 : ℝ) ^ j * dist x y := by
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hv j).differentiable (by simp) z) (hd j) (convex_closedBall _ _) hy hx
  have hstep (j : ℕ) (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (1 / 2)) :
      dist (v j x) (v (j + 1) x) ≤ C * (1 / 2 : ℝ) ^ j := by
    have h := nTa hU0 (hr j) (hr (j + 1)) (hrs j) (hr1 j)
      (by positivity : 0 ≤ C * (8 : ℝ) ^ j)
      (by positivity : 0 ≤ C * (8 : ℝ) ^ (j + 1)) (hlip j) (hlip (j + 1)) x hx
    have hprod : (8 : ℝ) ^ j * r j = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
      dsimp only [r]
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
      ring
    have heq : (C * (8 : ℝ) ^ j + C * (8 : ℝ) ^ (j + 1)) * r j =
        (9 / 16 : ℝ) * C * (1 / 2 : ℝ) ^ j := by
      calc
        _ = 9 * C * ((8 : ℝ) ^ j * r j) := by rw [pow_succ]; ring
        _ = _ := by rw [hprod]; ring
    rw [heq] at h
    exact h.trans (by nlinarith [mul_nonneg hC (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)])
  have kF : Metric.closedBall (0 : Plane) (1 / 2) ⊆ Metric.closedBall 0 (3 / 4) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  obtain ⟨U, hlim, hcont, -, aru⟩ := sJw hC
    (fun j => (hv j).continuous.continuousOn) hstep
    (fun j x hx y hy => hlip j x (kF hx) y (kF hy))
  have bBO : Tendsto r atTop (𝓝 0) := by
    simpa only [r, pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)).mul_const (1 / 16)
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun j => bxz (hr j)) bBO
    (Eventually.of_forall fun j =>
      (show r j ≤ 2 * (r j / 2) by linarith)) hU0
  refine ⟨U, hcont, ?_, ?_⟩
  · filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x fDT hx
    have hlim' := hlim.tendsto_at (Metric.ball_subset_closedBall hx)
    change Tendsto (fun j => v j x) atTop (𝓝 (U0 x)) at fDT
    have heq := tendsto_nhds_unique hlim' fDT
    exact heq.trans (indicator_of_mem (Metric.ball_subset_ball (by norm_num) hx) u)
  · intro x hx y hy
    have hxy : dist x y ≤ 1 := by
      have hx' := Metric.mem_closedBall.mp hx
      have hy' := Metric.mem_closedBall.mp hy
      have ht := dist_triangle x (0 : Plane) y
      rw [dist_comm (0 : Plane) y] at ht
      linarith
    exact (aru x hx y hy hxy).trans_eq (by dsimp only [C]; ring)
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.aeO.aqm
variable {S : Type*} [Qc S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem n5i
    (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v) (j : Bool) :
    ∃ L : Plane →L[ℝ] Plane, Function.Injective L ∧
      L (afS B.iO 0 - afS B.iO 1) =
        -B.bOu i v ∧
      L (afS B.iO 2 - afS B.iO 1) =
        chartAt Plane v (B.akO j) - chartAt Plane v (B.akN i) := by
  let F := B.coordinates (i, j)
  let C := chartAt Plane v
  let b := afS B.iO
  let L : Plane →L[ℝ] Plane := (mfderiv (𝓡 2) (𝓡 2) C (F (b 1))).comp
    (mfderiv (𝓡 2) (𝓡 2) F (b 1))
  have hb : b 1 ∈ F.source :=
    B.aVt _ (subset_convexHull ℝ _ (mem_range_self 1))
  have htip : F (b 1) = B.akN i := B.dNK i j
  have hc : B.akN i ∈ C.source := by
    simpa only [lC, C] using B.jle i j
  have hF : F.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(B.bLd _).mdifferentiableOn (by simp),
      (B.cYR _).mdifferentiableOn (by simp)⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · exact ((mdifferentiable_chart (I := 𝓡 2) v).mfderiv_injective
      (htip.symm ▸ hc)).comp (hF.mfderiv_injective hb)
  · let D : S → (Plane →L[ℝ] Plane) := fun q => mfderiv (𝓡 2) (𝓡 2) C q
    have hpoint := congrArg D htip
    change D (F (b 1)) ((mfderiv (𝓡 2) (𝓡 2) F (b 1)) (b 0 - b 1)) = _
    rw [← bzY F b (B.bLd _)
        (B.aVt _), hpoint, B.jk8]
    simp only [bOu, cyS, map_neg, neg_neg, C, D]
    rfl
  · let D : S → (Plane →L[ℝ] Plane) := fun q => mfderiv (𝓡 2) (𝓡 2) C q
    have hpoint := congrArg D htip
    change D (F (b 1)) ((mfderiv (𝓡 2) (𝓡 2) F (b 1)) (b 2 - b 1)) = _
    rw [← bzY F b (B.bLd _)
        (B.aVt _), hpoint]
    change (mfderiv (𝓡 2) (𝓡 2) C (B.akN i)) (B.crB i j) = _
    rw [B.go6 i v lC j]
    have he := congrArg (fun M : Plane →L[ℝ] Plane =>
      M (C (B.akO j) - C (B.akN i)))
      ((mdifferentiable_chart (I := 𝓡 2) v).comp_symm_deriv (C.map_source hc))
    change D (C.symm (C (B.akN i)))
      ((mfderiv (𝓡 2) (𝓡 2) C.symm (C (B.akN i)))
        (C (B.akO j) - C (B.akN i))) = _ at he
    rw [congrArg D (C.left_inv hc)] at he
    exact he
theorem n5j
    (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v) (j : Bool) :
    ∃ L : Plane →L[ℝ] Plane, Function.Injective L ∧
      L (afS B.iO 0 - afS B.iO 2) =
        -B.bOv i v ∧
      L (afS B.iO 1 - afS B.iO 2) =
        chartAt Plane v (B.akN j) - chartAt Plane v (B.akO i) := by
  let F := B.coordinates (j, i)
  let C := chartAt Plane v
  let b := afS B.iO
  let L : Plane →L[ℝ] Plane := (mfderiv (𝓡 2) (𝓡 2) C (F (b 2))).comp
    (mfderiv (𝓡 2) (𝓡 2) F (b 2))
  have hb : b 2 ∈ F.source :=
    B.aVt _ (subset_convexHull ℝ _ (mem_range_self 2))
  have htip : F (b 2) = B.akO i := B.dNL i j
  have hc : B.akO i ∈ C.source := by
    simpa only [lC, C] using B.jlf i j
  have hF : F.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(B.bLd _).mdifferentiableOn (by simp),
      (B.cYR _).mdifferentiableOn (by simp)⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · exact ((mdifferentiable_chart (I := 𝓡 2) v).mfderiv_injective
      (htip.symm ▸ hc)).comp (hF.mfderiv_injective hb)
  · let D : S → (Plane →L[ℝ] Plane) := fun q => mfderiv (𝓡 2) (𝓡 2) C q
    have hpoint := congrArg D htip
    change D (F (b 2)) ((mfderiv (𝓡 2) (𝓡 2) F (b 2)) (b 0 - b 2)) = _
    rw [← bzY F b (B.bLd _)
        (B.aVt _), hpoint, B.jk9]
    simp only [bOv, cyT, map_neg, neg_neg, C, D]
    rfl
  · let D : S → (Plane →L[ℝ] Plane) := fun q => mfderiv (𝓡 2) (𝓡 2) C q
    have hpoint := congrArg D htip
    change D (F (b 2)) ((mfderiv (𝓡 2) (𝓡 2) F (b 2)) (b 1 - b 2)) = _
    rw [← bzY F b (B.bLd _)
        (B.aVt _), hpoint]
    change (mfderiv (𝓡 2) (𝓡 2) C (B.akO i)) (B.crC i j) = _
    rw [B.go7 i v lC j]
    have he := congrArg (fun M : Plane →L[ℝ] Plane =>
      M (C (B.akN j) - C (B.akO i)))
      ((mdifferentiable_chart (I := 𝓡 2) v).comp_symm_deriv (C.map_source hc))
    change D (C.symm (C (B.akO i)))
      ((mfderiv (𝓡 2) (𝓡 2) C.symm (C (B.akO i)))
        (C (B.akN j) - C (B.akO i))) = _ at he
    rw [congrArg D (C.left_inv hc)] at he
    exact he
theorem n4Y
    (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v)
    (c : Ql (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akN i))
    (hc1 : c 1 = chartAt Plane v (B.akO false))
    (hc2 : c 2 = chartAt Plane v (B.akO true)) :
    (c.coord 1).linear (B.bOu i v) ≠ 0 ∧
      (c.coord 2).linear (B.bOu i v) ≠ 0 := by
  obtain ⟨L₁, hL₁, hw₁, hd₁⟩ := B.n5i i v lC false
  obtain ⟨L₂, hL₂, hw₂, hd₂⟩ := B.n5i i v lC true
  constructor
  · exact n5k
      (afS B.iO) c L₂ hL₂ 1 0 2 (by decide) (by decide)
      (B.bOu i v) hw₂ (by rwa [hc0, hc2])
  · exact n5l
      (afS B.iO) c L₁ hL₁ 1 0 2 (by decide) (by decide)
      (B.bOu i v) hw₁ (by rwa [hc0, hc1])
theorem n4Z
    (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v)
    (c : Ql (Fin 3) ℝ Plane)
    (hc0 : c 0 = chartAt Plane v (B.akO i))
    (hc1 : c 1 = chartAt Plane v (B.akN false))
    (hc2 : c 2 = chartAt Plane v (B.akN true)) :
    (c.coord 1).linear (B.bOv i v) ≠ 0 ∧
      (c.coord 2).linear (B.bOv i v) ≠ 0 := by
  obtain ⟨L₁, hL₁, hw₁, hd₁⟩ := B.n5j i v lC false
  obtain ⟨L₂, hL₂, hw₂, hd₂⟩ := B.n5j i v lC true
  constructor
  · exact n5k
      (afS B.iO) c L₂ hL₂ 2 0 1 (by decide) (by decide)
      (B.bOv i v) hw₂ (by rwa [hc0, hc2])
  · exact n5l
      (afS B.iO) c L₁ hL₁ 2 0 1 (by decide) (by decide)
      (B.bOv i v) hw₁ (by rwa [hc0, hc1])
end PoincareMT.Topology.Surface.aeO.aqm
end
section
open Set Filter
open scoped Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
theorem n50 (M : vE) :
    closure (interior M.tobzA.support) = M.tobzA.support := by
  apply subset_antisymm
    (closure_minimal interior_subset M.tobzA.fbC.isClosed)
  intro z hz
  rw [M.toPlaneComplex_support] at hz
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
  have hsub : M.azs t ⊆ M.tobzA.support := by
    intro w hw
    rw [M.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨t, ht, hw⟩
  apply closure_mono (interior_mono hsub)
  rwa [M.hr8 ⟨t, ht⟩]
theorem tc7 (c : Ql (Fin 3) ℝ Plane) :
    (fun t : ℝ => c 0 + t • (c 1 - c 0)) '' Ici (0 : ℝ) =
      {z | 0 ≤ c.coord 1 z ∧ c.coord 2 z = 0} := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have he : c 0 + t • (c 1 - c 0) = AffineMap.lineMap (c 0) (c 1) t := by
      rw [AffineMap.lineMap_apply]
      change _ = t • (c 1 - c 0) + c 0
      exact add_comm _ _
    simpa [he, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] using ht
  · rintro ⟨h1, h2⟩
    refine ⟨c.coord 1 z, h1, ?_⟩
    have h := gpw c z
    simpa only [h2, zero_smul, add_zero] using h
theorem tc8 (c : Ql (Fin 3) ℝ Plane) :
    (fun t : ℝ => c 0 + t • (c 2 - c 0)) '' Ici (0 : ℝ) =
      {z | c.coord 1 z = 0 ∧ 0 ≤ c.coord 2 z} := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have he : c 0 + t • (c 2 - c 0) = AffineMap.lineMap (c 0) (c 2) t := by
      rw [AffineMap.lineMap_apply]
      change _ = t • (c 2 - c 0) + c 0
      exact add_comm _ _
    simpa [he, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] using ht
  · rintro ⟨h1, h2⟩
    refine ⟨c.coord 2 z, h2, ?_⟩
    have h := gpw c z
    simpa only [h1, zero_smul, add_zero] using h
theorem tc9
    (c : Ql (Fin 3) ℝ Plane) {K : Set Plane}
    (hK : IsClosed K) (l7 : closure (interior K) = K)
    (hq : c 0 ∈ frontier K)
    (cW : frontier K =ᶠ[𝓝 (c 0)]
      (((fun t : ℝ => c 0 + t • (c 1 - c 0)) '' Ici (0 : ℝ)) ∪
        ((fun t : ℝ => c 0 + t • (c 2 - c 0)) '' Ici (0 : ℝ)) : Set Plane)) :
    (K =ᶠ[𝓝 (c 0)] {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) ∨
      (K =ᶠ[𝓝 (c 0)] {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) := by
  apply n51 c hK l7 hq
  rw [tc7, tc8,
    union_comm] at cW
  exact cW
theorem n5b
    (M : vE) (c : Ql (Fin 3) ℝ Plane)
    (cW : frontier M.tobzA.support =ᶠ[𝓝 (c 0)]
      (((fun t : ℝ => c 0 + t • (c 1 - c 0)) '' Ici (0 : ℝ)) ∪
        ((fun t : ℝ => c 0 + t • (c 2 - c 0)) '' Ici (0 : ℝ)) : Set Plane)) :
    (M.tobzA.support =ᶠ[𝓝 (c 0)] {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) ∨
      (M.tobzA.support =ᶠ[𝓝 (c 0)] {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) := by
  apply tc9 c
    M.tobzA.fbC.isClosed (n50 M) _ cW
  apply (propext_iff.mp cW.eq_of_nhds).mpr
  exact Or.inl ⟨0, by simp, by simp⟩
theorem tda
    (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l) {K : Set Plane} {q : Plane}
    (hK : IsClosed K) (l7 : closure (interior K) = K)
    (hq : q ∈ frontier K)
    (cW : frontier K =ᶠ[𝓝 q] {z | l z = 0}) :
    (K =ᶠ[𝓝 q] {z | 0 ≤ l z}) ∨ (K =ᶠ[𝓝 q] {z | l z ≤ 0}) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp cW
  let A := Metric.ball q r ∩ {z | 0 < l z}
  let B := Metric.ball q r ∩ {z | l z < 0}
  have fq : ∀ z ∈ Metric.ball q r, z ∈ frontier K ↔ z ∉ A ∪ B := by
    intro z hz
    change frontier K z ↔ _
    rw [propext_iff.mp (hball hz)]
    simp only [A, B, mem_ofPred_eq, mem_union, mem_inter_iff, hz, true_and,
      not_or, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  have hpos : closure {z | 0 < l z} = {z | 0 ≤ l z} := by
    change closure (l ⁻¹' Ioi (0 : ℝ)) = l ⁻¹' Ici (0 : ℝ)
    rw [← (l.isOpenMap l.continuous_of_finiteDimensional hl).preimage_closure_eq_closure_preimage
      l.continuous_of_finiteDimensional, closure_Ioi]
  have hneg : closure {z | l z < 0} = {z | l z ≤ 0} := by
    change closure (l ⁻¹' Iio (0 : ℝ)) = l ⁻¹' Iic (0 : ℝ)
    rw [← (l.isOpenMap l.continuous_of_finiteDimensional hl).preimage_closure_eq_closure_preimage
      l.continuous_of_finiteDimensional, closure_Iio]
  have hA : closure A =ᶠ[𝓝 q] {z | 0 ≤ l z} := by
    rw [← hpos]
    apply fGh
    filter_upwards [Metric.ball_mem_nhds q hr] with z hz
    exact propext (and_iff_right hz)
  have hB : closure B =ᶠ[𝓝 q] {z | l z ≤ 0} := by
    rw [← hneg]
    apply fGh
    filter_upwards [Metric.ball_mem_nhds q hr] with z hz
    exact propext (and_iff_right hz)
  rcases kRC hK l7
    Metric.isOpen_ball inter_subset_left inter_subset_left
    ((convex_ball q r).inter ((convex_Ioi (0 : ℝ)).affine_preimage l)).isPreconnected
    ((convex_ball q r).inter ((convex_Iio (0 : ℝ)).affine_preimage l)).isPreconnected
    fq (Metric.mem_ball_self hr) hq with h | h
  · exact Or.inl (h.trans hA)
  · exact Or.inr (h.trans hB)
theorem s7d
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l)
    {q : Plane} (hq : l q = 0)
    (cW : frontier M.tobzA.support =ᶠ[𝓝 q] {z | l z = 0}) :
    (M.tobzA.support =ᶠ[𝓝 q] {z | 0 ≤ l z}) ∨
      (M.tobzA.support =ᶠ[𝓝 q] {z | l z ≤ 0}) := by
  exact tda l hl
    M.tobzA.fbC.isClosed (n50 M)
    ((propext_iff.mp cW.eq_of_nhds).mpr hq) cW
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace PoincareMT.Topology.Surface
variable {X Y : Type*} [Qc X] [Qc Y]
theorem s90
    (F : Qa X Y) (A : Set Y)
    (l7 : closure (interior A) = A) {q : X} (hq : q ∈ F.source) :
    closure (interior (F ⁻¹' A)) =ᶠ[𝓝 q] F ⁻¹' A := by
  have hi : interior (F ⁻¹' A) =ᶠ[𝓝 q] F ⁻¹' interior A := by
    filter_upwards [F.open_source.mem_nhds hq] with z hz
    have h := congrArg (fun K : Set X => z ∈ K) (F.preimage_interior A)
    change (z ∈ interior (F ⁻¹' A)) = (F z ∈ interior A)
    simpa only [mem_inter_iff, hz, true_and, mem_preimage] using h.symm
  have hc := fGh hi
  filter_upwards [hc, F.open_source.mem_nhds hq] with z hz hzs
  have h := congrArg (fun K : Set X => z ∈ K) (F.preimage_closure (interior A))
  simp only [mem_inter_iff, hzs, true_and, mem_preimage, l7] at h
  exact hz.trans h.symm
theorem s9Z
    {A K : Set X} {q : X}
    (l7 : closure (interior A) =ᶠ[𝓝 q] A)
    (hK : K =ᶠ[𝓝 q] (interior A)ᶜ) : A =ᶠ[𝓝 q] (interior K)ᶜ := by
  have hi := dNF hK
  rw [interior_compl] at hi
  filter_upwards [l7, hi] with z hr hz
  apply propext
  change z ∈ A ↔ ¬z ∈ interior K
  have h : z ∈ interior K ↔ ¬z ∈ closure (interior A) := propext_iff.mp hz
  rw [h, not_not]
  exact (propext_iff.mp hr).symm
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Curves
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
namespace afO.aE6.azF
variable {S : Type*} [Qc S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  {D : afO (M := S)} {e : D.ajr} {R : D.regions}
  {C : Qa Plane S} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
theorem s86 (hab : a ≤ b) :
    B.aVv false (C.symm ((D.edge e.1 e.2).map a)) ≠ 0 := by
  have hbase := G.cYV a (G.bEW (left_mem_Icc.mpr hab))
  have h := B.faces.n3z
  change (G.frame (C.symm ((D.edge e.1 e.2).map a))).2 -
    B.faces.interface.piece B.faces.agr
      (G.frame (C.symm ((D.edge e.1 e.2).map a))).1 ≠ 0
  rw [hbase]
  exact sub_ne_zero.mpr h.symm
theorem s87 (hab : a ≤ b) :
    LinearIndependent ℝ
      (![(-B.aLQ false).linear, (B.aVv false).linear] :
        Fin 2 → Module.Dual ℝ Plane) := by
  let q := C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa)
  let p := C.symm ((D.edge e.1 e.2).map a)
  have hz := B.jlu hab
  have hp := B.kQI hab
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · intro h
    have hv := B.jlv B.faces.agr
    change (B.aVv false).linear (G.frame.symm (0, 1)) = 1 at hv
    change (B.aVv false).linear = 0 at h
    rw [h, LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  · intro r he
    have he' := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (p - q)) he
    change r * (B.aVv false).linear (p - q) =
      -(B.aLQ false).linear (p - q) at he'
    have hc : (B.aLQ false).linear (p - q) = 0 := by
      change (B.aLQ false).linear (p -ᵥ q) = 0
      rw [AffineMap.linearMap_vsub, vsub_eq_sub, hp, hz.1, sub_self]
    have ht : (B.aVv false).linear (p - q) = B.aVv false p := by
      change (B.aVv false).linear (p -ᵥ q) = _
      rw [AffineMap.linearMap_vsub, vsub_eq_sub, hz.2, sub_zero]
    rw [hc, ht, neg_zero] at he'
    have hr : r = 0 := (mul_eq_zero.mp he').resolve_right
      (B.s86 hab)
    obtain ⟨z, hz⟩ := (AffineMap.linear_surjective_iff (B.aLQ false)).mpr
      (B.gpe false) 1
    have hbad := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f z) he
    change r * (B.aVv false).linear z = -(B.aLQ false).linear z at hbad
    rw [hr, zero_mul, hz] at hbad
    norm_num at hbad
theorem n3A (hab : a ≤ b) :
    ∃ c : Ql (Fin 3) ℝ Plane,
      c 0 = C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa) ∧
      c.coord 1 = -B.aLQ false ∧ c.coord 2 = B.aVv false := by
  have hz := B.jlu hab
  exact hoM _ _ _
    (by change -(B.aLQ false _) = 0; rw [hz.1, neg_zero]) hz.2
    (B.s87 hab)
theorem s88 :
    (B.aLQ true).linear
      (B.cyY (Fin.last B.faces.interface.count)) = 0 := by
  let Q := B.faces.cuts.coordinates B.faces.acq B.faces.ajT
  let η := B.faces.height 1
  let n : (ℝ × ℝ) →L[ℝ] ℝ := wb • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ub • ContinuousLinearMap.snd ℝ ℝ ℝ
  have sW : m8.symm (1, η) ∈ B.faces.rE := by
    rw [B.faces.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply] using
      (show (1 : ℝ) ∈ Icc 0 1 ∧ 0 ≤ η ∧ η ≤ B.faces.height 1 from
        ⟨by simp, (B.faces.height_pos (by simp)).le, le_rfl⟩)
  have hs := B.faces.a2C sW
  have hQs : (1, η) ∈ Q.source := by
    have hs' := hs.1.1.2
    change m8 (m8.symm (1, η)) ∈ Q.source at hs'
    simpa only [m8.apply_symm_apply] using hs'
  have hQ := ((B.faces.cuts.eoL B.faces.acq B.faces.ajT).contDiffAt
    (Q.open_source.mem_nhds hQs)).differentiableAt (by simp)
  have hη : η ∈ B.faces.cuts.right.parameter.target := by
    dsimp only [η]
    rw [B.faces.crF]
    exact B.faces.cuts.right.parameter.map_source B.faces.interface.ce2
  have he : (fun z : ℝ => n (Q (1, z))) =ᶠ[𝓝 η] fun _ => wb * G.parameter b - ub * G.lower (G.parameter b) := by
    filter_upwards [B.faces.cuts.right.parameter.open_target.mem_nhds hη] with z hz
    dsimp only [Q]
    rw [B.faces.cuts.a33, fbv, B.faces.cuts.right.eJS hz]
    change wb * (G.parameter b + B.faces.cuts.right.parameter.symm z * ub) -
      ub * (G.lower (G.parameter b) + B.faces.cuts.right.parameter.symm z * wb) = _
    ring
  have hd := n.hasFDerivAt.comp_hasDerivAt η
    (hQ.hasFDerivAt.comp_hasDerivAt η ((hasDerivAt_const η (1 : ℝ)).prodMk (hasDerivAt_id η)))
  have hz := hd.unique ((hasDerivAt_const η _).congr_of_eventuallyEq he)
  change n (fderiv ℝ Q (1, η) (0, 1)) = 0 at hz
  rw [B.eJT]
  simp only [ite_true, cyY, G.frame.apply_symm_apply, B.faces.aId,
    B.faces.interface.cGM, ← B.faces.crF]
  exact hz
theorem s89 :
    LinearIndependent ℝ
      (![(-B.aLQ true).linear, (B.aVv true).linear] :
        Fin 2 → Module.Dual ℝ Plane) := by
  have hlast : B.faces.agp.succ = Fin.last B.faces.interface.count := by
    apply Fin.ext
    dsimp [ajc.agp]
    have hn := B.faces.interface.count_pos
    omega
  have hp := B.fFY B.faces.agp
    (Fin.last B.faces.interface.count) (Or.inr hlast.symm)
  change 0 < (B.aVv true).linear
    (B.cyY (Fin.last B.faces.interface.count)) at hp
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · intro h
    change (B.aVv true).linear = 0 at h
    rw [h, LinearMap.zero_apply] at hp
    exact lt_irrefl _ hp
  · intro r he
    have h := congrArg (fun f : Plane →ₗ[ℝ] ℝ =>
      f (B.cyY (Fin.last B.faces.interface.count))) he
    change r * (B.aVv true).linear _ = -(B.aLQ true).linear _ at h
    rw [B.s88, neg_zero] at h
    have hr : r = 0 := (mul_eq_zero.mp h).resolve_right hp.ne'
    obtain ⟨z, hz⟩ := (AffineMap.linear_surjective_iff (B.aLQ true)).mpr
      (B.gpe true) 1
    have hbad := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f z) he
    change r * (B.aVv true).linear z = -(B.aLQ true).linear z at hbad
    rw [hr, zero_mul, hz] at hbad
    norm_num at hbad
theorem n3B (hab : a ≤ b) :
    ∃ c : Ql (Fin 3) ℝ Plane,
      c 0 = C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb) ∧
      c.coord 1 = -B.aLQ true ∧ c.coord 2 = B.aVv true := by
  have hz := B.n3C hab
  exact hoM _ _ _
    (by change -(B.aLQ true _) = 0; rw [hz.1, neg_zero]) hz.2
    B.s89
end afO.aE6.azF
namespace aeO.aqm
variable {S : Type*} [Qc S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  {radius : S → ℝ} {p : S} {P : aeO radius p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem n3D (s : Bool × Bool) (vertical : Bool) :
    B.bma s (B.bzZ s vertical) = 0 ∧
      (B.bma s).linear (B.bsH s vertical) = 0 := by
  have fO : B.bma s (B.aC0 s (B.scale, 0)) = 0 := by
    apply (B.ceX s).2
    rw [dkU, B.dyp s B.scale ⟨B.iO.le, le_rfl⟩]
    exact left_mem_affineSegment ℝ _ _
  have kJ : B.bma s (B.aC0 s (0, B.scale)) = 0 := by
    apply (B.ceX s).2
    rw [dkU, B.dyq s B.scale ⟨B.iO.le, le_rfl⟩]
    exact right_mem_affineSegment ℝ _ _
  cases vertical
  · refine ⟨fO, ?_⟩
    change (B.bma s).linear (B.aC0 s (0, B.scale) -ᵥ
      B.aC0 s (B.scale, 0)) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub, fO, kJ, sub_self]
  · refine ⟨kJ, ?_⟩
    change (B.bma s).linear (B.aC0 s (B.scale, 0) -ᵥ
      B.aC0 s (0, B.scale)) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub, fO, kJ, sub_self]
end aeO.aqm
namespace awe
variable {S : Type*} [Qc S] [T2Space S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem s9a (p : T.decomposition.aoB) :
    ∃ r : ℝ, r ≠ 0 ∧ (T.bands p (T.graphs p).asn).aLQ false =
      r • (T.caps (T.decomposition.afi p.1.2 false)).bma
        (T.aRS p).ab0 := by
  let B := T.bands p (T.graphs p).asn
  let E := T.aRS p
  have hc := (T.caps (T.decomposition.afi p.1.2 false)).n3D
    E.ab0 (decide (E.aZt = 1))
  rw [E.gpf, ← E.direction_eq] at hc
  have hb := B.kQI ((T.graphs p).aAR (T.graphs p).asn).le
  have hd := B.jlw false
  simp only [Prod.eta, Bool.false_eq_true, ↓reduceIte, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs p).ceY,
    (T.graphs p).aJ7, (T.chains p).first] at hb hd
  exact fFZ _ _
    ((T.caps _).ceX E.ab0).1
    (B.gpe false) E.fF0 hc.1 hb hc.2 hd
omit [T2Space S] in
theorem n3E (p : T.decomposition.aoB) :
    (chartAt Plane (T.chart p.1.1 : S)).symm
      (chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 false (T.cut p.1.2 false)) +
          T.length • (T.aRS p).direction) ∈
      connectedComponentIn (acU T.decomposition.centers
        T.decomposition.radius)ᶜ p.1.1 := by
  let B := T.bands p (T.graphs p).asn
  have h := T.gpg p (T.graphs p).asn
    (t := 0) (z := B.faces.height 0) (by simp) (B.faces.height_pos (by simp)) le_rfl
  rw [B.c8p, ((T.graphs p).piece (T.graphs p).asn).kQJ
    ((T.chains p).atz (T.graphs p).asn)
    ((T.graphs p).aAR (T.graphs p).asn).le B.ce3] at h
  simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs p).ceY,
    (T.graphs p).aJ7, (T.chains p).first,
    afO.ahk, Bool.false_eq_true, ite_false] using h
theorem s9b (p : T.decomposition.aoB)
    (hr : T.length < 1) :
    let B := T.bands p (T.graphs p).asn
    ∃ c : AffineBasis (Fin 3) ℝ Plane,
      c 0 = chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 false (T.cut p.1.2 false)) +
          T.length • (T.aRS p).direction ∧
      c.coord 1 = -B.aLQ false ∧ c.coord 2 = B.aVv false ∧
      c 0 ∈ (T.refined.mesh p.1.1).tobzA.support ∧
      (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (c 0)]
        {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  let B := T.bands p (T.graphs p).asn
  obtain ⟨c, hc0, hc1, hc2⟩ := B.n3A
    ((T.graphs p).aAR (T.graphs p).asn).le
  simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs p).ceY,
    (T.graphs p).aJ7, (T.chains p).first] at hc0
  have ad6 : (chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹'
      T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
        T.caps T.region p.1.1 =ᶠ[𝓝 (c 0)] {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0} := by
    rw [hc0]
    filter_upwards [T.s9c p hr] with z hz
    apply propext
    change (chartAt Plane (T.chart p.1.1 : S)).symm z ∈ _ ↔
      c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0
    rw [hc1, hc2]
    change _ ↔ -(B.aLQ false z) ≤ 0 ∨ B.aVv false z ≤ 0
    simpa only [neg_nonpos] using hz
  have hg := T.fFV p.1.1 (c 0)
    (hc0.symm ▸ (T.aRS p).jlx ⟨T.length_pos.le, hr.le⟩)
    (hc0.symm ▸ T.n3E p)
  have hi := dNF ad6
  have hlocal : (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
    have hh : (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (c 0)]
        (interior {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0})ᶜ := by
      filter_upwards [hg, hi] with z hz hiz
      change ((T.refined.mesh p.1.1).tobzA.support z) = ¬interior _ z at hz ⊢
      rwa [hiz] at hz
    rwa [hoN] at hh
  refine ⟨c, hc0, hc1, hc2, ?_, hlocal⟩
  apply (propext_iff.mp hlocal.self_of_nhds).mpr
  change 0 ≤ c.coord 1 (c 0) ∧ 0 ≤ c.coord 2 (c 0)
  simp
set_option maxHeartbeats 600000 in
theorem s9d (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (hr : T.length < 1) :
    let B := T.bands p (T.graphs p).asn
    ∃ c : AffineBasis (Fin 3) ℝ Plane,
      c 0 = chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 false (T.cut p.1.2 false)) +
          T.length • (T.aRS p).direction ∧
      c.coord 1 = -B.aLQ false ∧ c.coord 2 = B.aVv false ∧
      (∑ t : (T.refined.mesh p.1.1).Triangle,
        afF g (chartAt Plane (T.chart p.1.1 : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨p.1.1, t⟩)))
          ((chartAt Plane (T.chart p.1.1 : S)).symm (c 0))) =
        g.agT ((chartAt Plane (T.chart p.1.1 : S)).symm (c 0))
          ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart p.1.1 : S)).symm (c 0)) (c 1 - c 0))
          ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart p.1.1 : S)).symm (c 0)) (c 2 - c 0)) := by
  let B := T.bands p (T.graphs p).asn
  obtain ⟨c, hc0, hc1, hc2, hq, hlocal⟩ := T.s9b p hr
  refine ⟨c, hc0, hc1, hc2, T.go9 g p.1.1 c ?_ ?_ hq hlocal⟩
  · obtain ⟨r, hr, he⟩ := T.s9a p
    refine ⟨(T.caps (T.decomposition.afi p.1.2 false)).bma
      (T.aRS p).ab0, ?_, -r, neg_ne_zero.mpr hr, ?_⟩
    · apply T.decomposition.eoC
      exact T.decomposition.eoD T.caps T.region
        (T.aRS p).ab0_region
    · rw [hc1, he, neg_smul]
  · obtain ⟨r, hr, he⟩ := B.hoJ B.faces.agr
    refine ⟨B.cyW B.faces.agr, ?_, r, hr, ?_⟩
    · exact T.decomposition.gpc T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region p (T.graphs p).asn _
        (by
          change B.cyW B.faces.agr ∈ B.cyX
          simp [afO.aE6.azF.cyX,
            List.mem_ofFn])
    · rw [hc2]
      exact he
omit [T2Space S] in
theorem s9e (p : T.decomposition.aoB) :
    ∃ r : ℝ, r ≠ 0 ∧ (T.bands p (T.graphs p).asR).aLQ true =
      r • (T.caps (T.decomposition.afi p.1.2 true)).bma
        (T.aRT p).ab0 := by
  let B := T.bands p (T.graphs p).asR
  let E := T.aRT p
  have hc := (T.caps (T.decomposition.afi p.1.2 true)).n3D
    E.ab0 (decide (E.aZt = 1))
  rw [E.gpf, ← E.direction_eq] at hc
  have hb := B.n3F ((T.graphs p).aAR (T.graphs p).asR).le
  have hd := B.jlw true
  simp only [Prod.eta, ↓reduceIte, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs p).b9r,
    (T.graphs p).aId, (T.chains p).last] at hb hd
  exact fFZ _ _
    ((T.caps _).ceX E.ab0).1
    (B.gpe true) E.fF0 hc.1 hb hc.2 hd
omit [T2Space S] in
theorem n3G (p : T.decomposition.aoB) :
    (chartAt Plane (T.chart p.1.1 : S)).symm
      (chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 true (T.cut p.1.2 true)) +
          T.length • (T.aRT p).direction) ∈
      connectedComponentIn (acU T.decomposition.centers
        T.decomposition.radius)ᶜ p.1.1 := by
  let B := T.bands p (T.graphs p).asR
  have h := T.gpg p (T.graphs p).asR
    (t := 1) (z := B.faces.height 1) (by simp) (B.faces.height_pos (by simp)) le_rfl
  rw [B.crF, ((T.graphs p).piece (T.graphs p).asR).kQK
    ((T.chains p).atz (T.graphs p).asR)
    ((T.graphs p).aAR (T.graphs p).asR).le B.ce2] at h
  simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs p).b9r,
    (T.graphs p).aId, (T.chains p).last,
    afO.ahk, ite_true] using h
theorem s9f (p : T.decomposition.aoB)
    (hr : T.length < 1) :
    let B := T.bands p (T.graphs p).asR
    ∃ c : AffineBasis (Fin 3) ℝ Plane,
      c 0 = chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 true (T.cut p.1.2 true)) +
          T.length • (T.aRT p).direction ∧
      c.coord 1 = -B.aLQ true ∧ c.coord 2 = B.aVv true ∧
      c 0 ∈ (T.refined.mesh p.1.1).tobzA.support ∧
      (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (c 0)]
        {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  let B := T.bands p (T.graphs p).asR
  obtain ⟨c, hc0, hc1, hc2⟩ := B.n3B
    ((T.graphs p).aAR (T.graphs p).asR).le
  simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, (T.graphs p).b9r,
    (T.graphs p).aId, (T.chains p).last] at hc0
  have ad6 : (chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹'
      T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
        T.caps T.region p.1.1 =ᶠ[𝓝 (c 0)] {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0} := by
    rw [hc0]
    filter_upwards [T.s9g p hr] with z hz
    apply propext
    change (chartAt Plane (T.chart p.1.1 : S)).symm z ∈ _ ↔
      c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0
    rw [hc1, hc2]
    change _ ↔ -(B.aLQ true z) ≤ 0 ∨ B.aVv true z ≤ 0
    simpa only [neg_nonpos] using hz
  have hg := T.fFV p.1.1 (c 0)
    (hc0.symm ▸ (T.aRT p).jlx ⟨T.length_pos.le, hr.le⟩)
    (hc0.symm ▸ T.n3G p)
  have hi := dNF ad6
  have hlocal : (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
    have hh : (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (c 0)]
        (interior {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0})ᶜ := by
      filter_upwards [hg, hi] with z hz hiz
      change ((T.refined.mesh p.1.1).tobzA.support z) = ¬interior _ z at hz ⊢
      rwa [hiz] at hz
    rwa [hoN] at hh
  refine ⟨c, hc0, hc1, hc2, ?_, hlocal⟩
  apply (propext_iff.mp hlocal.self_of_nhds).mpr
  change 0 ≤ c.coord 1 (c 0) ∧ 0 ≤ c.coord 2 (c 0)
  simp
set_option maxHeartbeats 600000 in
theorem s9h (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (hr : T.length < 1) :
    let B := T.bands p (T.graphs p).asR
    ∃ c : AffineBasis (Fin 3) ℝ Plane,
      c 0 = chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 true (T.cut p.1.2 true)) +
          T.length • (T.aRT p).direction ∧
      c.coord 1 = -B.aLQ true ∧ c.coord 2 = B.aVv true ∧
      (∑ t : (T.refined.mesh p.1.1).Triangle,
        afF g (chartAt Plane (T.chart p.1.1 : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨p.1.1, t⟩)))
          ((chartAt Plane (T.chart p.1.1 : S)).symm (c 0))) =
        g.agT ((chartAt Plane (T.chart p.1.1 : S)).symm (c 0))
          ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart p.1.1 : S)).symm (c 0)) (c 1 - c 0))
          ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart p.1.1 : S)).symm (c 0)) (c 2 - c 0)) := by
  let B := T.bands p (T.graphs p).asR
  obtain ⟨c, hc0, hc1, hc2, hq, hlocal⟩ := T.s9f p hr
  refine ⟨c, hc0, hc1, hc2, T.go9 g p.1.1 c ?_ ?_ hq hlocal⟩
  · obtain ⟨r, hr, he⟩ := T.s9e p
    refine ⟨(T.caps (T.decomposition.afi p.1.2 true)).bma
      (T.aRT p).ab0, ?_, -r, neg_ne_zero.mpr hr, ?_⟩
    · apply T.decomposition.eoC
      exact T.decomposition.eoD T.caps T.region
        (T.aRT p).ab0_region
    · rw [hc1, he, neg_smul]
  · obtain ⟨r, hr, he⟩ := B.hoJ B.faces.agp
    refine ⟨B.cyW B.faces.agp, ?_, r, hr, ?_⟩
    · exact T.decomposition.gpc T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region p (T.graphs p).asR _
        (by
          change B.cyW B.faces.agp ∈ B.cyX
          simp [afO.aE6.azF.cyX,
            List.mem_ofFn])
    · rw [hc2]
      exact he
end awe
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qc S] [T2Space S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  (T : awe (M := S))
private theorem n3f
    (p : T.decomposition.vertices) (s : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier) :
    ∀ᶠ z in 𝓝 ((((T.caps p).face s).boundary 0).map t),
      (∀ a : T.decomposition.vertices × (Bool × Bool), a ≠ (p, s) →
        z ∉ ((T.caps a.1).face a.2).carrier) ∧
      (∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
        z ∉ (T.bands a.1 a.2).faces.carrier) := by
  have hc : ∀ᶠ z in 𝓝 ((((T.caps p).face s).boundary 0).map t),
      ∀ a : T.decomposition.vertices × (Bool × Bool), a ≠ (p, s) →
        z ∉ ((T.caps a.1).face a.2).carrier := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases ha : a = (p, s)
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h ha))
    · have hn : (((T.caps p).face s).boundary 0).map t ∉
          ((T.caps a.1).face a.2).carrier := by
        intro h
        have he := T.fFU p s ht a.1 a.2 h
        exact ha (Prod.ext he.1 he.2)
      filter_upwards [((T.caps a.1).face a.2).aoL.isOpen_compl.mem_nhds hn]
        with z hz
      exact fun _ => hz
  have hb : ∀ᶠ z in 𝓝 ((((T.caps p).face s).boundary 0).map t),
      ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
        z ∉ (T.bands a.1 a.2).faces.carrier := by
    apply Filter.eventually_all.mpr
    intro a
    exact (T.bands a.1 a.2).faces.aoL.isOpen_compl.mem_nhds (sW a)
  exact hc.and hb
theorem s8j
    (p : T.decomposition.vertices) (s : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier) :
    ∃ R : T.decomposition.regions,
      (((T.caps p).face s).boundary 0).map t ∈
        (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support := by
  by_contra hn
  push Not at hn
  have lP : ∀ᶠ z in 𝓝 ((((T.caps p).face s).boundary 0).map t),
      ∀ R : T.decomposition.regions, z ∉
        (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support := by
    apply Filter.eventually_all.mpr
    intro R
    have hc : IsClosed ((chartAt Plane (T.chart R : S)).symm ''
        (T.refined.mesh R).tobzA.support) := by
      rw [T.n3g R]
      exact isClosed_closure
    exact hc.isOpen_compl.mem_nhds (hn R)
  have hint : ((T.caps p).face s).carrier ∈
      𝓝 ((((T.caps p).face s).boundary 0).map t) := by
    filter_upwards [T.n3f p s ht sW, lP] with z hz eoI
    have hcover : z ∈ ⋃ R ∈ T.decomposition.regions, closure (connectedComponentIn
        (acU T.decomposition.centers T.decomposition.radius)ᶜ R) := by
      rw [T.decomposition.hoF]
      trivial
    obtain ⟨R, hR, hRz⟩ := mem_iUnion₂.mp hcover
    rw [T.refined.cover ⟨R, hR⟩] at hRz
    rcases hRz with (hc | hb) | hk
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hc
      have he : a.1 = (p, s) := by_contra (fun h => hz.1 a.1 h ha)
      have he' := congrArg (fun b : T.decomposition.vertices × (Bool × Bool) =>
        ((T.caps b.1).face b.2).carrier) he
      exact he' ▸ ha
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hb
      exact False.elim (hz.2 a.1 ha)
    · exact False.elim (eoI ⟨R, hR⟩ hk)
  exact (((T.caps p).face s).aPE 0
    ⟨t, Ioo_subset_Icc_self ht, rfl⟩).2 (mem_interior_iff_mem_nhds.mpr hint)
theorem n3h
    (p : T.decomposition.vertices) (s : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier) :
    (((T.caps p).face s).boundary 0).map t ∈ connectedComponentIn
      (acU T.decomposition.centers T.decomposition.radius)ᶜ (T.region p s) := by
  obtain ⟨R, hR⟩ := T.s8j p s ht sW
  have hreg := T.refined.cYP R hR
  have hcap := T.fbr p s
    (((T.caps p).d4o s s ht).mpr rfl)
  have he : R = T.region p s := by
    by_contra hne
    exact disjoint_left.mp (T.decomposition.jlg hne) hreg hcap
  exact he ▸ hreg
theorem n3i
    (p : T.decomposition.vertices) (s : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier) :
    T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region (T.region p s) =ᶠ[𝓝 ((((T.caps p).face s).boundary 0).map t)]
        ((T.caps p).face s).carrier := by
  filter_upwards [T.n3f p s ht sW] with z hz
  apply propext
  constructor
  · rintro (hc | hb)
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hc
      have he : a.1 = (p, s) := by_contra (fun h => hz.1 a.1 h ha)
      exact congrArg (fun b : T.decomposition.vertices × (Bool × Bool) =>
        ((T.caps b.1).face b.2).carrier) he ▸ ha
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hb
      exact False.elim (hz.2 a.1 ha)
  · intro h
    exact Or.inl (mem_iUnion.mpr ⟨⟨(p, s), rfl⟩, h⟩)
theorem s8k
    (p : T.decomposition.vertices) (s : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier) :
    ((T.caps p).face s).carrier ∪
      ((chartAt Plane (T.chart (T.region p s) : S)).symm ''
        (T.refined.mesh (T.region p s)).tobzA.support) ∈
          𝓝 ((((T.caps p).face s).boundary 0).map t) := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  have hU : IsOpen (connectedComponentIn (acU T.decomposition.centers
    T.decomposition.radius)ᶜ (T.region p s)) := (d4p
      T.decomposition.centers T.decomposition.radius).isOpen_compl.connectedComponentIn
  filter_upwards [hU.mem_nhds (T.n3h p s ht sW),
    T.n3i p s ht sW] with z hz hzc
  have hc := T.refined.cover (T.region p s) ▸ subset_closure hz
  rcases hc with h | h
  · exact Or.inl ((propext_iff.mp hzc).mp h)
  · exact Or.inr h
def cYU (p : T.decomposition.vertices) (s : Bool × Bool) (t : ℝ) : Plane :=
  (1 - t) • (T.caps p).aC0 s ((T.caps p).scale, 0) +
    t • (T.caps p).aC0 s (0, (T.caps p).scale)
omit [T2Space S] in
theorem n3j (p : T.decomposition.vertices) (s : Bool × Bool)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.cYU p s t ∈ (chartAt Plane (T.chart (T.region p s) : S)).target := by
  rw [cYU, ← (T.caps p).fbs]
  apply (T.caps p).fbt s
  apply ((T.caps p).aC0 s).map_source
  exact (T.caps p).crE s
    ⟨mul_nonneg (sub_nonneg.mpr ht.2) (T.caps p).iO.le,
      mul_nonneg ht.1 (T.caps p).iO.le, by nlinarith⟩
omit [T2Space S] in
theorem kQE (p : T.decomposition.vertices) (s : Bool × Bool) (t : ℝ) :
    (chartAt Plane (T.chart (T.region p s) : S)).symm (T.cYU p s t) =
      (((T.caps p).face s).boundary 0).map t := by
  rw [cYU, (T.caps p).dyp s _ ⟨(T.caps p).iO.le, le_rfl⟩,
    (T.caps p).dyq s _ ⟨(T.caps p).iO.le, le_rfl⟩]
  exact ((T.caps p).ckL s t).symm
theorem s8l
    (p : T.decomposition.vertices) (s : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier) :
    ∃ l : Plane →ᵃ[ℝ] ℝ, Function.Surjective l ∧
      (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs T.chains
        T.bands T.caps T.region (T.region p s), ∃ a : ℝ, a ≠ 0 ∧ l = a • k) ∧
      l (T.cYU p s t) = 0 ∧
      (chartAt Plane (T.chart (T.region p s) : S)).symm ⁻¹'
        T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
          T.caps T.region (T.region p s) =ᶠ[𝓝 (T.cYU p s t)] {z | l z ≤ 0} := by
  let B := T.caps p
  let C := (chartAt Plane (T.chart (T.region p s) : S)).symm
  let f := B.bma s
  have hs := T.n3j p s (Ioo_subset_Icc_self ht)
  have hc : C ⁻¹' T.decomposition.aZu T.chart T.cut T.graphs T.chains
      T.bands T.caps T.region (T.region p s) =ᶠ[𝓝 (T.cYU p s t)]
        C ⁻¹' (B.face s).carrier := by
    have hC : Tendsto C (𝓝 (T.cYU p s t))
        (𝓝 ((((T.caps p).face s).boundary 0).map t)) := by
      simpa only [C, T.kQE] using (C.continuousAt hs).tendsto
    exact (T.n3i p s ht sW).comp_tendsto hC
  have hi : C ⁻¹' (B.face s).carrier =ᶠ[𝓝 (T.cYU p s t)]
      C.symm '' (B.face s).carrier := by
    filter_upwards [C.open_source.mem_nhds hs] with z hz
    apply propext
    constructor
    · intro h
      exact ⟨C z, h, C.left_inv hz⟩
    · rintro ⟨y, hy, rfl⟩
      have hys := T.bxG (T.region p s) (T.fbr p s hy)
      change C (C.symm y) ∈ (B.face s).carrier
      simpa only [C.right_inv hys] using hy
  have hfmem : f ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region (T.region p s) := by
    apply T.decomposition.eoC
    exact T.decomposition.eoD T.caps T.region rfl
  obtain ⟨hz, b, hb⟩ := B.s8m s ht
  change f (T.cYU p s t) = 0 at hz
  have hh := hc.trans hi
  cases b
  · refine ⟨f, (B.ceX s).1, ⟨f, hfmem, 1, one_ne_zero, ?_⟩, hz, ?_⟩
    · simp
    · filter_upwards [hh, hb] with z hhz hbz
      apply propext
      apply (propext_iff.mp hhz).trans
      change z ∈ chartAt Plane (T.chart (T.region p s) : S) '' (B.face s).carrier ↔ f z ≤ 0
      simpa only [Bool.false_eq_true, ite_false, neg_nonneg] using hbz
  · refine ⟨-f, ?_, ⟨f, hfmem, -1, neg_ne_zero.mpr one_ne_zero, ?_⟩, ?_, ?_⟩
    · intro r
      obtain ⟨z, hz⟩ := (B.ceX s).1 (-r)
      exact ⟨z, by simpa using congrArg Neg.neg hz⟩
    · simp
    · change -f (T.cYU p s t) = 0
      rw [hz, neg_zero]
    · filter_upwards [hh, hb] with z hhz hbz
      apply propext
      apply (propext_iff.mp hhz).trans
      change z ∈ chartAt Plane (T.chart (T.region p s) : S) '' (B.face s).carrier ↔ -f z ≤ 0
      simpa only [ite_true, neg_nonpos] using hbz
theorem s8n
    (p : T.decomposition.vertices) (s : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier) :
    ∃ l : Plane →ᵃ[ℝ] ℝ, Function.Surjective l ∧
      (∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs T.chains
        T.bands T.caps T.region (T.region p s), ∃ a : ℝ, a ≠ 0 ∧ l = a • k) ∧
      l (T.cYU p s t) = 0 ∧
      (T.refined.mesh (T.region p s)).tobzA.support =ᶠ[𝓝 (T.cYU p s t)]
        {z | 0 ≤ l z} := by
  obtain ⟨l, hl, aRR, hz, hlocal⟩ :=
    T.s8l p s ht sW
  refine ⟨l, hl, aRR, hz, ?_⟩
  have hc := T.fFV (T.region p s) (T.cYU p s t)
    (T.n3j p s (Ioo_subset_Icc_self ht)) (by
      rw [T.kQE]
      exact T.n3h p s ht sW)
  have hi := dNF hlocal
  rw [jlh l hl] at hi
  filter_upwards [hc, hi] with z hcz hiz
  apply propext
  have he := propext_iff.mp hcz
  change _ ↔ ¬ interior _ z at he
  rw [hiz] at he
  exact he.trans not_lt
set_option maxHeartbeats 800000 in
theorem s8o
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (s : Bool × Bool)
    {q : S} (hq : q ∈ interior (((T.caps p).face s).carrier ∪
      (chartAt Plane (T.chart (T.region p s) : S)).symm ''
        (T.refined.mesh (T.region p s)).tobzA.support)) :
    avo g T.refinement.coordinates T.refinement.basis q =
      afF g ((T.caps p).coordinates s)
        (T.refinement.mesh (.inl (p, s))) q +
      ∑ u : (T.refined.mesh (T.region p s)).Triangle,
        afF g (chartAt Plane (T.chart (T.region p s) : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨T.region p s, u⟩))) q := by
  rw [T.cYO]
  have h := fFN g T.refinement.mesh
    T.a7z T.refinement.face (T.refinement.dyk T.dyl)
    T.refinement.aCZ T.refinement.bmb
    (fun _ : Unit => (.inl (p, s) : T.Parent))
    (fun u : (T.refined.mesh (T.region p s)).Triangle =>
      (.inr (.inr ⟨T.region p s, u⟩) : T.Parent))
    (fun _ _ _ => Subsingleton.elim _ _) (by intro a b h; simpa using h)
    (by intro a b h; cases h) (q := q) ?_
  · simp only [Fintype.sum_unique] at h
    change (∑ i, afF g (T.a7z i)
      (T.refinement.mesh i) q) =
      afF g ((T.caps p).coordinates s)
        (T.refinement.mesh (.inl (p, s))) q +
      ∑ u : (T.refined.mesh (T.region p s)).Triangle,
        afF g (chartAt Plane (T.chart (T.region p s) : S)).symm
          (T.refinement.mesh (.inr (.inr ⟨T.region p s, u⟩))) q at h
    exact h
  · rw [T.go8]
    rw [iUnion_const, (T.refinement.subdivision (.inl (p, s))).support]
    change q ∈ interior (((T.caps p).coordinates s ''
      convexHull ℝ (range (afS (T.caps p).iO))) ∪ _)
    rwa [← (T.caps p).aCZ s]
theorem jk2
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (s : Bool × Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : (((T.caps p).face s).boundary 0).map t = q.1) :
    afF g ((T.caps p).coordinates s)
      (T.refinement.mesh (.inl (p, s))) q.1 = Real.pi := by
  have aTk := T.fFO q (.inl (p, s)) (by
    rw [(T.refinement.subdivision (.inl (p, s))).support]
    change q.1 ∈ (T.caps p).coordinates s ''
      convexHull ℝ (range (afS (T.caps p).iO))
    rw [← (T.caps p).aCZ, ← hq]
    exact ((T.caps p).d4o s s ht).mpr rfl)
  have heq : T.refinement.mesh (.inl (p, s)) =
      (vE.single (afS (T.caps p).iO)
        (afS (T.caps p).iO).ind).ac7
          (T.refinement.subdivision (.inl (p, s))).a9W :=
    (T.refinement.subdivision (.inl (p, s))).bxF
  rw [heq] at aTk
  have ayv := (T.caps p).jli g s 0
    (T.refinement.subdivision (.inl (p, s))).a9W ht (by
      obtain ⟨u, v, hv, he⟩ := aTk
      exact ⟨u, v, hv, he.trans hq.symm⟩)
  simpa only [← heq, hq] using ayv
theorem s8p
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (s : Bool × Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : (((T.caps p).face s).boundary 0).map t = q.1) :
    (∑ u : (T.refined.mesh (T.region p s)).Triangle,
      afF g (chartAt Plane (T.chart (T.region p s) : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨T.region p s, u⟩))) q.1) = Real.pi := by
  obtain ⟨l, hl, aRR, hz, hlocal⟩ :=
    T.s8n p s ht sW
  have hmem : T.cYU p s t ∈ (T.refined.mesh (T.region p s)).tobzA.support := by
    apply (propext_iff.mp hlocal.eq_of_nhds).mpr
    change 0 ≤ l (T.cYU p s t)
    rw [hz]
  exact T.goW g (T.region p s) q
    ((T.kQE p s t).trans hq) hmem l hl aRR hz hlocal
theorem s8a
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (s : Bool × Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (((T.caps p).face s).boundary 0).map t ∉ (T.bands a.1 a.2).faces.carrier)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : (((T.caps p).face s).boundary 0).map t = q.1) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  have hint := mem_interior_iff_mem_nhds.mpr (T.s8k p s ht sW)
  rw [hq] at hint
  rw [T.s8o g p s hint,
    T.jk2 g p s ht q hq,
    T.s8p g p s ht sW q hq]
  ring
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qc S] [T2Space S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem kQR
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc) :
    (T.bands p i).faces.cut j.succ ∈ Ioo (0 : ℝ) 1 := by
  let B := T.bands p i
  constructor
  · rw [← B.faces.aJ7]
    exact B.faces.aof (show (0 : Fin (B.faces.interface.count + 1)) < j.succ by
      simp)
  · have h : B.faces.cut k.castSucc < B.faces.cut (Fin.last B.faces.interface.count) := B.faces.aof
      (lt_of_lt_of_le (Fin.castSucc_lt_succ (i := k)) (Fin.le_last k.succ))
    exact (congrArg B.faces.cut hjk).trans_lt (h.trans_eq B.faces.aId)
omit [T2Space S] in
theorem hoL
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j : Fin (T.bands p i).faces.interface.count) :
    (T.bands p i).cGL ((T.bands p i).faces.cut j.succ) =
      (T.bands p i).ajX j.succ := by
  let B := T.bands p i
  have ht : B.faces.cut j.succ ∈ Icc (B.faces.cut j.castSucc) (B.faces.cut j.succ) :=
    right_mem_Icc.mpr (B.faces.aof Fin.castSucc_lt_succ).le
  change ((T.graphs p).piece i).frame.symm
    (B.faces.cuts.coordinates B.faces.acq B.faces.ajT
      (B.faces.cut j.succ, B.faces.height (B.faces.cut j.succ))) = _
  rw [B.faces.ce4 ht, (B.faces.a1s j).2]
  exact B.kQS j j.succ (Or.inr rfl)
theorem s9O
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc) :
    (chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹'
      T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
        T.caps T.region p.1.1 =ᶠ[𝓝 ((T.bands p i).ajX j.succ)]
      (chartAt Plane (T.chart p.1.1 : S)) '' (T.bands p i).faces.carrier := by
  let B := T.bands p i
  let C := (chartAt Plane (T.chart p.1.1 : S)).symm
  have ht := T.kQR p i j k hjk
  have hts : B.faces.cut j.succ ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hpoint := T.hoL p i j
  have hs : B.ajX j.succ ∈ C.source := by
    rw [← hpoint]
    exact B.ho4 hts
  have hmap : C (B.ajX j.succ) =
      ((T.graphs p).piece i).strip ((T.chains p).atz i)
        (B.faces.cut j.succ, B.faces.height (B.faces.cut j.succ)) := by
    rw [← hpoint, B.eoK]
  have hn := T.kQT p i ht
    ⟨(B.faces.height_pos hts).le, le_rfl⟩
  have hb : C (B.ajX j.succ) ∈ B.faces.carrier := by
    rw [hmap, B.c8o]
    exact mem_image_of_mem _ ⟨hts, (B.faces.height_pos hts).le, le_rfl⟩
  have hc := T.n34 p i hs hb
    (hmap.symm ▸ hn.1) (hmap.symm ▸ hn.2)
  have himage : C ⁻¹' B.faces.carrier =ᶠ[𝓝 (B.ajX j.succ)] C.symm '' B.faces.carrier := by
    filter_upwards [C.open_source.mem_nhds hs] with z hz
    apply propext
    change C z ∈ B.faces.carrier ↔ z ∈ C.symm '' B.faces.carrier
    constructor
    · intro h
      exact ⟨C z, h, C.left_inv hz⟩
    · rintro ⟨y, hy, rfl⟩
      have hys := T.bxG p.1.1 (T.rE_regions p i hy)
      simpa only [C.right_inv hys] using hy
  exact hc.trans himage
theorem s9P
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc) :
    (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 ((T.bands p i).ajX j.succ)]
      (interior ((chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹'
        T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
          T.caps T.region p.1.1))ᶜ := by
  let B := T.bands p i
  have ht := T.kQR p i j k hjk
  have hts : B.faces.cut j.succ ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hpoint := T.hoL p i j
  have hs := B.ho4 hts
  have hr := T.gpg p i hts (B.faces.height_pos hts) le_rfl
  rw [← hpoint]
  exact T.fFV p.1.1 _ hs (by rwa [B.eoK])
theorem kQU
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc) :
    (chartAt Plane (T.chart p.1.1 : S)).symm ((T.bands p i).ajX j.succ) ∈
      interior ((T.bands p i).faces.carrier ∪ (chartAt Plane (T.chart p.1.1 : S)).symm ''
        (T.refined.mesh p.1.1).tobzA.support) := by
  let B := T.bands p i
  have ht := T.kQR p i j k hjk
  have hts : B.faces.cut j.succ ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  rw [← T.hoL p i j, B.eoK]
  exact mem_interior_iff_mem_nhds.mpr (T.n3y p i ht
    (B.faces.height_pos hts) le_rfl)
omit [T2Space S] in
theorem hoX
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j : Fin (T.bands p i).faces.interface.count) :
    ∃ l ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region p.1.1, ∃ a : ℝ, a ≠ 0 ∧
        (T.bands p i).aEr j = a • l := by
  let B := T.bands p i
  obtain ⟨a, ha, he⟩ := B.hoJ j
  refine ⟨B.cyW j, ?_, a, ha, he⟩
  exact T.decomposition.gpc T.chart T.cut T.graphs
    T.chains T.bands T.caps T.region p i _
      (by simp [B, afO.aE6.azF.cyX,
        List.mem_ofFn])
omit [T2Space S] in
theorem n35
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (l : Plane →ᵃ[ℝ] ℝ) (hl : l ∈ (T.bands p i).cyX) :
    (T.refined.mesh p.1.1).aFJ l := by
  rw [T.refined.bxF p.1.1]
  exact (T.ce1 p.1.1).dNG _
    (T.decomposition.gpc T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region p i l hl)
theorem kQV
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc)
    (A : Set Plane)
    (sW : (chartAt Plane (T.chart p.1.1 : S)) '' (T.bands p i).faces.carrier
      =ᶠ[𝓝 ((T.bands p i).ajX j.succ)] A) :
    (T.refined.mesh p.1.1).tobzA.support
      =ᶠ[𝓝 ((T.bands p i).ajX j.succ)] (interior A)ᶜ := by
  have hc := T.s9P p i j k hjk
  have hi := dNF
    ((T.s9O p i j k hjk).trans sW)
  filter_upwards [hc, hi] with z hcz hiz
  change (T.refined.mesh p.1.1).tobzA.support z = ¬interior A z
  change (T.refined.mesh p.1.1).tobzA.support z = ¬interior _ z at hcz
  rwa [hiz] at hcz
set_option maxHeartbeats 1600000 in
theorem s9Q
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc)
    (hslope : ((T.bands p i).faces.interface.piece k).linear 1 <
      ((T.bands p i).faces.interface.piece j).linear 1) :
    avo g T.refinement.coordinates T.refinement.basis
      ((chartAt Plane (T.chart p.1.1 : S)).symm ((T.bands p i).ajX j.succ)) =
        2 * Real.pi := by
  let B := T.bands p i
  let C := (chartAt Plane (T.chart p.1.1 : S)).symm
  obtain ⟨c, hc0, hc1, hc2, _, _, sW⟩ := B.s9R
    (T.refined.mesh p.1.1) (T.n35 p i) j k hjk hslope
  have hlocal := T.kQV p i j k hjk _ sW
  rw [← hc0] at hlocal
  have hmem : c 0 ∈ (T.refined.mesh p.1.1).tobzA.support := by
    apply (propext_iff.mp hlocal.eq_of_nhds).mpr
    rw [fF3]
    change c.coord 1 (c 0) ≤ 0 ∨ c.coord 2 (c 0) ≤ 0
    simp
  have kS (l : Fin B.faces.interface.count) :
      ∃ m ∈ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region p.1.1, ∃ a : ℝ, a ≠ 0 ∧
          -B.aEr l = a • m := by
    obtain ⟨m, hm, a, ha, he⟩ := T.hoX p i l
    exact ⟨m, hm, -a, neg_ne_zero.mpr ha, by rw [he, neg_smul]⟩
  have lP := T.jll g p.1.1 c
    (hc1 ▸ kS j) (hc2 ▸ kS k) hmem hlocal
  have gpk := B.s9S g
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
    (fun a => (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W)
    j k hjk hslope c hc0 hc1 hc2
  have heq (a : Fin B.faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩)) =
        (vE.single (B.faces.aa5 a) (B.faces.aa5 a).ind).ac7
          (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).bxF
  have oL := T.jlr g p i
    (T.kQU p i j k hjk)
  rw [← hc0] at oL ⊢
  simp_rw [heq] at oL
  rw [gpk, lP] at oL
  linarith
set_option maxHeartbeats 1600000 in
theorem s9T
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc)
    (hslope : ((T.bands p i).faces.interface.piece j).linear 1 <
      ((T.bands p i).faces.interface.piece k).linear 1) :
    avo g T.refinement.coordinates T.refinement.basis
      ((chartAt Plane (T.chart p.1.1 : S)).symm ((T.bands p i).ajX j.succ)) =
        2 * Real.pi := by
  let B := T.bands p i
  obtain ⟨c, hc0, hc1, hc2, _, _, sW⟩ := B.s9U
    (T.refined.mesh p.1.1) (T.n35 p i) j k hjk hslope
  have hlocal := T.kQV p i j k hjk _ sW
  rw [← hc0, hoN] at hlocal
  have hmem : c 0 ∈ (T.refined.mesh p.1.1).tobzA.support := by
    apply (propext_iff.mp hlocal.eq_of_nhds).mpr
    change 0 ≤ c.coord 1 (c 0) ∧ 0 ≤ c.coord 2 (c 0)
    simp
  have lP := T.go9 g p.1.1 c
    (hc1 ▸ T.hoX p i j)
    (hc2 ▸ T.hoX p i k) hmem hlocal
  have gpk := B.s9V g
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
    (fun a => (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W)
    j k hjk hslope c hc0 hc1 hc2
  have heq (a : Fin B.faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩)) =
        (vE.single (B.faces.aa5 a) (B.faces.aa5 a).ind).ac7
          (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).bxF
  have oL := T.jlr g p i
    (T.kQU p i j k hjk)
  rw [← hc0] at oL ⊢
  simp_rw [heq] at oL
  rw [gpk, lP] at oL
  linarith
set_option maxHeartbeats 1600000 in
theorem s9W
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc)
    (hslope : ((T.bands p i).faces.interface.piece j).linear 1 =
      ((T.bands p i).faces.interface.piece k).linear 1)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 = (chartAt Plane (T.chart p.1.1 : S)).symm ((T.bands p i).ajX j.succ)) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  let B := T.bands p i
  have sW := B.s9X j k hjk hslope
  have hlocal := T.kQV p i j k hjk _ sW
  rw [jlh _ (B.gpb j)] at hlocal
  have bbJ : (T.refined.mesh p.1.1).tobzA.support =ᶠ[𝓝 (B.ajX j.succ)]
      {z | 0 ≤ B.aEr j z} := by
    filter_upwards [hlocal] with z hz
    apply propext
    have he : z ∈ (T.refined.mesh p.1.1).tobzA.support ↔
        ¬B.aEr j z < 0 := propext_iff.mp hz
    exact he.trans not_lt
  have hzero := B.eoN j
  have hmem : B.ajX j.succ ∈ (T.refined.mesh p.1.1).tobzA.support := by
    apply (propext_iff.mp bbJ.eq_of_nhds).mpr
    change 0 ≤ B.aEr j (B.ajX j.succ)
    rw [hzero]
  have lP := T.goW g p.1.1 q hq.symm hmem
    (B.aEr j) (B.gpb j)
    (T.hoX p i j) hzero bbJ
  have gpk := B.s9Y g
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
    (fun a => (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W)
    j k hjk hslope
  have heq (a : Fin B.faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩)) =
        (vE.single (B.faces.aa5 a) (B.faces.aa5 a).ind).ac7
          (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).bxF
  have oL := T.jlr g p i
    (T.kQU p i j k hjk)
  rw [← hq] at oL gpk
  simp_rw [heq] at oL
  rw [gpk, lP] at oL
  linarith
set_option maxHeartbeats 1600000 in
theorem s85
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (j k : Fin (T.bands p i).faces.interface.count) (hjk : j.succ = k.castSucc)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 = (chartAt Plane (T.chart p.1.1 : S)).symm ((T.bands p i).ajX j.succ)) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  rcases lt_trichotomy (((T.bands p i).faces.interface.piece j).linear 1)
      (((T.bands p i).faces.interface.piece k).linear 1) with h | h | h
  · rw [hq]
    exact T.s9T g p i j k hjk h
  · exact T.s9W g p i j k hjk h q hq
  · rw [hq]
    exact T.s9Q g p i j k hjk h
end PoincareMT.Topology.Surface.awe
end
end
section
open Set Filter
open scoped Topology ContDiff
namespace Real
variable {f : ℝ → ℝ} {L l m u U b : ℝ}
theorem rQL (hLl : L < l) (hlm : l < m)
    (hmu : m < u) (huU : u < U) (hub : u < b)
    (hf : Qg ℝ ∞ f (Ioo L U)) :
    Tendsto (cxz f l m u b) (𝓝[<] b) atTop := by
  have hzero : Tendsto (fun s : ℝ => b - s) (𝓝[<] b) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[<] b) (𝓝 b) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds.sub hid :
        Tendsto (fun s : ℝ => b - s) (𝓝[<] b) (𝓝 (b - b)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < b - s
      exact sub_pos.mpr hs
  have hlim := tendsto_atTop_add_const_left (𝓝[<] b)
    (cxz f l m u b u - (b - u)⁻¹)
    hzero.inv_tendsto_nhdsGT_zero
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds hub)] with s hsb hus
  rw [rQM hLl hlm hmu huU hub hf ⟨hus.le, hsb⟩]
  simp only [Pi.inv_apply]
  ring
theorem adcr (hLl : L < l) (hlm : l < m)
    (hmu : m < u) (huU : u < U) (hub : u < b)
    (hf : Qg ℝ ∞ f (Ioo L U))
    (hfderiv : ∀ s ∈ Icc l u, 0 < deriv f s) :
    cxz f l m u b '' Ioo l b = Ioi (f l) := by
  have hlb : l < b := ((hlm.trans hmu).trans hub)
  have hmono := nps hLl hmu huU hlb hf hfderiv
  have hcont := (kwX hmu huU hf ⟨hLl, hlb⟩).continuousOn
  have hlim := rQL hLl hlm hmu huU hub hf
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hlt := hmono (show l ∈ Ico l b from ⟨le_rfl, hlb⟩)
      ⟨hs.1.le, hs.2⟩ hs.1
    simpa only [mem_Ioi, npt] using hlt
  · intro hy
    have hev : ∀ᶠ v in 𝓝[<] b, l < v ∧ v < b ∧ y < cxz f l m u b v := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlb),
        self_mem_nhdsWithin, hlim.eventually_gt_atTop y] with v hlv hvb hyR
      exact ⟨hlv, hvb, hyR⟩
    obtain ⟨v, hlv, hvb, hyv⟩ := hev.exists
    have hcont' := hcont.mono (show Icc l v ⊆ Ioo L b from
      fun s hs => ⟨hLl.trans_le hs.1, hs.2.trans_lt hvb⟩)
    have hy' : y ∈ Ioo (cxz f l m u b l)
        (cxz f l m u b v) := by
      rw [npt]
      exact ⟨hy, hyv⟩
    obtain ⟨s, hs, hsy⟩ := intermediate_value_Ioo hlv.le hcont' hy'
    exact ⟨s, ⟨hs.1, hs.2.trans hvb⟩, hsy⟩
theorem npr (hLl : L < l) (hlm : l < m)
    (hmu : m < u) (huU : u < U) (hub : u < b)
    (hf : Qg ℝ ∞ f (Ioo L U))
    (hfderiv : ∀ s ∈ Icc l u, 0 < deriv f s) (hfpos : 0 < f l) :
    ∃ rho : Qa ℝ ℝ,
      rho.source = Ioo l b ∧ rho.target = Ioi (f l) ∧
      Qg ℝ ∞ (rho : ℝ → ℝ) (Ioo L b) ∧
      Qg ℝ ∞ rho.symm rho.target ∧
      EqOn (rho : ℝ → ℝ) f (Icc l m) ∧
      StrictMonoOn (rho : ℝ → ℝ) (Ico l b) ∧
      (∀ s ∈ Ico l b, 0 < rho s) ∧
      (∀ s ∈ Ico l b, 0 < deriv (rho : ℝ → ℝ) s) ∧
      Tendsto (rho : ℝ → ℝ) (𝓝[<] b) atTop := by
  classical
  let R := cxz f l m u b
  have hlb : l < b := ((hlm.trans hmu).trans hub)
  have hsub : Ioo l b ⊆ Ioo L b := fun _ hs => ⟨hLl.trans hs.1, hs.2⟩
  have hR : Qg ℝ ∞ R (Ioo L b) :=
    kwX hmu huU hf ⟨hLl, hlb⟩
  have hmono : StrictMonoOn R (Ico l b) :=
    nps hLl hmu huU hlb hf hfderiv
  have diK : StrictMonoOn R (Ioo l b) := hmono.mono Ioo_subset_Ico_self
  have himage : R '' Ioo l b = Ioi (f l) :=
    adcr hLl hlm hmu huU hub hf hfderiv
  have hstrict : StrictMono ((Ioo l b).domRestrict R) :=
    fun x y hxy => diK x.property y.property hxy
  have hrange : range ((Ioo l b).domRestrict R) = Ioi (f l) := by
    rw [range_domRestrict, himage]
  have hemb := hstrict.isEmbedding_of_ordConnected (by rw [hrange]; infer_instance)
  have hopen : Topology.IsOpenEmbedding ((Ioo l b).domRestrict R) :=
    ⟨hemb, by rw [hrange]; exact isOpen_Ioi⟩
  let pe := Set.InjOn.toPartialEquiv R (Ioo l b) diK.injOn
  let rho := OpenPartialHomeomorph.ofContinuousOpenRestrict pe
    (hR.continuousOn.mono hsub) hopen.isOpenMap isOpen_Ioo
  have hi : Qg ℝ ∞ rho.symm rho.target := by
    intro y hy
    have hx : rho.symm y ∈ Ioo l b := rho.map_target hy
    have hF : ContDiffAt ℝ ∞ (rho : ℝ → ℝ) (rho.symm y) :=
      hR.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))
    have hd : 0 < deriv (rho : ℝ → ℝ) (rho.symm y) :=
      npu hLl hmu huU hlb hf hfderiv ⟨hx.1.le, hx.2⟩
    exact (rho.contDiffAt_symm_deriv hd.ne' hy
      (hF.differentiableAt (by simp)).hasDerivAt hF).contDiffWithinAt
  exact ⟨rho, rfl, himage, hR, hi, rQN hLl hmu huU hf,
    hmono, fun s hs => rQO hLl hmu huU hlb hf hfderiv hfpos hs,
    fun s hs => npu hLl hmu huU hlb hf hfderiv hs,
    rQL hLl hlm hmu huU hub hf⟩
end Real
namespace OpenPartialHomeomorph
variable (rho : Qa ℝ ℝ) {f : ℝ → ℝ} {l m b v : ℝ}
theorem adcs (hlm : l ≤ m)
    (hsub : Ioo l m ⊆ rho.source) (hcont : Qj rho (Icc l m))
    (hmono : StrictMonoOn rho (Icc l m)) (heq : EqOn (rho : ℝ → ℝ) f (Icc l m)) :
    rho '' Ioo l m = Ioo (f l) (f m) ∧
      ∀ y ∈ Ioo (f l) (f m), rho.symm y ∈ Ioo l m ∧ f (rho.symm y) = y := by
  have himage := hcont.image_Ioo_of_strictMonoOn hlm hmono
  rw [heq ⟨le_rfl, hlm⟩, heq ⟨hlm, le_rfl⟩] at himage
  refine ⟨himage, ?_⟩
  intro y hy
  obtain ⟨s, hs, hsy⟩ := himage.symm ▸ hy
  have hi : rho.symm y = s := by rw [← hsy, rho.left_inv (hsub hs)]
  rw [hi]
  exact ⟨hs, (heq ⟨hs.1.le, hs.2.le⟩).symm.trans hsy⟩
theorem adct
    (hsource : rho.source = Ioo l b) (htarget : rho.target = Ioi (rho l))
    (hf : Qg ℝ ∞ (rho : ℝ → ℝ) rho.source)
    (hi : Qg ℝ ∞ rho.symm rho.target)
    (hmono : StrictMonoOn (rho : ℝ → ℝ) (Ico l b))
    (hpos : ∀ s ∈ Ico l b, 0 < rho s)
    (hderiv : ∀ s ∈ rho.source, 0 < deriv (rho : ℝ → ℝ) s) (hv : v ∈ Ico l b) :
    ∃ sigma : Qa ℝ ℝ,
      sigma.source = Ioo v b ∧ sigma.target = Ioi (rho v) ∧
      (sigma : ℝ → ℝ) = rho ∧ (sigma.symm : ℝ → ℝ) = rho.symm ∧
      0 < rho v ∧ Qg ℝ ∞ (sigma : ℝ → ℝ) sigma.source ∧
      Qg ℝ ∞ sigma.symm sigma.target ∧
      StrictMonoOn (sigma : ℝ → ℝ) sigma.source ∧
      (∀ s ∈ sigma.source, 0 < deriv (sigma : ℝ → ℝ) s) := by
  have adcu : Ioo v b ⊆ rho.source := by
    rw [hsource]
    exact fun _ hs => ⟨hv.1.trans_lt hs.1, hs.2⟩
  have adcv : Ioi (rho v) ⊆ rho.target := by
    rw [htarget]
    intro y hy
    exact (hmono.monotoneOn ⟨le_rfl, hv.1.trans_lt hv.2⟩ hv hv.1).trans_lt hy
  have himage : rho.IsImage (Ioo v b) (Ioi (rho v)) := by
    intro s hs
    have hs' : s ∈ Ioo l b := hsource ▸ hs
    change rho v < rho s ↔ v < s ∧ s < b
    rw [hmono.lt_iff_lt hv ⟨hs'.1.le, hs'.2⟩]
    exact ⟨fun h => ⟨h, hs'.2⟩, And.left⟩
  let sigma := himage.restr (rho.open_source.inter isOpen_Ioo)
  have oO : sigma.source = Ioo v b := inter_eq_right.mpr adcu
  have adcw : sigma.target = Ioi (rho v) := inter_eq_right.mpr adcv
  have f6Z : sigma.source ⊆ Ico l b := by
    intro s hs
    have hs' : s ∈ Ioo l b := hsource ▸ hs.1
    exact ⟨hs'.1.le, hs'.2⟩
  exact ⟨sigma, oO, adcw, rfl, rfl, hpos v hv,
    hf.mono inter_subset_left, hi.mono inter_subset_left, hmono.mono f6Z,
    fun s hs => hderiv s hs.1⟩
end OpenPartialHomeomorph
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
open abJ
theorem rQy
    {M : Type u} [Qc M]
    [Qi (Qb ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [T2Space M]
    {eta : ℝ} (jh : 0 < eta)
    (e : Fin 3 → Qa e8 M)
    (hsource : ∀ i : Fin 3,
      (e i).source = univ ×ˢ Ioo (-eta) (1 + eta))
    (hsmooth : ∀ i : Fin 3,
      Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i) (e i).source ∧
      Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm (e i).target)
    (fq : ∀ i : Fin 3,
      range (fun q : aZ => e i (q, 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)))
    (hinter : ∀ i : Fin 3,
      (e i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
          (e (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)))
    (hcover : (⋃ i : Fin 3, e i '' (univ ×ˢ Icc (0 : ℝ) 1)) = univ) :
    ∃ projection : M → auS,
      Continuous projection ∧ Function.Surjective projection ∧
      ContMDiff (𝓡 3) (𝓡 1) ∞ projection ∧
      (∀ b : auS, ∃ V : Set auS, IsOpen V ∧ b ∈ V ∧
        ∃ T : Qa M (aZ × auS),
          T.source = projection ⁻¹' V ∧ T.target = univ ×ˢ V ∧
          Qf (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞
            T T.source ∧
          Qf ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ T.symm T.target ∧
          ∀ x ∈ T.source, (T x).2 = projection x) ∧
      (∀ i : Fin 3, projection ⁻¹' {b3X 3 (i.val : ℝ)} =
        range (fun q : aZ => e i (q, 0))) := by
  classical
  obtain ⟨D, delta, hd, bHO, hd8, aTm, nT, _hderiv, aJO, ad6⟩ :=
    adgG jh e hsource hsmooth fq hinter hcover
  let C : Set e8 := univ ×ˢ Icc (0 : ℝ) 1
  let K : Fin 3 → Set M := fun i => e i '' C
  let S : Fin 3 → Set M := fun i => range (fun q : aZ => e i (q, 0))
  have bth (i : Fin 3) : C ⊆ (e i).source := by
    intro z hz
    rw [hsource i]
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ C := by simp [C]
  have hone (q : aZ) : (q, (1 : ℝ)) ∈ C := by simp [C]
  have aWm (i : Fin 3) : K i ⊆ (e i).target := by
    rintro x ⟨z, hz, rfl⟩
    exact (e i).map_source (bth i hz)
  have kLQ (i : Fin 3) {x : M} (hx : x ∈ K i) : (e i).symm x ∈ C := by
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [(e i).left_inv (bth i hz)]
  have hcompact (i : Fin 3) : Qh (K i) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      ((e i).continuousOn.mono (bth i))
  have oL : (⋃ i : Fin 3, K i) = univ := hcover
  let : CompactSpace M := isCompact_univ_iff.mp
    (oL ▸ isCompact_iUnion hcompact)
  let gamma : ℝ → auS := b3X 3
  let J := i6j 3 (by norm_num : (3 : ℝ) ≠ 0)
  let : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
  have kN (s : ℝ) : J (s : AddCircle (3 : ℝ)) = gamma s :=
    g09 3 (by norm_num) s
  have p8 (s : ℝ) : gamma (s + 3) = gamma s := by
    rw [← kN, ← kN, AddCircle.coe_add_period]
  have nqR : gamma 3 = gamma 0 := by simpa only [zero_add] using p8 0
  have nqS {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 3)
      (ht : t ∈ Ico (0 : ℝ) 3) (h : gamma s = gamma t) : s = t := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := (0 : ℝ)) (by simpa using hs) (by simpa using ht)).mp
    apply J.injective
    simpa only [kN] using h
  have rSH {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 3)
      (ht : t ∈ Icc (0 : ℝ) 3) (h : gamma s = gamma t) :
      s = t ∨ (s = 0 ∧ t = 3) ∨ (s = 3 ∧ t = 0) := by
    by_cases hs3 : s = 3
    · subst s
      by_cases ht3 : t = 3
      · exact Or.inl ht3.symm
      · right; right
        refine ⟨rfl, ?_⟩
        apply Eq.symm
        apply nqS (by norm_num) ⟨ht.1, lt_of_le_of_ne ht.2 ht3⟩
        exact nqR.symm.trans h
    by_cases ht3 : t = 3
    · subst t
      right; left
      refine ⟨?_, rfl⟩
      apply nqS ⟨hs.1, lt_of_le_of_ne hs.2 hs3⟩ (by norm_num)
      exact h.trans nqR
    exact Or.inl (nqS ⟨hs.1, lt_of_le_of_ne hs.2 hs3⟩
      ⟨ht.1, lt_of_le_of_ne ht.2 ht3⟩ h)
  have dtV (i : Fin 3) : (0 : ℝ) ≤ i.val ∧ (i.val : ℝ) ≤ 2 := by
    fin_cases i <;> norm_num
  have adg3 (i : Fin 3) : gamma ((i.val : ℝ) + 1) = gamma ((i + 1).val : ℝ) := by
    fin_cases i <;> norm_num [Fin.add_def]
    exact nqR
  let phi : Fin 3 → M → ℝ := fun i x => (D i ((e i).symm x)).2
  have jw (i : Fin 3) {x : M} (hx : x ∈ K i) : phi i x ∈ Icc (0 : ℝ) 1 := by
    have hy : D i ((e i).symm x) ∈ C := by
      change D i ((e i).symm x) ∈ univ ×ˢ Icc (0 : ℝ) 1
      rw [← (aJO i).1]
      exact ⟨(e i).symm x, kLQ i hx, rfl⟩
    exact hy.2
  have rSI (i : Fin 3) (q : aZ) : phi i (e i (q, 0)) = 0 := by
    simp only [phi, (e i).left_inv (bth i (hzero q)), (nT i q).1]
  have adg4 (i : Fin 3) (q : aZ) : phi i (e i (q, 1)) = 1 := by
    simp only [phi, (e i).left_inv (bth i (hone q)), (nT i q).2]
  have rSJ (i : Fin 3) {x : M} (hx : x ∈ K i ∩ K (i + 1)) :
      gamma ((i.val : ℝ) + phi i x) = gamma (((i + 1).val : ℝ) + phi (i + 1) x) := by
    change x ∈ (e i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
      (e (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) at hx
    rw [hinter i] at hx
    obtain ⟨q, hq⟩ := hx
    have hu : x ∈ range (fun p : aZ => e i (p, 1)) := by
      rw [fq i]
      exact ⟨q, hq⟩
    obtain ⟨p, hp⟩ := hu
    rw [← hp, adg4]
    rw [hp, ← hq, rSI, add_zero]
    exact adg3 i
  have adg5 (i j : Fin 3) {x : M} (hi : x ∈ K i) (hj : x ∈ K j) :
      gamma ((i.val : ℝ) + phi i x) = gamma ((j.val : ℝ) + phi j x) := by
    have hcases : j = i ∨ j = i + 1 ∨ i = j + 1 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hcases with h | h | h
    · subst j; rfl
    · subst j; exact rSJ i ⟨hi, hj⟩
    · subst i; exact (rSJ j ⟨hj, hi⟩).symm
  have hchoose (x : M) : ∃ i : Fin 3, x ∈ K i := by
    apply mem_iUnion.mp
    rw [oL]
    exact mem_univ x
  let index : M → Fin 3 := fun x => (hchoose x).choose
  let projection : M → auS := fun x => gamma ((index x).val + phi (index x) x)
  have hp (i : Fin 3) {x : M} (hx : x ∈ K i) :
      projection x = gamma ((i.val : ℝ) + phi i x) :=
    adg5 (index x) i (hchoose x).choose_spec hx
  have z8 (i : Fin 3) (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-delta) delta) :
      projection (e i (q, s)) = gamma ((i.val : ℝ) + s) := by
    obtain ⟨ht, hcur, aeH, _, lB, adg6⟩ := ad6 i q s hs
    have hz : (q, s) ∈ (e i).source := by
      rw [hsource i]
      exact ⟨mem_univ _, by constructor <;> linarith [hs.1, hs.2]⟩
    by_cases hs0 : 0 ≤ s
    · rw [hp i (hcur.mpr hs0)]
      simp only [phi, (e i).left_inv hz, lB]
    · rw [hp (i - 1) (aeH.mpr (le_of_not_ge hs0))]
      change gamma (((i - 1).val : ℝ) +
        (D (i - 1) ((e (i - 1)).symm (e i (q, s)))).2) = _
      rw [adg6]
      fin_cases i <;> norm_num [Fin.sub_def]
      · rw [show (2 : ℝ) + (1 + s) = s + 3 by ring, p8]
      · congr 1
        ring
  have ao4 (i : Fin 3) {x : M} (hx : x ∈ K i) {t : ℝ}
      (ht : t = 0 ∨ t = 1) (hv : phi i x = t) :
      x ∈ range (fun q : aZ => e i (q, t)) := by
    let z := (e i).symm x
    have hz : D i z = (z.1, t) := Prod.ext (aTm i z).1 hv
    have hfix : D i (z.1, t) = (z.1, t) := by
      rcases ht with rfl | rfl
      · exact (nT i z.1).1
      · exact (nT i z.1).2
    have heq : z = (z.1, t) := (D i).injective (hz.trans hfix.symm)
    refine ⟨z.1, ?_⟩
    change e i (z.1, t) = x
    rw [← heq]
    exact (e i).right_inv (aWm i hx)
  have rSK (i : Fin 3) : projection ⁻¹' {gamma (i.val : ℝ)} = S i := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hchoose x
      have hv := jw j hj
      have zW : gamma ((j.val : ℝ) + phi j x) = gamma (i.val : ℝ) := (hp j hj).symm.trans hx
      have hval := rSH
        (show (j.val : ℝ) + phi j x ∈ Icc (0 : ℝ) 3 by
          constructor <;> linarith [(dtV j).1, (dtV j).2, hv.1, hv.2])
        ⟨(dtV i).1, (dtV i).2.trans (by norm_num)⟩ zW
      have hcases : (j = i ∧ phi j x = 0) ∨ (j + 1 = i ∧ phi j x = 1) := by
        rcases hval with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
          fin_cases i <;> fin_cases j <;> norm_num [Fin.add_def] at h hv ⊢
        all_goals try norm_num at h'
        all_goals linarith only [h, hv.1, hv.2]
      rcases hcases with ⟨rfl, hz⟩ | ⟨hji, hz⟩
      · exact ao4 j hj (Or.inl rfl) hz
      · have hx' := ao4 j hj (Or.inr rfl) hz
        rw [fq j, hji] at hx'
        exact hx'
    · rintro ⟨q, rfl⟩
      have hx : e i (q, 0) ∈ K i := ⟨(q, 0), hzero q, rfl⟩
      change projection (e i (q, 0)) = gamma (i.val : ℝ)
      rw [hp i hx, rSI, add_zero]
  have adg7 (i : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
      {x : M} (hx : projection x = gamma ((i.val : ℝ) + s)) :
      x ∈ K i ∧ phi i x = s := by
    obtain ⟨j, hj⟩ := hchoose x
    have hv := jw j hj
    have zW := rSH
      (show (j.val : ℝ) + phi j x ∈ Icc (0 : ℝ) 3 by
        constructor <;> linarith [(dtV j).1, (dtV j).2, hv.1, hv.2])
      (show (i.val : ℝ) + s ∈ Icc (0 : ℝ) 3 by
        constructor <;> linarith [(dtV i).1, (dtV i).2, hs.1, hs.2])
      ((hp j hj).symm.trans hx)
    have hreal : (j.val : ℝ) + phi j x = (i.val : ℝ) + s := by
      rcases zW with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · linarith [(dtV i).2, hs.2]
      · linarith [(dtV i).1, hs.1]
    have hji : j = i := by
      fin_cases i <;> fin_cases j <;> norm_num at hreal hv hs ⊢ <;>
        linarith only [hreal, hv.1, hv.2, hs.1, hs.2]
    subst j
    exact ⟨hj, by linarith⟩
  have rSL (a b v : ℝ) (hab : a < b) (hlen : b < a + 3)
      (E : Qa e8 M)
      (bWQ : E.source = univ ×ˢ Ioo a b)
      (hEs : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ E E.source)
      (hEi : Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ E.symm E.target)
      (adg8 : ∀ (q : aZ) (s : ℝ), s ∈ Ioo a b →
        projection (E (q, s)) = gamma (v + s)) :
      ∃ W : Set auS, IsOpen W ∧
        (∀ s ∈ Ioo a b, gamma (v + s) ∈ W) ∧
        ∃ j : Qa M (aZ × auS),
          j.source = E.target ∧ j.target = univ ×ˢ W ∧
          Qf (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ j j.source ∧
          Qf ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ j.symm j.target ∧
          ∀ x ∈ j.source, (j x).2 = projection x := by
    obtain ⟨c0, adg9, _, adha, i5y, eC4⟩ :=
      adgO 3 (by norm_num) (v + a) (v + b)
        (by linarith) (by linarith)
    let A := (Homeomorph.addLeft v).toOpenPartialHomeomorph
    let c := A.trans c0
    have bmz : c.source = Ioo a b := by
      ext s
      change (s ∈ univ ∧ v + s ∈ c0.source) ↔ s ∈ Ioo a b
      rw [adg9]
      simp only [mem_univ, true_and, mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have rSM (s : ℝ) : c s = gamma (v + s) := adha (v + s)
    have hcs : Qf 𝓘(ℝ, ℝ) (𝓡 1) ∞ c c.source :=
      i5y.comp (contMDiff_const.add contMDiff_id).contMDiffOn (fun _ hz => hz.2)
    have hci : Qf (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm c.target := by
      exact contMDiff_const.contMDiffOn.neg.add (eC4.mono (fun _ hz => hz.1))
    let B := (OpenPartialHomeomorph.refl aZ).prod c
    have bBJ : B.source = E.source := by
      change univ ×ˢ c.source = E.source
      rw [bmz, bWQ]
    have hBs : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞
        B B.source := contMDiff_id.contMDiffOn.prodMap hcs
    have hBi : Qf ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        B.symm B.target := contMDiff_id.contMDiffOn.prodMap hci
    let j := E.symm.trans B
    have ieA : j.source = E.target := by
      apply inter_eq_left.mpr
      intro x hx
      exact bBJ.symm ▸ E.map_target hx
    have d76 : j.target = univ ×ˢ c.target := by
      change B.target ∩ B.symm ⁻¹' E.source = B.target
      apply inter_eq_left.mpr
      intro y hy
      exact bBJ ▸ B.map_target hy
    refine ⟨c.target, c.open_target, ?_, j, ieA, d76, ?_, ?_, ?_⟩
    · intro s hs
      rw [← rSM]
      exact c.map_source (bmz.symm ▸ hs)
    · exact hBs.comp (hEi.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
    · exact hEs.comp (hBi.mono (fun _ hy => hy.1)) (fun _ hy => hy.2)
    · intro x hx
      have hxt : x ∈ E.target := ieA ▸ hx
      have hz : E.symm x ∈ univ ×ˢ Ioo a b := bWQ ▸ E.map_target hxt
      change c (E.symm x).2 = projection x
      rw [rSM, ← adg8 (E.symm x).1 (E.symm x).2 hz.2]
      exact congrArg projection (E.right_inv hxt)
  have adhb (i : Fin 3) :
      ∃ W : Set auS, IsOpen W ∧ gamma (i.val : ℝ) ∈ W ∧
        ∃ j : Qa M (aZ × auS),
          j.target = univ ×ˢ W ∧
          Qf (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ j j.source ∧
          Qf ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ j.symm j.target ∧
          (∀ x ∈ j.source, (j x).2 = projection x) ∧
          projection ⁻¹' {gamma (i.val : ℝ)} ⊆ j.source := by
    let U : Set e8 := univ ×ˢ Ioo (-delta) delta
    have hU : U ⊆ (e i).source := by
      intro z hz
      rw [hsource i]
      exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    let E := (e i).restrOpen U (isOpen_univ.prod isOpen_Ioo)
    have hEs : E.source = U := inter_eq_right.mpr hU
    obtain ⟨W, hW, gTl, j, hjs, hjt, i5w, nqT, nqU⟩ :=
      rSL (-delta) delta (i.val : ℝ) (by linarith) (by linarith) E hEs
        ((hsmooth i).1.mono (fun _ hz => hz.1))
        ((hsmooth i).2.mono (fun _ hz => hz.1)) (fun q _ hs => z8 i q hs)
    refine ⟨W, hW, ?_, j, hjt, i5w, nqT, nqU, ?_⟩
    · simpa using gTl 0 ⟨by linarith, hd⟩
    · intro x hx
      rw [rSK i] at hx
      obtain ⟨q, rfl⟩ := hx
      rw [hjs]
      exact E.map_source (hEs.symm ▸ ⟨mem_univ _, by constructor <;> linarith⟩)
  have adhc (i : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ W : Set auS, IsOpen W ∧ gamma ((i.val : ℝ) + s) ∈ W ∧
        ∃ j : Qa M (aZ × auS),
          j.target = univ ×ˢ W ∧
          Qf (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ j j.source ∧
          Qf ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ j.symm j.target ∧
          (∀ x ∈ j.source, (j x).2 = projection x) ∧
          projection ⁻¹' {gamma ((i.val : ℝ) + s)} ⊆ j.source := by
    let U : Set e8 := univ ×ˢ Ioo (0 : ℝ) 1
    let G := (D i).symm.toHomeomorph.toOpenPartialHomeomorph.trans (e i)
    have dmr (z : e8) (hz : z ∈ U) : (D i).symm z ∈ U := by
      have heq := (aJO i).2.2.1
      change z ∈ univ ×ˢ Ioo (0 : ℝ) 1 at hz
      rw [← heq] at hz
      obtain ⟨y, hy, a0u⟩ := hz
      simpa only [← a0u, Diffeomorph.symm_apply_apply] using hy
    have hU : U ⊆ G.source := by
      intro z hz
      exact ⟨mem_univ _, bth i ⟨mem_univ _, (dmr z hz).2.1.le,
        (dmr z hz).2.2.le⟩⟩
    let E := G.restrOpen U (isOpen_univ.prod isOpen_Ioo)
    have hEs : E.source = U := inter_eq_right.mpr hU
    have hEsm : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ E E.source :=
      (hsmooth i).1.comp (D i).symm.contMDiff.contMDiffOn (fun _ hz => hz.1.2)
    have hEim : Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ E.symm E.target :=
      (D i).contMDiff.comp_contMDiffOn ((hsmooth i).2.mono (fun _ hz => hz.1.1))
    have hEf (q : aZ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        projection (E (q, t)) = gamma ((i.val : ℝ) + t) := by
      have hz : (D i).symm (q, t) ∈ C :=
        ⟨mem_univ _, (dmr (q, t) ⟨mem_univ _, ht⟩).2.1.le,
          (dmr (q, t) ⟨mem_univ _, ht⟩).2.2.le⟩
      have hx : E (q, t) ∈ K i := ⟨(D i).symm (q, t), hz, rfl⟩
      rw [hp i hx]
      change gamma ((i.val : ℝ) + (D i ((e i).symm (e i ((D i).symm (q, t))))).2) = _
      rw [(e i).left_inv (bth i hz), (D i).apply_symm_apply]
    obtain ⟨W, hW, gTl, j, hjs, hjt, i5w, nqT, nqU⟩ :=
      rSL 0 1 (i.val : ℝ) (by norm_num) (by norm_num) E hEs hEsm hEim hEf
    refine ⟨W, hW, gTl s hs, j, hjt, i5w, nqT, nqU, ?_⟩
    intro x hx
    obtain ⟨hxK, hv⟩ := adg7 i hs hx
    let z := D i ((e i).symm x)
    have hz : z ∈ U := by
      refine ⟨mem_univ _, ?_⟩
      change phi i x ∈ Ioo (0 : ℝ) 1
      rw [hv]
      exact hs
    have hzx : E z = x := by
      change e i ((D i).symm (D i ((e i).symm x))) = x
      rw [(D i).symm_apply_apply]
      exact (e i).right_inv (aWm i hxK)
    rw [hjs, ← hzx]
    exact E.map_source (hEs.symm ▸ hz)
  have abp (b : auS) :
      ∃ W : Set auS, IsOpen W ∧ b ∈ W ∧
        ∃ j : Qa M (aZ × auS),
          j.target = univ ×ˢ W ∧
          Qf (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ j j.source ∧
          Qf ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ j.symm j.target ∧
          (∀ x ∈ j.source, (j x).2 = projection x) ∧
          projection ⁻¹' {b} ⊆ j.source := by
    obtain ⟨t, ht, htb⟩ := AddCircle.eq_coe_Ico (J.symm b)
    have hgb : gamma t = b := by rw [← kN, htb, J.apply_symm_apply]
    have hsplit : ∃ i : Fin 3, ∃ s ∈ Ico (0 : ℝ) 1, t = (i.val : ℝ) + s := by
      by_cases ht1 : t < 1
      · exact ⟨0, t, ⟨ht.1, ht1⟩, by simp⟩
      by_cases ht2 : t < 2
      · refine ⟨1, t - 1, ⟨by linarith, by linarith⟩, ?_⟩
        norm_num
      · refine ⟨2, t - 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        norm_num
    obtain ⟨i, s, hs, rfl⟩ := hsplit
    rw [← hgb]
    by_cases hs0 : s = 0
    · simpa only [hs0, add_zero] using adhb i
    · exact adhc i ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
  have hps : ContMDiff (𝓡 3) (𝓡 1) ∞ projection := by
    intro x
    obtain ⟨W, _, _, j, _, hjs, _, kJ, aiS⟩ := abp (projection x)
    have hx : x ∈ j.source := aiS rfl
    have hon : Qf (𝓡 3) (𝓡 1) ∞ projection j.source :=
      (contMDiff_snd.comp_contMDiffOn hjs).congr (fun y hy => (kJ y hy).symm)
    exact hon.contMDiffAt (j.open_source.mem_nhds hx)
  have hsurj : Function.Surjective projection := by
    intro b
    obtain ⟨W, _, hb, j, hjt, _, _, kJ, _⟩ := abp b
    let q : aZ := Classical.choice
      ((NormedSpace.sphere_nonempty (x := (0 : Qb ℝ (Fin 3))) (r := 1)).mpr
        zero_le_one).coe_sort
    have hy : (q, b) ∈ j.target := hjt.symm ▸ ⟨mem_univ q, hb⟩
    refine ⟨j.symm (q, b), ?_⟩
    rw [← kJ _ (j.map_target hy), j.right_inv hy]
  refine ⟨projection, hps.continuous, hsurj, hps, ?_, rSK⟩
  intro b
  obtain ⟨W, hW, hb, j, hjt, hjs, hji, kJ, aiS⟩ := abp b
  obtain ⟨V, hV, hbV, _, T, hTs, hTt, noF, hTim, nbd⟩ :=
    adhg projection hps.continuous j W hW hjt
      hjs hji kJ hb aiS
  exact ⟨V, hV, hbV, T, hTs, hTt, noF, hTim, nbd⟩
end PoincareMT.M25
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
private instance i7g : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
theorem adnR
    (dAu : kxS) : cgn := by
  intro f
  obtain ⟨v, hv⟩ :=
    (NormedSpace.sphere_nonempty (x := (0 : E3)) (r := 1)).2 zero_le_one
  let p : aZ := ⟨v, hv⟩
  obtain ⟨A, N, k, U, hN, hN0, hN1, hU, hp, hfix⟩ :=
    adnH p f
  obtain ⟨J, hJ, _, hJ0, hJ1⟩ :=
    adnS dAu p k hU hp hfix
  let I (t : ℝ) := (J (1 - t)).trans (N t)
  have ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 1 - t) :=
    (contDiff_const.sub contDiff_id).contMDiff
  have adnT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × aZ => J (1 - q.1) q.2) :=
    hJ.comp ((ha.comp contMDiff_fst).prodMk contMDiff_snd)
  have hI : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × aZ => I q.1 q.2) :=
    hN.comp (contMDiff_fst.prodMk adnT)
  refine ⟨{
    isometry := A
    isotopy := fun t x => I t x
    jCf := hI
    jCg := fun t => ⟨I t, fun _ => rfl⟩
    jCh := ?_
    ie6 := ?_ }⟩
  · intro x
    change N 0 (J (1 - 0) x) = azv A x
    rw [sub_zero, hJ1 1 le_rfl, hN0]
  · intro x
    change N 1 (J (1 - 1) x) = f x
    rw [sub_self, hJ0 0 le_rfl, hN1]
end PoincareMT.M25.abJ
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem Saddle.af4.j7W
    (T : Qa (S1 × Real) S2) (h physical : S2 → Real)
    {c : Real} (hs : ∀ q : S1, (q, c) ∈ T.source)
    (ju : ∀ q t, (q, t) ∈ T.source → h (T (q, t)) = t)
    (acP : ∀ q : S1, h =ᶠ[𝓝 (T (q, c))] physical) :
    ∃ ε : Real, 0 < ε ∧
      univ ×ˢ Icc (c - ε) (c + ε) ⊆ T.source ∧
      ∀ q t, t ∈ Icc (c - ε) (c + ε) → physical (T (q, t)) = t := by
  have iJ : ∀ᶠ t in 𝓝 c, ∀ q : S1,
      (q, t) ∈ T.source ∧ h (T (q, t)) = physical (T (q, t)) := by
    have hh := (isCompact_univ : Qh (univ : Set S1)).eventually_forall_of_forall_eventually
      (x₀ := c) (P := fun t q =>
        (q, t) ∈ T.source ∧ h (T (q, t)) = physical (T (q, t))) (by
          intro q _
          have hswap : ContinuousAt (Prod.swap : Real × S1 → S1 × Real) (c, q) :=
            continuous_swap.continuousAt
          have lC : ContinuousAt (fun z : Real × S1 => T (z.2, z.1)) (c, q) :=
            (T.continuousAt (hs q)).comp (f := Prod.swap) hswap
          have hsource : ∀ᶠ z : Real × S1 in 𝓝 (c, q), (z.2, z.1) ∈ T.source :=
            hswap.preimage_mem_nhds (T.open_source.mem_nhds (hs q))
          exact hsource.and (lC.eventually (acP q)))
    simpa only [mem_univ, forall_const] using hh
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp iJ
  have cQ {t : Real} (ht : t ∈ Icc (c - δ / 2) (c + δ / 2)) : t ∈ ball c δ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨δ / 2, half_pos hδ, ?_, ?_⟩
  · rintro ⟨q, t⟩ ⟨_, ht⟩
    exact (bxD (cQ ht) q).1
  · intro q t ht
    obtain ⟨hsource, heq⟩ := bxD (cQ ht) q
    exact heq.symm.trans (ju q t hsource)
namespace adw
variable {v : E3} {g : S2 → E3} {B : Set Real}
  {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
theorem aUX.j7X
    (A : aUX D C h a b) (hab : a ≤ b) (hDb : D.center ≤ b)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    ∃ ε : Real, 0 < ε ∧
      univ ×ˢ Icc (b - ε) (b + ε) ⊆ A.chart.source ∧
      ∀ q t, t ∈ Icc (b - ε) (b + ε) → inner Real v (g (A.chart (q, t))) = t := by
  apply Saddle.af4.j7W A.chart h
    (fun p => inner Real v (g p))
  · intro q
    rw [A.source]
    exact ⟨mem_univ _, by linarith [A.avI], by linarith [A.avI]⟩
  · intro q t ht
    exact A.height q t ((A.source ▸ ht).2)
  · intro q
    exact acP _ (A.retained (mem_image_of_mem A.chart ⟨mem_univ _, hDb, le_rfl⟩))
theorem blD.j7X
    (A : blD D C h a b) (hab : a ≤ b) (haD : a ≤ D.center)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    ∃ ε : Real, 0 < ε ∧
      univ ×ˢ Icc (a - ε) (a + ε) ⊆ A.chart.source ∧
      ∀ q t, t ∈ Icc (a - ε) (a + ε) → inner Real v (g (A.chart (q, t))) = t := by
  apply Saddle.af4.j7W A.chart h
    (fun p => inner Real v (g p))
  · intro q
    rw [A.source]
    exact ⟨mem_univ _, by linarith [A.reflected.avI],
      by linarith [A.reflected.avI]⟩
  · intro q t ht
    exact A.height q t ((A.source ▸ ht).2)
  · intro q
    apply acP _ (A.retained ?_)
    rw [A.cnr]
    exact mem_image_of_mem A.chart ⟨mem_univ _, le_rfl, haD⟩
theorem axt.qwR
    (ends : axt v g B C) (D : adw v g B)
    (hD : D ∈ ends.caps) (hDb : D.center < ends.adT) :
    ∃ ε : Real, 0 < ε ∧
      univ ×ˢ Icc (ends.adT - ε) (ends.adT + ε) ⊆
        (ends.lower D hD hDb).chart.source ∧
      ∀ q t, t ∈ Icc (ends.adT - ε) (ends.adT + ε) →
        inner Real v (g ((ends.lower D hD hDb).chart (q, t))) = t :=
  (ends.lower D hD hDb).j7X ends.eYA.le hDb.le
    ends.cUo
theorem axt.qwS
    (ends : axt v g B C) (D : adw v g B)
    (hD : D ∈ ends.caps) (haD : ends.adM < D.center) :
    ∃ ε : Real, 0 < ε ∧
      univ ×ˢ Icc (ends.adM - ε) (ends.adM + ε) ⊆
        (ends.upper D hD haD).chart.source ∧
      ∀ q t, t ∈ Icc (ends.adM - ε) (ends.adM + ε) →
        inner Real v (g ((ends.upper D hD haD).chart (q, t))) = t :=
  (ends.upper D hD haD).j7X ends.eYB.le haD.le
    ends.cUo
end adw
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw.blD
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
  {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
def bGK (A : blD D C h a b) (c : Real) : Set S2 :=
  (D.chart '' closedBall 0 1) ∪ A.chart '' (univ ×ˢ Icc c D.center)
theorem mrh (A : blD D C h a b) (c : Real) :
    A.bGK c = A.reflected.bGK (-c) := by
  unfold bGK aUX.bGK
  rw [A.qwT]
  rfl
end Poincare.Manifold.kG.adw.blD
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw.axt
private abbrev E3 := Qb Real (Fin 3)
private abbrev S1 := sphere (0 : Qb Real (Fin 2)) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem qAz
    {ι : Type*} [Finite ι] (f : ι → S1 → S2) (hf : ∀ i, Continuous (f i))
    (hinj : Injective (fun z : ι × S1 => f z.1 z.2))
    {L : Set S2} (hcover : (⋃ i, range (f i)) = L)
    (i : ι) {p : S2} (hp : p ∈ range (f i)) :
    range (f i) = connectedComponentIn L p := by
  classical
  let R : Set S2 := ⋃ j : {j : ι // j ≠ i}, range (f j)
  have hR : IsClosed R :=
    isClosed_iUnion_of_finite (fun j => (isCompact_range (hf j)).isClosed)
  have hdisjoint : Disjoint (range (f i)) R := by
    apply disjoint_left.mpr
    rintro x ⟨q, hq⟩ hx
    obtain ⟨j, z, hz⟩ := by simpa only [R, mem_iUnion, mem_range] using hx
    exact j.property ((congrArg Prod.fst
      (hinj (a₁ := (i, q)) (a₂ := (j.1, z)) (hq.trans hz.symm))).symm)
  have hsub : range (f i) ⊆ L := fun x hx =>
    hcover.subset (mem_iUnion.mpr ⟨i, hx⟩)
  have hLR : L ⊆ range (f i) ∪ R := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover.superset hx)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  apply Subset.antisymm
  · exact (isPreconnected_range (hf i)).subset_connectedComponentIn hp hsub
  · have aqU := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (x := p) (F := L))
      (range (f i)) R (isCompact_range (hf i)).isClosed hR
      ((connectedComponentIn_subset L p).trans hLR)
      (by rw [hdisjoint.inter_eq, inter_empty])
    rcases aqU with hleft | hright
    · exact hleft
    · exact False.elim (disjoint_left.mp hdisjoint hp
        (hright (mem_connectedComponentIn (hsub hp))))
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
theorem zWR
    (A : axt v g B C) (i : A.aE1)
    {p : S2} (hp : p ∈ range (A.bhT i)) :
    range (A.bhT i) =
      connectedComponentIn {q | inner Real v (g q) = A.adT} p :=
  qAz A.bhT
    (fun j => (A.eeN j).1.continuous)
    A.gN2 A.ezM i hp
theorem zWT
    (A : axt v g B C) (i : A.aLu)
    {p : S2} (hp : p ∈ range (A.bt5 i)) :
    range (A.bt5 i) =
      connectedComponentIn {q | inner Real v (g q) = A.adM} p :=
  qAz A.bt5
    (fun j => (A.j59 j).1.continuous)
    A.j7V A.gNX i hp
end Poincare.Manifold.kG.adw.axt
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
open Poincare.Geometry.Euclidean
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
private def mrO
    {g' : S2 → E3} {B' : Set Real}
    {D : adw v g B} {D' : adw v g' B'}
    (hc : D'.chart = D.chart) (hz : D'.center = D.center) (hs : D'.scale = D.scale)
    (hh : ∀ q, inner Real v (g' q) = inner Real v (g q))
    {h : S2 → Real} {a b : Real} (A : aUX D C h a b) :
    aUX D' C h a b where
  delta := A.delta
  avI := A.avI
  chart := A.chart
  source := A.source
  smooth := A.smooth
  bru := A.bru
  height := A.height
  boundary := by simpa only [hz, hc] using A.boundary
  retained := by simpa only [hz] using A.retained
  interior := by simpa only [hz] using A.interior
  by4 := by
    intro q t ht
    rw [hh]
    exact A.by4 q t (hz ▸ ht)
  component := by simpa only [hc] using A.component
  b7p := hs ▸ A.b7p
private def iHS {D : adw v g B}
    {h : S2 → Real} {a b : Real} (A : blD D C h a b) :
    aUX D.a0a C (fun q => -h q) (-b) (-a) :=
  mrO (D := D.reflected) (D' := D.a0a)
    rfl rfl rfl (fun _ => rfl) A.reflected
private def iHT {D : adw v g B}
    {h : S2 → Real} {a b : Real} (A : aUX D C h a b) :
    blD D.a0a C (fun q => -h q) (-b) (-a) where
  reflected := {
    delta := A.delta
    avI := A.avI
    chart := A.chart
    source := by simpa only [neg_neg] using A.source
    smooth := A.smooth
    bru := A.bru
    height := by simpa only [neg_neg] using A.height
    boundary := by simpa only [reflected, a0a, neg_neg] using A.boundary
    retained := by simpa only [reflected, a0a, neg_neg] using A.retained
    interior := by simpa only [reflected, a0a, neg_neg] using A.interior
    by4 := by
      intro q t ht
      simpa only [comp_apply, aWU, neg_neg] using
        A.by4 q t (by simpa only [reflected, a0a, neg_neg] using ht)
    component := by simpa only [reflected, a0a, neg_neg] using A.component
    b7p := by simpa only [reflected, a0a, neg_neg] using A.b7p }
private theorem mrP {D : adw v g B}
    {h : S2 → Real} {a b : Real} (A : blD D C h a b) :
    (iHS A).region = A.region := rfl
private theorem mrQ {D : adw v g B}
    {h : S2 → Real} {a b : Real} (A : aUX D C h a b) :
    (iHT A).region = A.region := by
  change A.chart '' (univ ×ˢ Icc (- -D.center) (- -b)) = A.region
  simp only [neg_neg, aUX.region]
namespace axt
theorem zDR (A : axt v g B C) (hv : ‖v‖ = 1) :
    ∃ R : axt v (arS hv ∘ g) (Neg.neg '' B) C,
      R.caps = A.caps.map (fun D => D.a0a) ∧
      R.height = (fun q => -A.height q) ∧
      R.lowerBound = -A.upperBound ∧ R.adT = -A.adM ∧
      R.adM = -A.adT ∧ R.upperBound = -A.lowerBound ∧
      Nonempty (R.aE1 ≃ A.aLu) ∧
      Nonempty (R.aLu ≃ A.aE1) ∧
      Nat.card R.aE1 = Nat.card A.aLu ∧
      Nat.card R.aLu = Nat.card A.aE1 := by
  classical
  let LR : List (adw v (arS hv ∘ g) (Neg.neg '' B)) :=
    A.caps.map (fun D => D.a0a)
  have jG (D) (hD : D ∈ LR) (hz : D.center < -A.adM) :
      ∃ L : aUX D C (fun q => -A.height q) (-A.upperBound) (-A.adM),
        ∃ E, ∃ hE : E ∈ A.caps, ∃ hEz : A.adM < E.center,
          E.a0a = D ∧ L.region = (A.upper E hE hEz).region := by
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    have hEz : A.adM < E.center := neg_lt_neg_iff.mp hz
    exact ⟨iHS (A.upper E hE hEz), E, hE, hEz, rfl,
      mrP _⟩
  choose lower jG using jG
  have j4 (D) (hD : D ∈ LR) (hz : -A.adT < D.center) :
      ∃ L : blD D C (fun q => -A.height q) (-A.adT) (-A.lowerBound),
        ∃ E, ∃ hE : E ∈ A.caps, ∃ hEz : E.center < A.adT,
          E.a0a = D ∧ L.region = (A.lower E hE hEz).region := by
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    have hEz : E.center < A.adT := neg_lt_neg_iff.mp hz
    exact ⟨iHT (A.lower E hE hEz), E, hE, hEz, rfl,
      mrQ _⟩
  choose upper j4 using j4
  have gy8 (D) (hD : D ∈ A.caps) (hz : A.adM < D.center) :
      (lower D.a0a (List.mem_map.mpr ⟨D, hD, rfl⟩)
        (neg_lt_neg hz)).region = (A.upper D hD hz).region := by
    obtain ⟨E, hE, hEz, heq, hreg⟩ := jG D.a0a
      (List.mem_map.mpr ⟨D, hD, rfl⟩) (neg_lt_neg hz)
    have he : E = D := fq7 hv heq
    subst E
    exact hreg
  have fq8 (D) (hD : D ∈ A.caps) (hz : D.center < A.adT) :
      (upper D.a0a (List.mem_map.mpr ⟨D, hD, rfl⟩)
        (neg_lt_neg hz)).region = (A.lower D hD hz).region := by
    obtain ⟨E, hE, hEz, heq, hreg⟩ := j4 D.a0a
      (List.mem_map.mpr ⟨D, hD, rfl⟩) (neg_lt_neg hz)
    have he : E = D := fq7 hv heq
    subst E
    exact hreg
  let R : axt v (arS hv ∘ g) (Neg.neg '' B) C := {
    caps := LR
    eYt := by
      rw [List.pairwise_map]
      exact A.eYt
    ezJ := by
      rw [A.ezJ]
      congr 1
      ext q
      simp only [mem_iUnion, LR, List.mem_map]
      constructor
      · rintro ⟨D, hD, hq⟩
        exact ⟨D.a0a, ⟨D, hD, rfl⟩, hq⟩
      · rintro ⟨_, ⟨D, hD, rfl⟩, hq⟩
        exact ⟨D, hD, hq⟩
    height := fun q => -A.height q
    dsc := A.dsc.neg
    cUo := by
      intro q hq
      filter_upwards [A.cUo q hq] with x hx
      simp only [comp_apply, aWU, hx]
    lowerBound := -A.upperBound
    adT := -A.adM
    adM := -A.adT
    upperBound := -A.lowerBound
    eYA := neg_lt_neg A.eYB
    bwz := neg_lt_neg A.bwz
    eYB := neg_lt_neg A.eYA
    fq9 := fun q hq =>
      ⟨neg_lt_neg (A.fq9 q hq).2, neg_lt_neg (A.fq9 q hq).1⟩
    lower := lower
    upper := upper
    gN6 := by
      intro D hD hz E hE hw hne
      obtain ⟨D₀, hD₀, hz₀, rfl, hrD⟩ := jG D hD hz
      obtain ⟨E₀, hE₀, hw₀, rfl, hrE⟩ := jG E hE hw
      rw [hrD, hrE]
      exact A.gN7 D₀ hD₀ hz₀ E₀ hE₀ hw₀ (fun heq => hne (congrArg _ heq))
    gN7 := by
      intro D hD hz E hE hw hne
      obtain ⟨D₀, hD₀, hz₀, rfl, hrD⟩ := j4 D hD hz
      obtain ⟨E₀, hE₀, hw₀, rfl, hrE⟩ := j4 E hE hw
      rw [hrD, hrE]
      exact A.gN6 D₀ hD₀ hz₀ E₀ hE₀ hw₀ (fun heq => hne (congrArg _ heq))
    ezX := by
      ext q
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Iic, neg_le_neg_iff]
      constructor
      · rintro ⟨D, hD, hz, hq⟩
        obtain ⟨E, hE, hEz, rfl, hr⟩ := jG D hD hz
        exact A.ezY.subset (mem_iUnion_of_mem E (mem_iUnion_of_mem hE
          (mem_iUnion_of_mem hEz (hr ▸ hq))))
      · intro hq
        obtain ⟨D, hD, hz, hq⟩ := by
          simpa only [mem_iUnion] using A.ezY.superset hq
        exact ⟨D.a0a, List.mem_map.mpr ⟨D, hD, rfl⟩,
          neg_lt_neg hz, (gy8 D hD hz).symm ▸ hq⟩
    ezY := by
      ext q
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Ici, neg_le_neg_iff]
      constructor
      · rintro ⟨D, hD, hz, hq⟩
        obtain ⟨E, hE, hEz, rfl, hr⟩ := j4 D hD hz
        exact A.ezX.subset (mem_iUnion_of_mem E (mem_iUnion_of_mem hE
          (mem_iUnion_of_mem hEz (hr ▸ hq))))
      · intro hq
        obtain ⟨D, hD, hz, hq⟩ := by
          simpa only [mem_iUnion] using A.ezX.superset hq
        exact ⟨D.a0a, List.mem_map.mpr ⟨D, hD, rfl⟩,
          neg_lt_neg hz, (fq8 D hD hz).symm ▸ hq⟩
    ezN := by
      intro D hD
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
      rcases A.ezN E hE with hl | hu
      · exact Or.inr (neg_lt_neg hl)
      · exact Or.inl (neg_lt_neg hu)
    iHU := by
      intro D hD q hq hh
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
      rw [qrR] at hh
      filter_upwards [A.iHU E hE q hq hh] with x hx
      simp only [comp_apply, aWU, hx] }
  have eL : A.aLu ≃ R.aE1 := Equiv.ofBijective
    (fun i => ⟨⟨i.1.1.a0a, List.mem_map.mpr ⟨i.1.1, i.1.2, rfl⟩⟩,
      neg_lt_neg i.2⟩) (by
      constructor
      · intro i j hij
        apply Subtype.ext
        apply Subtype.ext
        exact fq7 hv (congrArg (fun i => i.1.1) hij)
      · rintro ⟨⟨D, hD⟩, hz⟩
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
        refine ⟨⟨⟨E, hE⟩, neg_lt_neg_iff.mp hz⟩, ?_⟩
        rfl)
  have eU : A.aE1 ≃ R.aLu := Equiv.ofBijective
    (fun i => ⟨⟨i.1.1.a0a, List.mem_map.mpr ⟨i.1.1, i.1.2, rfl⟩⟩,
      neg_lt_neg i.2⟩) (by
      constructor
      · intro i j hij
        apply Subtype.ext
        apply Subtype.ext
        exact fq7 hv (congrArg (fun i => i.1.1) hij)
      · rintro ⟨⟨D, hD⟩, hz⟩
        obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
        refine ⟨⟨⟨E, hE⟩, neg_lt_neg_iff.mp hz⟩, ?_⟩
        rfl)
  exact ⟨R, rfl, rfl, rfl, rfl, rfl, rfl, ⟨eL.symm⟩, ⟨eU.symm⟩,
    Nat.card_congr eL.symm, Nat.card_congr eU.symm⟩
end axt
end Poincare.Manifold.kG.adw
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.cjg
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {D : a9E step K j R Rim}
  {a b : K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjg D a b W ε)
theorem mWj
    (hW : W ∩ D.cMB ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.fixed.space) (hvJ : v ∈ interior N.support.space)
    (hzero : (N.coordinates v).2 = 0) :
    ∃ x y : K.space, x ≠ y ∧
      D.endpoint x ∈ N.window.left.source ∧
      D.endpoint y ∈ N.window.right.source ∧
      D.projected x = N.chart.symm v ∧ D.projected y = N.chart.symm v ∧
      N.chart.symm v ∈ N.chart.source ∧ N.chart.symm v ∉ D.cw7 := by
  have hvP : v ∈ N.source.space := (N.bU8.subset hv).1
  have hv0 : v ≠ 0 := by
    intro heq
    exact (N.bU8.subset hv).2 (heq.symm ▸ mem_ball_self N.radius_pos)
  let z := N.chart.symm v
  have hzQ : z ∈ N.chart.source := N.chart.map_target
    (N.aTZ (interior_subset hvJ))
  have hQz : N.chart z = v := N.chart.right_inv
    (N.aTZ (interior_subset hvJ))
  obtain ⟨⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩, _⟩ := N.ayU.subset hvP
  have hyr : (step.projection ∘ step.inclusion) xr = z := by
    have hxQ : N.window.right xr ∈ N.chart.source := hxr.2
    rw [congrFun N.window.arF xr] at hxQ
    apply N.chart.injOn hxQ hzQ
    change N.chart (N.window.right xr) = v at hrv
    rw [congrFun N.window.arF xr] at hrv
    exact hrv.trans hQz.symm
  have hl : z ∈ (step.projection ∘ step.inclusion) ''
      (D.endpoint '' K.space ∩ N.window.left.source) :=
    (N.eih z hzQ).mpr (by rw [hQz]; exact hzero)
  obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := hl
  let x : K.space := ⟨ul, hul⟩
  let y : K.space := ⟨ur, hur⟩
  have hne : x ≠ y := by
    intro heq
    exact N.window.disjoint.ne_of_mem hxl hxr.1
      (hlu.symm.trans ((congrArg D.endpoint (congrArg Subtype.val heq)).trans hru))
  have hxz : D.projected x = z :=
    (congrArg (step.projection ∘ step.inclusion) hlu).trans hly
  have hyz : D.projected y = z :=
    (congrArg (step.projection ∘ step.inclusion) hru).trans hyr
  refine ⟨x, y, hne, hlu.symm ▸ hxl, hru.symm ▸ hxr.1, hxz, hyz, hzQ, ?_⟩
  intro he
  have hzE : z ∈ D.cMB := ⟨he, x,
    ⟨x.property, y, y.property, hxz.trans hyz.symm,
      fun h ↦ hne (Subtype.ext h)⟩, hxz⟩
  have hcenter : z = D.projected a := hW ⟨(N.bc4 hzQ).1, hzE⟩
  exact hv0 (hQz.symm.trans ((congrArg N.chart hcenter).trans N.centered))
theorem mWg
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3)
    (hW : W ∩ D.cMB ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.fixed.space) (hvJ : v ∈ interior N.support.space)
    (hzero : (N.coordinates v).2 = 0) :
    ∃ (x y : K.space) (left right : Qa t.Carrier s.Carrier)
      (T : Qa s.Carrier V3) (coord : V3 ≃L[ℝ] C3),
      D.endpoint x ∈ N.window.left.source ∧ D.endpoint y ∈ N.window.right.source ∧
      D.endpoint x ∈ left.source ∧ D.endpoint y ∈ right.source ∧
      D.projected x = N.chart.symm v ∧ D.projected y = N.chart.symm v ∧
      (left : t.Carrier → s.Carrier) = step.projection ∘ step.inclusion ∧
      (right : t.Carrier → s.Carrier) = step.projection ∘ step.inclusion ∧
      N.chart.symm v ∈ T.source ∧ T (N.chart.symm v) = 0 ∧
      (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
      (∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' K.space ∩ left.source) ↔ (coord (T z)).2 = 0) ∧
      ∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' K.space ∩ right.source) ↔ (coord (T z)).1.1 = 0 := by
  obtain ⟨x, y, hne, hxl, hyr, hxz, hyz, hzQ, hex⟩ :=
    N.mWj hW hv hvJ hzero
  obtain ⟨w, T, horder, hzT, _, aGz, aw1, _, _, hTl, hTr⟩ :=
    D.gVd hcard x.property y.property
      (fun he ↦ hne (Subtype.ext he)) (hxz.trans hyz.symm) (hxz.symm ▸ hex)
      N.chart.source N.chart.open_source (hxz.symm ▸ hzQ)
  have fvY : N.chart.symm v ∈ T.source := hxz ▸ hzT
  have fvZ : T (N.chart.symm v) = 0 := by simpa only [hxz] using aGz
  rcases horder with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨x, y, w.left, w.right, T, cVP.symm,
      hxl, hyr, hx, hy, hxz, hyz, w.aU2, w.arF, fvY, fvZ, aw1,
      hTl, hTr⟩
  · let perm : C3 ≃ₗ[ℝ] C3 :=
      { toFun := fun z ↦ ((z.2, z.1.2), z.1.1)
        invFun := fun z ↦ ((z.2, z.1.2), z.1.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨x, y, w.right, w.left, T,
      cVP.symm.trans perm.toContinuousLinearEquiv,
      hxl, hyr, hx, hy, hxz, hyz, w.arF, w.aU2, fvY, fvZ, aw1,
      hTr, hTl⟩
end Geometry.aaU.cjg
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry PreAbstractSimplicialComplex.afK
open AbstractSimplicialComplex aoI
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem mVI
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hcount : K.aiu = 2) : SimplyConnectedSpace K.space := by
  classical
  obtain ⟨H, hH⟩ := K.iTJ
    hK hpure k9 abz hconn hcount
  have hcv : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i ↦ (convex_Iic 0).affine_preimage (ci2 1 i)
  obtain ⟨b, _⟩ := hH.gU5 (cMf (Or.inl rfl)) hcv
    (c43 (h := 1) (Or.inl rfl))
    (by simp [Module.finrank_prod])
  let : SimplyConnectedSpace (sphere (0 : Fin 3 → ℝ) 1) :=
    ftt.1
  exact b.toHomotopyEquiv.simplyConnectedSpace
open Classical in
theorem abd9
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (gamma : C(sphere (0 : Fin 2 → ℝ) 1, K.space))
    (radial : C(K.space, sphere (0 : Fin 2 → ℝ) 1))
    (hleft : ∀ u, radial (gamma u) = u) : K.aiu ≠ 2 := by
  intro hcount
  let : SimplyConnectedSpace K.space :=
    K.mVI hK hpure hconn abz k9 hcount
  apply PoincareMT.aY.dO.mS3 gamma radial hleft
  exact Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic _ _)
open Classical in
theorem abdY
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (gamma : C(sphere (0 : Fin 2 → ℝ) 1, K.space))
    (radial : C(K.space, sphere (0 : Fin 2 → ℝ) 1))
    (hleft : ∀ u, radial (gamma u) = u) :
    letI : Fintype K.vertices := (K.asy hK).fintype
    let KA := K.lJ.toPreAbstractSimplicialComplex
    K.aiu ≤ 0 ∧
      Module.finrank (ZMod 2) (LinearMap.range (apR KA)) + 2 ≤
        Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) := by
  exact K.mVJ hK hpure hconn abz k9
    number aBt sign hcancel
    (K.abd9 hK hpure hconn abz k9
      gamma radial hleft)
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
variable {A : Set P2} {l r L d : ℝ}
theorem b3v (B : azb l r A) :
    B.outer.boundary ℝ ⊆ A ∧ B.inner.boundary ℝ ⊆ A := by
  constructor
  · intro x hx
    apply B.carrier.symm.subset
    have hf := (B.outer.bJb B.aN9 B.aOa).symm ▸ hx
    refine ⟨by simpa using hf.1, ?_⟩
    intro hi
    exact hf.2 ((B.outer.bF3 B.aN9 B.aOa).symm ▸
      B.nested (subset_closure hi))
  · intro x hx
    apply B.carrier.symm.subset
    have hf := (B.inner.bJb B.aGu B.aGv).symm ▸ hx
    have hc : x ∈ closure B.inner.inside := by simpa using hf.1
    exact ⟨subset_closure (B.nested hc), fun hi ↦ hf.2
      ((B.inner.bF3 B.aGu B.aGv).symm ▸ hi)⟩
theorem mTN (B : azb l r A)
    (hA : A ⊆ {p : P2 | -d < depth L p ∧ depth L p < d}) :
    aeD L d ⊆ B.outer.inside ↔ aeD L d ⊆ B.inner.inside := by
  constructor
  · intro ho x hx
    by_contra hi
    have hc : x ∈ A := B.carrier.symm ▸ ⟨subset_closure (ho hx), hi⟩
    exact (not_lt_of_ge ((a0d L d x).mp hx)) (hA hc).2
  · exact fun hi x hx ↦ B.nested (subset_closure (hi hx))
theorem ehW (B : azb l r A)
    (hA : A ⊆ {p : P2 | -d < depth L p ∧ depth L p < d}) :
    c8 P2 (closure B.outer.inside) (B.outer.boundary ℝ) ∧
    c8 P2 (closure B.inner.inside) (B.inner.boundary ℝ) ∧
    closure B.outer.inside ⊆ interior (aeD L (-d)) ∧
    (aeD L d ⊆ B.inner.inside ∨
      closure B.outer.inside ⊆ {p : P2 | -d < depth L p ∧ depth L p < d}) := by
  obtain ⟨hball, hout, hcase⟩ := dX3 B.outer
    B.aN9 B.aOa (fun x hx ↦
      hA ((b3v B).1 hx))
  refine ⟨hball, B.inner.aK1 B.aGu B.aGv,
    hout, ?_⟩
  exact hcase.imp ((mTN B hA).mp) id
theorem fvB (B : azb l r A)
    {U : Set P2} (hU : IsPreconnected U) (kO : Disjoint U A) :
    U ⊆ B.inner.inside ∨ U ⊆ (closure B.outer.inside)ᶜ := by
  have h := q5e hU isClosed_closure
    (B.nested.trans subset_closure) (by
      simpa only [B.inner.bF3 B.aGu B.aGv,
        ← B.carrier] using kO)
  simpa only [B.inner.bF3 B.aGu B.aGv] using h
theorem mTP {A₀ A₁ : Set P2} {l₀ r₀ l₁ r₁ : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hdis : Disjoint A₀ A₁) :
    closure B₁.outer.inside ⊆ B₀.inner.inside ∨
    closure B₀.outer.inside ⊆ B₁.inner.inside ∨
    Disjoint (closure B₀.outer.inside) (closure B₁.outer.inside) := by
  have hb₀ := (b3v B₀).1
  have hb₁ := (b3v B₁).1
  have hs₀ := fvB B₁
    (B₀.outer.cvZ B₀.aN9 B₀.aOa).isPreconnected
    (hdis.mono_left hb₀)
  have hs₁ := fvB B₀
    (B₁.outer.cvZ B₁.aN9 B₁.aOa).isPreconnected
    (hdis.symm.mono_left hb₁)
  rcases B₀.outer.mTM B₁.outer
      B₀.aN9 B₀.aOa B₁.aN9 B₁.aOa
      (hdis.mono hb₀ hb₁) with hn | hn | hd
  · rcases hs₀ with hi | ho
    · exact Or.inr (Or.inl (B₁.inner.ef8
        B₀.outer B₁.aGu B₁.aGv
        B₀.aN9 B₀.aOa hi))
    · have hx : B₀.outer 0 ∈ closure B₀.outer.inside := by
        exact frontier_subset_closure ((B₀.outer.aDc
          B₀.aN9 B₀.aOa).symm ▸ B₀.outer.aWK 0)
      exact (ho (B₀.outer.aWK 0) (subset_closure (hn hx))).elim
  · rcases hs₁ with hi | ho
    · exact Or.inl (B₀.inner.ef8
        B₁.outer B₀.aGu B₀.aGv
        B₁.aN9 B₁.aOa hi)
    · have hx : B₁.outer 0 ∈ closure B₁.outer.inside :=
        frontier_subset_closure ((B₁.outer.aDc
          B₁.aN9 B₁.aOa).symm ▸ B₁.outer.aWK 0)
      exact (ho (B₁.outer.aWK 0) (subset_closure (hn hx))).elim
  · exact Or.inr (Or.inr hd)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ Topology
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q2 (Icc (-1 : ℝ) 1)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem abcS
    (hS : S.space = source)
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q2, (f x : V3) = h (coordinates x))
    (j : Circle ≃ₜ Q2)
    (g : (V2 × ℝ) → s.Carrier) (hg : e5 s.charts g Cyl)
    (gamma : ∀ b, Circle ≃ₜ Annuli.dY6 b)
    (kN : ∀ b, fF
      (fun t : ℝ ↦ (gamma b ((32 * t : ℝ) : Circle) : V2 × ℝ)) (Icc 0 1))
    (oL : ∀ b z, g (gamma b z) = s.aRB hS b (j z)) :
    ∃ (H : Ann ≃ₜ Cyl) (G : P2 → s.Carrier),
      H.f8 ∧ e5 s.charts G Ann ∧
      (∀ x : Ann, G x = g (H x)) ∧
      (∀ b z, G (ab3 b z) = s.aRB hS b (j z)) ∧
      (∀ (b : Bool) (x : Ann), depth 8 (x : P2) = (if b then 1 else -1) ↔
        (H x : V2 × ℝ).2 = if b then 1 else -1) ∧
      G '' Ann = g '' Cyl ∧
      ∀ Z : Set s.Carrier,
        (∀ x : Cyl, g x ∈ Z ↔ x.val.2 = -1 ∨ x.val.2 = 1) →
        ∀ x : Ann, G x ∈ Z ↔ depth 8 x = -1 ∨ depth 8 x = 1 := by
  let radial : C(Cyl, Circle) :=
    ⟨fun x ↦ j.symm (eDe L retained (s.projection (g x))),
      j.symm.continuous.comp ((eDe L retained).continuous.comp
        (s.projection.continuous.comp hg.continuousOn.domRestrict))⟩
  have hB (b : Bool) : Annuli.dY6 b ⊆ Cyl := fun _ hx ↦ hx.1
  have ads (b : Bool) (z : Circle) :
      radial ⟨gamma b z, hB b (gamma b z).property⟩ = z := by
    change j.symm (eDe L retained (s.projection (g (gamma b z)))) = z
    rw [oL, mTt L retained s hS ae5, j.symm_apply_apply]
  obtain ⟨D, hD, hDv⟩ := Annuli.egG
  have dtB (b : Bool) (x : Ann) :
      depth 8 (x : P2) = (if b then 1 else -1) ↔
        (D x : V2 × ℝ) ∈ Annuli.dY6 b := by
    constructor
    · intro hx
      exact ⟨(D x).property, (hDv x).trans hx⟩
    · intro hx
      exact (hDv x).symm.trans hx.2
  obtain ⟨H, hH, hHv⟩ := mTo D hD
    Annuli.dY6 hB gamma kN dtB radial ads
  have fq := aa94
    H Annuli.dY6 gamma hHv
  have ao2 (b : Bool) (x : Ann) :
      depth 8 (x : P2) = (if b then 1 else -1) ↔
        (H x : V2 × ℝ).2 = if b then 1 else -1 := by
    exact (fq b x).trans
      ⟨fun hx ↦ hx.2, fun hx ↦ ⟨(H x).property, hx⟩⟩
  obtain ⟨p, hp, hpv⟩ := hH
  have mUa := hp
  obtain ⟨K, hK, hKs, _⟩ := mUa
  have hmap : MapsTo p Ann Cyl := by
    intro x hx
    rw [← hpv ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hGp : e5 s.charts (g ∘ p) Ann := by
    have hh := hg.afH K hK (by simpa only [hKs] using hp)
      (fun _ hx ↦ hmap (hKs.subset hx))
    simpa only [hKs] using hh
  have hGv (x : Ann) : (g ∘ p) x = g (H x) := congrArg g (hpv x).symm
  refine ⟨H, g ∘ p, ⟨p, hp, hpv⟩, hGp, hGv, ?_, ao2, ?_, ?_⟩
  · intro b z
    rw [hGv, hHv]
    exact oL b z
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, (hGv ⟨x, hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨H.symm ⟨x, hx⟩, (H.symm ⟨x, hx⟩).property, ?_⟩
      rw [hGv, H.apply_symm_apply]
  · intro Z hZ x
    rw [hGv, hZ]
    exact or_congr (ao2 false x).symm (ao2 true x).symm
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
noncomputable def bnC.radial (P : bnC L retained d) :
    C(P.model.complex.space, Q2) where
  toFun z := eDe L retained (d.stage.projection (P.model.homeomorph.symm z))
  continuous_toFun := (eDe L retained).continuous.comp
    (d.stage.projection.continuous.comp
      (continuous_subtype_val.comp P.model.homeomorph.symm.continuous))
theorem bnC.mTz (P : bnC L retained d)
    (b : Bool) (u : Q2) :
    P.radial ⟨P.parametrization b u, SimplicialComplex.zV
      ((P.bwS b).trans P.model.boundary_le) (P.parametrization b u).property⟩ = u := by
  let N := P.model
  let v := d.stage.aRB d.ayU b u
  have hvN : v ∈ N.region :=
    N.ayI (d.stage.fvw d.ayU b (mem_range_self u))
  have hinv : N.homeomorph.symm ⟨P.parametrization b u,
      SimplicialComplex.zV ((P.bwS b).trans N.boundary_le)
        (P.parametrization b u).property⟩ = ⟨v, hvN⟩ := by
    apply N.homeomorph.injective
    rw [N.homeomorph.apply_symm_apply]
    apply Subtype.ext
    exact (P.mTA b u).trans (N.bnB ⟨v, hvN⟩).symm
  change eDe L retained (d.stage.projection (N.homeomorph.symm _)) = u
  rw [hinv]
  exact mTt L retained d.stage d.ayU d.brW b u
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => (P2 × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
structure bY4 (D : aT0 old i) (L d : ℝ) where
  length_pos : 0 < L
  iG : C3 → X
  source : Fin 2 → Set V2
  collar : ∀ j, _root_.dO.azb L d (source j)
  iG_PL : e5 e iG (_root_.dO.aeU L d)
  iG_interior : MapsTo iG (_root_.dO.aeU L d) (interior R)
  iG_fibers : ∀ z ∈ _root_.dO.aeU L d,
    ∀ w ∈ _root_.dO.aeU L d,
      iG z = iG w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))
  abko : ∀ j, source j ⊆ (D.clips j.castSucc).space
  dhe : ∀ j, source j ⊆ ball 0 1
  abkp : Disjoint (source 0) (source 1)
  b3s : D2 ∩ f ⁻¹' (iG '' _root_.dO.aeU L d) = source 0 ∪ source 1
  middle : ∀ j p, ((collar j).chart p : V2) ∈
    old.pieces (if j = 0 then i else old.mate i) ↔ depth L p = 0
  fvJ : ∀ j, (fun p ↦ ((collar j).chart p : V2)) '' {p | depth L p = 0} =
    old.pieces (if j = 0 then i else old.mate i)
  afzK : ∀ j, source j ∩ aac f D2 =
    old.pieces (if j = 0 then i else old.mate i)
  cWb : ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L))
    (u : Icc (-d) d) (p : m9 L d),
      (p : P2) = aen L length_pos ((s : AddCircle (4 * L)), u) →
      f ((collar j).chart p) = iG (a05 j u, s)
theorem aT0.abkm
    (D : aT0 old i) (lP : D.core ⊆ interior R)
    (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (bY4 D L d) := by
  classical
  let _ : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨N, sigma, tau, A, c, oO, afzL, b3r, aer, mJ,
    afzM, kB, dhq, abkq, iVf, q9I, mX2, q9J,
    hc, hA, hdis, hvalue, r7, agG, f9x, hpre⟩ :=
    D.abjU lP P hP hPi hPs hd oT
  obtain ⟨B, q9X, hPL, him, abD, hcenter, hval⟩ :=
    _root_.dO.q7z
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) e hd oT A c
      (fun j ↦ (hc j).1) f tau dhq iVf hvalue
  have hAI (j : Fin 2) : A j ⊆ ball 0 1 := by
    intro x hx
    have gad := hA j hx
    have hxs := ((D.bbw j.castSucc).2.1.subset gad).1
    have hxf := ((D.bbw j.castSucc).2.1.subset gad).2
    have hxD := D.ayI j.castSucc hxs
    have hxnot : x ∉ Q2 := by
      intro hxQ
      exact disjoint_left.mp disjoint_interior_frontier (lP hxf)
        ((cW x hxD).mpr hxQ)
    rw [mem_ball, dist_zero_right]
    have hle : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hxD
    exact lt_of_le_of_ne hle (fun heq ↦ hxnot (by simpa [mem_sphere, dist_zero_right] using heq))
  have hm (j : Fin 2) (p : m9 L d) :
      ((B j).chart p : V2) ∈ old.pieces (if j = 0 then i else old.mate i) ↔
        depth L p = 0 := by
    have hh := agG j ((c j).symm ((B j).chart p))
    rw [(c j).apply_symm_apply] at hh
    exact hh.trans (hcenter j p)
  have hmi (j : Fin 2) : (fun p ↦ ((B j).chart p : V2)) '' {p | depth L p = 0} =
      old.pieces (if j = 0 then i else old.mate i) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hm j p).mpr hp
    · intro hx
      have hxA : x ∈ A j := by
        obtain ⟨p, _, hp⟩ := (f9x j).symm.subset hx
        exact hp ▸ (c j p).property
      let p := (B j).chart.symm ⟨x, hxA⟩
      refine ⟨p, (hm j p).mp ?_, ?_⟩
      · simpa only [p, (B j).chart.apply_symm_apply] using hx
      · exact congrArg Subtype.val ((B j).chart.apply_symm_apply _)
  have bOz (j : Fin 2) : old.pieces (if j = 0 then i else old.mate i) ⊆ A j := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := (hmi j).symm.subset hx
    exact ((B j).chart p).property
  refine ⟨⟨by linarith, q9X, A, B, hPL, ?_, abD, hA, hAI, hdis, ?_, hm, hmi,
    (D.abh3 A hA bOz).1, ?_⟩⟩
  · intro z hz
    obtain ⟨w, hw, heq⟩ := him.subset (mem_image_of_mem q9X hz)
    exact heq ▸ abkq hw
  · rw [him]
    exact hpre
  · intro j s hs u p hp
    have heq : p = ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        _root_.dO.ax1 hd oT _ u⟩ := Subtype.ext hp
    rw [heq]
    exact hval j s hs u
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
open Classical in
theorem anD.e26
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    {s : Finset (D.sample → ℝ × V3)} (hs : s ∈ D.axis.faces)
    {p : D.sample → ℝ × V3} (hps : p ∈ s) :
    (D.complex.m6 s).space ⊆ (D.complex.jZ p).space := by
  intro z hz
  have hzV := SimplicialComplex.zV
    (D.complex.a04 (Finset.singleton_subset_iff.mpr hps)) hz
  obtain ⟨v, hv, hzv⟩ := SimplicialComplex.mem_space_iff.mp hzV
  obtain ⟨w, hw, hvw⟩ := D.complex.bHa
    (D.aKw (D.axis.ala hs hps)) hv
  exact (D.complex.jZ p).convexHull_subset_space hw (hvw hzv)
theorem anD.mU7
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y x' y' : V2} (C : aU6 e f R x y) (C' : aU6 e f R x' y')
    (hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source)
    (dhf : MapsTo (fun z ↦ (D.inverse z : X)) L.space C'.chart.source)
    (J : ax3 (D.sample → ℝ × V3)) (hJ : J.disk = L.space)
    (jU : J.coordinate = fun j z => C.chart (D.inverse z) j.castSucc) :
    ∃ swap : Bool, ∀ (j : Bool) z, z ∈ L.space →
      (C.chart (D.inverse z) (if j then 1 else 0) = 0 ↔
        C'.chart (D.inverse z) (if Bool.xor swap j then 1 else 0) = 0) := by
  classical
  obtain ⟨P, u, hP, hPs, cEn, hu, iID, hcover⟩ :=
    D.iTb L hL hLK C hLC
  let sheet (j : Bool) := L.space ∩
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
  have aer (j : Bool) : sheet j = J.axis (if j then 1 else 0) := by
    ext z
    simp only [sheet, ax3.axis, hJ, jU]
    have hzR : (D.inverse z : X) ∈ R := interior_subset (lP (D.inverse z).property)
    cases j <;> simp [hzR]
  have hconn (j : Bool) : IsPreconnected (P j).space := by
    have hc : IsPreconnected (sheet j) := by
      rw [aer j]
      exact (J.iTp _).isConnected.isPreconnected
    let : PreconnectedSpace (sheet j) := isPreconnected_iff_preconnectedSpace.mp hc
    have hrange : range (fun z : sheet j => (u j z : V2)) = (P j).space := by
      ext a
      constructor
      · rintro ⟨z, rfl⟩
        exact (u j z).property
      · intro ha
        obtain ⟨z, hz⟩ := (u j).surjective ⟨a, ha⟩
        exact ⟨z, congrArg Subtype.val hz⟩
    rw [← hrange]
    exact isPreconnected_range (continuous_subtype_val.comp (u j).continuous)
  have hPD (j : Bool) : (P j).space ⊆ D2 :=
    fun _ ha => ((hPs j).subset ha).1.1
  have hPf (j : Bool) (a : (P j).space) : f a = (D.inverse ((u j).symm a) : X) := by
    have he := (hu j ((u j).symm a)).1
    simpa only [Homeomorph.apply_symm_apply] using he
  have dXJ (j : Bool) : MapsTo f (P j).space C'.chart.source := by
    intro a ha
    rw [hPf j ⟨a, ha⟩]
    exact dhf ((u j).symm ⟨a, ha⟩).property.1
  have hm (j : Bool) : J.center ∈ sheet j := by
    rw [aer j]
    exact (J.cWd _).1
  let a : (P false).space := u false ⟨J.center, hm false⟩
  let b : (P true).space := u true ⟨J.center, hm true⟩
  have hab : (a : V2) ≠ b := by
    intro he
    exact C.disjoint.notMem_of_mem_left ((hPs false).subset a.property).2
      (he ▸ ((hPs true).subset b.property).2)
  obtain ⟨swap, abc8, abc9⟩ := C'.mUT
    (hconn false) (hconn true) (hPD false) (hPD true) (dXJ false) (dXJ true)
    ⟨a, a.property, b, b.property, hab,
      (hu false ⟨J.center, hm false⟩).1.trans (hu true ⟨J.center, hm true⟩).1.symm⟩
  let branch (j : Bool) := if j then C'.right else C'.left
  have hswap (j : Bool) : (P j).space ⊆ branch (Bool.xor swap j) := by
    cases j <;> cases swap <;> assumption
  have eYu (j : Bool) : branch j ⊆ D2 := by
    cases j
    · exact C'.b7Z
    · exact C'.b70
  have himage (j : Bool) (z : X) (hz : z ∈ C'.chart.source) :
      z ∈ f '' branch j ↔ z ∈ R ∧ C'.chart z (if j then 1 else 0) = 0 := by
    cases j
    · exact (C'.blR z hz).trans and_comm
    · exact (C'.blS z hz).trans and_comm
  refine ⟨swap, fun j z hz => ⟨?_, ?_⟩⟩
  · intro hz0
    let z' : sheet j := ⟨z, hz, interior_subset (lP (D.inverse z).property), hz0⟩
    exact ((himage (Bool.xor swap j) (D.inverse z) (dhf hz)).mp
      ⟨u j z', hswap j (u j z').property, (hu j z').1⟩).2
  · intro hz0
    obtain ⟨a, ha, haf⟩ := (himage (Bool.xor swap j) (D.inverse z) (dhf hz)).mpr
      ⟨interior_subset (lP (D.inverse z).property), hz0⟩
    have r7 : D.graph (f a) = z := (congrArg D.graph haf).trans (D.aTX z (hLK hz))
    have iTs : a ∈ (P false).space ∪ (P true).space := hcover.symm.subset
      ⟨eYu _ ha, show D.graph (f a) ∈ L.space from r7.symm ▸ hz⟩
    have haP : a ∈ (P j).space := by
      cases j
      · rcases iTs with h | h
        · exact h
        · cases swap
          · exact (disjoint_left.mp C'.disjoint ha (hswap true h)).elim
          · exact (disjoint_left.mp C'.disjoint (hswap true h) ha).elim
      · rcases iTs with h | h
        · cases swap
          · exact (disjoint_left.mp C'.disjoint (hswap false h) ha).elim
          · exact (disjoint_left.mp C'.disjoint ha (hswap false h)).elim
        · exact h
    have eBR := ((u j).symm ⟨a, haP⟩).property.2.2
    have hval : ((u j).symm ⟨a, haP⟩ : D.sample → ℝ × V3) = z :=
      (iID j ⟨a, haP⟩).trans r7
    simpa only [hval] using eBR
end PoincareMT.aY.dO
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
def bKe (a b : ℝ) : Set (ℝ × ℝ) := cwG.aZg 0 a 0 b
def vertices : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
theorem f7B {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    c8 ℝ (bKe a b) {(0, b), (a, 0)} :=
  cwG.mLL ha.ne hb.ne
theorem eCp {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) : bKe a b ⊆ frontier base := by
  rintro p (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · have hx0 : p.1 = 0 := hx
    have hy0 : 0 ≤ p.2 := (uIcc_of_le hb.1.le ▸ hy).1
    have hy1 : p.2 ≤ 1 := ((uIcc_of_le hb.1.le ▸ hy).2).trans hb.2.le
    rw [cVA]
    change min p.1 (min p.2 (1 - p.1 - p.2)) = 0
    rw [hx0]
    exact min_eq_left (le_min hy0 (by linarith))
  · have hy0 : p.2 = 0 := hy
    have hx0 : 0 ≤ p.1 := (uIcc_of_le ha.1.le ▸ hx).1
    have hx1 : p.1 ≤ 1 := ((uIcc_of_le ha.1.le ▸ hx).2).trans ha.2.le
    rw [cVA]
    change min p.1 (min p.2 (1 - p.1 - p.2)) = 0
    rw [hy0, min_eq_left (show (0 : ℝ) ≤ 1 - p.1 - 0 by linarith), min_eq_right hx0]
theorem qWb {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) : bKe a b ∩ vertices = {(0, 0)} := by
  ext p
  constructor
  · rintro ⟨hp, hpv⟩
    rcases hpv with rfl | rfl | rfl
    · rfl
    · simp only [bKe, cwG.aZg, uIcc_of_le ha.1.le,
        uIcc_of_le hb.1.le, mem_union, mem_prod, mem_singleton_iff,
        mem_Icc, zero_le_one, true_and, one_ne_zero, false_and, false_or, and_true] at hp
      exact False.elim ((not_le_of_gt ha.2) hp)
    · simp only [bKe, cwG.aZg, uIcc_of_le ha.1.le,
        uIcc_of_le hb.1.le, mem_union, mem_prod, mem_singleton_iff,
        mem_Icc, zero_le_one, true_and, one_ne_zero, and_false, or_false] at hp
      exact False.elim ((not_le_of_gt hb.2) hp)
  · rintro rfl
    exact ⟨Or.inl ⟨rfl, left_mem_uIcc⟩, Or.inl rfl⟩
theorem mLM : vertices ⊆ frontier base := by
  rintro p (rfl | rfl | rfl) <;> norm_num [cVA, avx]
theorem qWc {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    {W : Set (ℝ × ℝ)} (hW : c8 ℝ W {(0, b), (a, 0)})
    (kZ : W \ {(0, b), (a, 0)} ⊆ base \ frontier base) :
    ∃ C D V : Set (ℝ × ℝ),
      c8 ℝ V {(0, b), (a, 0)} ∧
      bKe a b ∪ V = frontier base ∧ bKe a b ∩ V = {(0, b), (a, 0)} ∧
      c8 (ℝ × ℝ) C (bKe a b ∪ W) ∧
      c8 (ℝ × ℝ) D (W ∪ V) ∧
      C ∪ D = base ∧ C ∩ D = W ∧
      C ∩ frontier base = bKe a b ∧ D ∩ frontier base = V ∧
      C ∩ vertices = {(0, 0)} ∧ D ∩ vertices = {(1, 0), (0, 1)} := by
  have hne : ((0, b) : ℝ × ℝ) ≠ (a, 0) := fun h => ha.1.ne (congrArg Prod.fst h)
  have hU := f7B ha.1 hb.1
  obtain ⟨V, hV, hUV, agh⟩ := bNf.bG2
    hU (eCp ha hb) hne
  obtain ⟨C, D, hC, hD, hCD, hinter, hCB, hDB⟩ :=
    bNf.ciP hU hV hW hne agh.subset hUV kZ
  have hCv : C ∩ vertices = {(0, 0)} := by
    calc
      C ∩ vertices = C ∩ (frontier base ∩ vertices) := by
        rw [inter_eq_right.mpr mLM]
      _ = (C ∩ frontier base) ∩ vertices := (inter_assoc _ _ _).symm
      _ = {(0, 0)} := by rw [hCB, qWb ha hb]
  have aaPL : Disjoint ({(0, b), (a, 0)} : Set (ℝ × ℝ)) vertices := by
    apply disjoint_left.mpr
    rintro p (rfl | rfl) (h | h | h)
    · exact hb.1.ne' (congrArg Prod.snd h)
    · exact zero_ne_one (congrArg Prod.fst h)
    · exact hb.2.ne (congrArg Prod.snd h)
    · exact ha.1.ne' (congrArg Prod.fst h)
    · exact ha.2.ne (congrArg Prod.fst h)
    · exact zero_ne_one (congrArg Prod.snd h)
  have hVv : V ∩ vertices = {(1, 0), (0, 1)} := by
    ext p
    constructor
    · rintro ⟨hpV, hpv⟩
      rcases hpv with rfl | rfl | rfl
      · have hpU : ((0, 0) : ℝ × ℝ) ∈ bKe a b := Or.inl ⟨rfl, left_mem_uIcc⟩
        exact False.elim (disjoint_left.mp aaPL (agh.subset ⟨hpU, hpV⟩) (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hp
      have hpv : p ∈ vertices := Or.inr hp
      refine ⟨?_, hpv⟩
      rcases hUV.symm.subset (mLM hpv) with hpU | hpV
      · have hp0 := (qWb ha hb).subset ⟨hpU, hpv⟩
        rcases hp with rfl | rfl <;> norm_num at hp0
      · exact hpV
  refine ⟨C, D, V, hV, hUV, agh, hC, hD, hCD, hinter, hCB, hDB, hCv, ?_⟩
  calc
    D ∩ vertices = D ∩ (frontier base ∩ vertices) := by
      rw [inter_eq_right.mpr mLM]
    _ = (D ∩ frontier base) ∩ vertices := (inter_assoc _ _ _).symm
    _ = {(1, 0), (0, 1)} := by rw [hDB, hVv]
end PoincareMT.aY.bc0
end
section
open Set Geometry
namespace PoincareMT.aY
theorem fuf
    {E κ : Type*} [Qc E] [Finite κ] {S T W : Set E}
    (B : κ → Set E) (hB : ∀ k, IsClosed (B k)) (hcover : (⋃ k, B k) = S)
    (hinter : Pairwise fun k l => B k ∩ B l ⊆ T)
    (hW : IsConnected W) (hWS : W ⊆ S) (hWT : Disjoint W T) :
    ∃! k, W ⊆ B k := by
  classical
  obtain ⟨x, hxW⟩ := hW.nonempty
  obtain ⟨k, hxB⟩ := mem_iUnion.mp (hcover.symm.subset (hWS hxW))
  have hsub : W ⊆ B k := by
    let C := ⋃ l : {l : κ // l ≠ k}, B l
    have hWC : W ⊆ B k ∪ C := by
      intro y hy
      obtain ⟨l, hyl⟩ := mem_iUnion.mp (hcover.symm.subset (hWS hy))
      by_cases hl : l = k
      · exact Or.inl (hl ▸ hyl)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, hyl⟩)
    have hsep : W ∩ (B k ∩ C) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hyW, hyk, hyC⟩
      obtain ⟨l, hyl⟩ := mem_iUnion.mp hyC
      exact disjoint_left.mp hWT hyW (hinter l.property ⟨hyl, hyk⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hW.isPreconnected
        (B k) C (hB k) (isClosed_iUnion_of_finite fun l => hB l) hWC hsep with h | h
    · exact h
    · obtain ⟨l, hxl⟩ := mem_iUnion.mp (h hxW)
      exact False.elim (disjoint_left.mp hWT hxW (hinter l.property ⟨hxl, hxB⟩))
  refine ⟨k, hsub, ?_⟩
  intro l hl
  by_contra hlk
  exact disjoint_left.mp hWT hxW (hinter hlk ⟨hl hxW, hsub hxW⟩)
theorem aaP2
    {E κ : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Finite κ]
    {S Q T W : Set E} {p q : E} (B R : κ → Set E)
    (hB : ∀ k, c8 (ℝ × ℝ) (B k) (R k))
    (hR : ∀ k, R k = B k ∩ (Q ∪ T))
    (hcover : (⋃ k, B k) = S)
    (hinter : Pairwise fun k l => B k ∩ B l ⊆ T)
    (hW : c8 ℝ W {p, q}) (hpq : p ≠ q)
    (hWS : W ⊆ S) (egH : ({p, q} : Set E) = W ∩ Q) (hWT : Disjoint W T) :
    ∃ B' R' : Option κ → Set E,
      (∀ k, c8 (ℝ × ℝ) (B' k) (R' k)) ∧
      (∀ k, R' k = B' k ∩ (Q ∪ (T ∪ W))) ∧
      (⋃ k, B' k) = S ∧
      Pairwise (fun k l => B' k ∩ B' l ⊆ T ∪ W) := by
  classical
  obtain ⟨k, hWB, _⟩ := fuf B (fun l => (hB l).isCompact.isClosed)
    hcover hinter hW.isConnected hWS hWT
  have hpR : p ∈ R k := (hR k).symm.subset
    ⟨hWB (hW.1 (by simp)), Or.inl ((egH.subset (by simp)).2)⟩
  have hqR : q ∈ R k := (hR k).symm.subset
    ⟨hWB (hW.1 (by simp)), Or.inl ((egH.subset (by simp)).2)⟩
  have kZ : W \ {p, q} ⊆ B k \ R k := by
    intro x hx
    refine ⟨hWB hx.1, ?_⟩
    intro hxr
    rcases ((hR k).subset hxr).2 with hxQ | hxT
    · exact hx.2 (egH.symm.subset ⟨hx.1, hxQ⟩)
    · exact disjoint_left.mp hWT hx.1 hxT
  obtain ⟨U, V, hU, hV, hUV, gST⟩ := (hB k).b3g hpR hqR hpq
  obtain ⟨A, C, hA, hC, hAC, kfR, hAR, hCR⟩ :=
    (hB k).ciP hU hV hW hpq gST.subset hUV kZ
  have hAB : A ⊆ B k := subset_union_left.trans hAC.subset
  have hCB : C ⊆ B k := subset_union_right.trans hAC.subset
  have hWA : W ⊆ A := kfR.symm.subset.trans inter_subset_left
  have hWC : W ⊆ C := kfR.symm.subset.trans inter_subset_right
  have abZ (l : κ) (hl : l ≠ k) : Disjoint (B l) W := by
    apply disjoint_left.mpr
    intro x hxl hxW
    exact disjoint_left.mp hWT hxW (hinter hl ⟨hxl, hWB hxW⟩)
  let B' : Option κ → Set E := fun z => match z with
    | none => C
    | some l => if l = k then A else B l
  let R' : Option κ → Set E := fun z => B' z ∩ (Q ∪ (T ∪ W))
  have hRA : A ∩ (Q ∪ (T ∪ W)) = U ∪ W := by
    ext x
    constructor
    · rintro ⟨hxA, hxQ | hxT | hxW⟩
      · exact Or.inl (hAR.subset ⟨hxA, (hR k).symm.subset ⟨hAB hxA, Or.inl hxQ⟩⟩)
      · exact Or.inl (hAR.subset ⟨hxA, (hR k).symm.subset ⟨hAB hxA, Or.inr hxT⟩⟩)
      · exact Or.inr hxW
    · rintro (hxU | hxW)
      · have hx := hAR.symm.subset hxU
        refine ⟨hx.1, ?_⟩
        rcases ((hR k).subset hx.2).2 with hxQ | hxT
        · exact Or.inl hxQ
        · exact Or.inr (Or.inl hxT)
      · exact ⟨hWA hxW, Or.inr (Or.inr hxW)⟩
  have hRC : C ∩ (Q ∪ (T ∪ W)) = W ∪ V := by
    ext x
    constructor
    · rintro ⟨hxC, hxQ | hxT | hxW⟩
      · exact Or.inr (hCR.subset ⟨hxC, (hR k).symm.subset ⟨hCB hxC, Or.inl hxQ⟩⟩)
      · exact Or.inr (hCR.subset ⟨hxC, (hR k).symm.subset ⟨hCB hxC, Or.inr hxT⟩⟩)
      · exact Or.inl hxW
    · rintro (hxW | hxV)
      · exact ⟨hWC hxW, Or.inr (Or.inr hxW)⟩
      · have hx := hCR.symm.subset hxV
        refine ⟨hx.1, ?_⟩
        rcases ((hR k).subset hx.2).2 with hxQ | hxT
        · exact Or.inl hxQ
        · exact Or.inr (Or.inl hxT)
  have hRO (l : κ) (hl : l ≠ k) : B l ∩ (Q ∪ (T ∪ W)) = R l := by
    rw [hR l]
    ext x
    constructor
    · rintro ⟨hxl, hxQ | hxT | hxW⟩
      · exact ⟨hxl, Or.inl hxQ⟩
      · exact ⟨hxl, Or.inr hxT⟩
      · exact False.elim (disjoint_left.mp (abZ l hl) hxl hxW)
    · rintro ⟨hxl, hxQ | hxT⟩
      · exact ⟨hxl, Or.inl hxQ⟩
      · exact ⟨hxl, Or.inr (Or.inl hxT)⟩
  refine ⟨B', R', ?_, fun _ => rfl, ?_, ?_⟩
  · intro z
    cases z with
    | none => simpa only [R', B', hRC] using hC
    | some l =>
      by_cases hl : l = k
      · simpa [R', B', hl, hRA] using hA
      · simpa only [R', B', hl, if_false, hRO l hl] using hB l
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨z, hz⟩ := mem_iUnion.mp hx
      apply hcover.subset
      cases z with
      | none => exact mem_iUnion.mpr ⟨k, hCB hz⟩
      | some l =>
        by_cases hl : l = k
        · have hxA : x ∈ A := by simpa only [B', hl, if_pos rfl] using hz
          exact mem_iUnion.mpr ⟨k, hAB hxA⟩
        · exact mem_iUnion.mpr ⟨l, by simpa only [B', hl, if_false] using hz⟩
    · intro x hx
      obtain ⟨l, hxl⟩ := mem_iUnion.mp (hcover.symm.subset hx)
      by_cases hl : l = k
      · rcases hAC.symm.subset (hl ▸ hxl) with hxA | hxC
        · exact mem_iUnion.mpr ⟨some k, by simpa only [B', if_pos rfl] using hxA⟩
        · exact mem_iUnion.mpr ⟨none, hxC⟩
      · exact mem_iUnion.mpr ⟨some l, by simpa only [B', hl, if_false] using hxl⟩
  · intro z w hzw x hx
    cases z with
    | none =>
      cases w with
      | none => exact False.elim (hzw rfl)
      | some l =>
        by_cases hl : l = k
        · have hxA : x ∈ A := by simpa only [B', hl, if_pos rfl] using hx.2
          exact Or.inr (kfR.subset ⟨hxA, hx.1⟩)
        · have hxl : x ∈ B l := by simpa only [B', hl, if_false] using hx.2
          exact Or.inl (hinter hl ⟨hxl, hCB hx.1⟩)
    | some l =>
      cases w with
      | none =>
        by_cases hl : l = k
        · have hxA : x ∈ A := by simpa only [B', hl, if_pos rfl] using hx.1
          exact Or.inr (kfR.subset ⟨hxA, hx.2⟩)
        · have hxl : x ∈ B l := by simpa only [B', hl, if_false] using hx.1
          exact Or.inl (hinter hl ⟨hxl, hCB hx.2⟩)
      | some m =>
        have hlm : l ≠ m := fun he => hzw (congrArg some he)
        by_cases hl : l = k
        · have hm : m ≠ k := fun he => hlm (hl.trans he.symm)
          have hxA : x ∈ A := by simpa only [B', hl, if_pos rfl] using hx.1
          have hxm : x ∈ B m := by simpa only [B', hm, if_false] using hx.2
          exact Or.inl (hinter hm ⟨hxm, hAB hxA⟩)
        · have hxl : x ∈ B l := by simpa only [B', hl, if_false] using hx.1
          by_cases hm : m = k
          · have hxA : x ∈ A := by simpa only [B', hm, if_pos rfl] using hx.2
            exact Or.inl (hinter hl ⟨hxl, hAB hxA⟩)
          · have hxm : x ∈ B m := by simpa only [B', hm, if_false] using hx.2
            exact Or.inl (hinter hlm ⟨hxl, hxm⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry amA wZ
namespace PoincareMT.aY
open Classical in
theorem aaNh
    {ι κ E : Type*} [Fintype ι] [Fintype κ] [Unique κ]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hi : Fintype.card ι = 2)
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ K.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (C : Bool → SimplicialComplex ℝ E) (hCK : ∀ i, C i ≤ K)
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (C i).space)
    (kN : ∀ i, (gamma i).f8)
    (hmark : ∀ i, (C i).space = range (fun x : sphere (0 : ι → ℝ) 1 =>
      (P ⟨((x : ι → ℝ), fun _ : κ => if i then (3 / 2 : ℝ) else -(3 / 2 : ℝ)),
        x.property, by
          rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs]
          cases i <;> norm_num⟩ : E)))
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ i, s ∈ (C i).faces then 1 else 2) :
    ∃ A : m9 8 1 ≃ₜ K.space, A.f8 ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = -1 ↔
        (A p : E) ∈ (C false).space) ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = 1 ↔
        (A p : E) ∈ (C true).space) := by
  classical
  obtain ⟨g⟩ := iPs hi
  have : PathConnectedSpace (Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  let H : (Circle × Icc (0 : ℝ) 1) ≃ₜ K.space :=
    (g.symm.prodCongr (Homeomorph.refl _)).trans (gSL P)
  have : PathConnectedSpace K.space := H.surjective.pathConnectedSpace H.continuous
  have hconn : IsPathConnected K.space := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  let f : sphere (0 : ι → ℝ) 1 → (C false).space := fun x =>
    ⟨(kfw (Y := K.space) P x).val, by
      rw [hmark false]
      exact ⟨x, by simp [kfw]⟩⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (P.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  have hfi : Function.Injective f := by
    intro x y h
    have hh : kfw P x = kfw P y :=
      Subtype.ext (congrArg (fun z : (C false).space => (z : E)) h)
    have hh' := P.injective hh
    exact Subtype.ext (congrArg
      (fun z : sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2) => z.val.1) hh')
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := (hmark false).subset y.property
    exact ⟨x,Subtype.ext hx⟩
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hfi,hfs⟩) hf
  let i := ContinuousMap.inclusion (SimplicialComplex.zV (hCK false))
  let b : (C false).space := e (g.symm 1)
  obtain ⟨hgen,c,hsource,hbase⟩ := aaNi P e i
    (fun _ => Subtype.ext rfl) b
  have hdis : Disjoint (C false).space (C true).space := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx⟩ := (hmark false).subset hz
    obtain ⟨y,hy⟩ := (hmark true).subset hz'
    have h := P.injective (Subtype.ext (hx.trans hy.symm))
    have hh := congrArg
      (fun z : sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2) => z.val.2 default) h
    norm_num at hh
  exact acr.qVl K hK hpure
    (aaNj K hK hi P) hconn C hCK gamma kN
    hdis fq b hgen (fun _ => ⟨c, by rw [hsource]; trivial,
      fun a _ => hbase a⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem oG.aaBn
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    (H : V3 ≃ᴬ[ℝ] P3) (t : ℝ)
    {n : ℕ} (L : Polygon V3 (n+3)) (hLi : Function.Injective L)
    (hL : L.vH)
    (hLS : L.boundary ℝ ⊆ (Q '' (S ∩ Q.source) ∩ interior J.space) ∩ {x | (H x).2=t})
    {U : Set V3} (hUJ : U ⊆ interior J.space)
    (aZ6 : ∀x∈U,x∈L.boundary ℝ ↔ Q.symm x∈S ∧ (H x).2=t)
    (mD : ∀ w∈L.boundary ℝ, ∀ O : Set V3, IsOpen O → w∈O →
      ∃ B : Qa V3 P3,
        w∈B.source ∧ B.source⊆O∩interior J.space ∧ B w=0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀x∈B.source,Q.symm x∈S ↔ (B x).2=0) ∧ ∀x∈B.source,(H x).2=t ↔ (B x).1.1=0) :
    ∃ (d : Bool → Set V3) (r : Set V3),
      (∀b,c8 P2 (d b) r) ∧
      d true ∪ d false = sphere (0 : V3) 1 ∧ d true ∩ d false = r ∧
      s.map '' r = Q.symm '' L.boundary ℝ ∧
      ∀V : Set V3, IsOpen V → L.boundary ℝ ⊆ V → V ⊆ U →
        ∃ (k : ℕ) (sigma : P3 → V3),
          fF sigma (oN ×ˢ Icc (0 : ℝ) (k+3)) ∧
          MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (k+3)) V ∧
          L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (k+3))) ∧
          (∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
            (H (sigma x)).2=t ↔ x.1∈alP 0) ∧
          (∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
            Q.symm (sigma x)∈S ↔ x.1∈alP 1) ∧
          (∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
            sigma x∈L.boundary ℝ ↔ x.1=(0,0)) ∧
          (fun u : ℝ => sigma ((0,0),u)) '' Icc (0 : ℝ) (k+3)=L.boundary ℝ ∧
          ∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
            ∀y∈oN ×ˢ Icc (0 : ℝ) (k+3),
              sigma x=sigma y ↔ x.1=y.1 ∧
                (x.2=y.2 ∨ (x.2=0 ∧ y.2=k+3) ∨ (y.2=0 ∧ x.2=k+3)) := by
  obtain ⟨M,hM,hMs,_,bYH⟩ := s.dHM Q hQ J hJ hJQ
  let A : V3 →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap.comp H.toContinuousAffineMap
  obtain ⟨T,hT,hTs⟩ := J.co9 hJ A.toAffineMap t
  have iJi (x : V3) (hx : x∈interior J.space) : x∈T.space ↔ (H x).2=t := by
    rw [hTs]
    exact ⟨fun h => h.2,fun h => ⟨interior_subset hx,h⟩⟩
  have hLP : L.boundary ℝ ⊆ M.space := by
    intro x hx
    rw [hMs]
    exact ⟨(hLS hx).1.1,interior_subset (hLS hx).1.2⟩
  obtain ⟨B,hwB,hBJ,hBw,hB,hBi,hBS,hBA⟩ :=
    mD (L 0) (L.aWK (0 : Fin (n+3))) univ isOpen_univ (mem_univ _)
  have hBM (x : V3) (hx : x∈B.source) : x∈M.space ↔ (B x).2=0 :=
    (bYH x (interior_subset (hBJ hx).2)).symm.trans (hBS x hx)
  have hBL (x : V3) (hx : x∈L.boundary ℝ ∩ B.source) : (B x).1.1=0 := by
    exact (hBA x hx.2).mp (hLS hx.1).2
  obtain ⟨g,m,N,d0,d1,_,_,_,hNi,hN,hNb,hd0,hd1,qRh,eBS,_,_,_,_,_,ag6⟩ :=
    s.qOF Q hQ J M hJ hJQ hM hMs L hL hLi hLP B hwB hBw hBM hBL
  have aNN : s.map '' N.boundary ℝ=Q.symm '' L.boundary ℝ := by
    rw [hNb,image_image]
    exact image_congr ag6
  let d : Bool → Set V3 := fun b => if b then d0 else d1
  refine ⟨d,N.boundary ℝ,(fun b => by cases b <;> assumption),qRh,eBS,aNN,?_⟩
  intro V hV hLV hVU
  let G : V3 →ᴬ[ℝ] P2 :=
    (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap.comp H.toContinuousAffineMap
  let E := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let fT : V3 →ᴬ[ℝ] V2 := E.toContinuousLinearMap.toContinuousAffineMap.comp G
  have f50 : InjOn fT T.space := by
    intro x hx y hy hxy
    apply H.injective
    exact Prod.ext (E.injective hxy) ((hTs.subset hx).2.trans (hTs.subset hy).2.symm)
  have hVJ : V ⊆ interior J.space := hVU.trans hUJ
  have hLM : ∀x∈V,Q.symm x∈S ↔ x∈M.space :=
    fun x hx => bYH x (interior_subset (hVJ hx))
  have hiso : ∀x∈V,x∈L.boundary ℝ ↔ x∈T.space ∧ x∈M.space := by
    intro x hx
    rw [aZ6 x (hVU hx),iJi x (hVJ hx),←hLM x hx,and_comm]
  have abp : ∀w∈L.boundary ℝ,∀O : Set V3,IsOpen O → w∈O →
      ∃B : Qa V3 P3,
        w∈B.source ∧ B.source⊆O ∧ B w=0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀x∈B.source,x∈M.space ↔ (B x).2=0) ∧ ∀x∈B.source,x∈T.space ↔ (B x).1.1=0 := by
    intro w hw O hO hwO
    obtain ⟨B,hwB,hBO,hBw,hB,hBi,hBS,hBA⟩ := mD w hw O hO hwO
    refine ⟨B,hwB,fun _ hx => (hBO hx).1,hBw,hB,hBi,?_,?_⟩
    · exact fun x hx => (bYH x (interior_subset (hBO hx).2)).symm.trans (hBS x hx)
    · intro x hx
      exact (iJi x (hBO hx).2).trans (hBA x hx)
  obtain ⟨k,sigma,aUT,bpw,hInt,dAu,a4l,aIK,a5l,bYF⟩ :=
    s.qNt Q hQ T M hT fT f50 L hL hLi N hN hNi hd0
      (subset_union_left.trans qRh.subset) aNN hV hLV
      (hVJ.trans (interior_subset.trans hJQ)) hLM hiso abp
  exact ⟨k,sigma,aUT,bpw,hInt,
    (fun x hx => (iJi (sigma x) (hVJ (bpw hx))).symm.trans (dAu ⟨x,hx⟩)),
    (fun x hx => a4l ⟨x,hx⟩),(fun x hx => aIK ⟨x,hx⟩),a5l,
    (fun x hx y hy => bYF ⟨x,hx⟩ ⟨y,hy⟩)⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem aavN
    {E X : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qc X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ (T : SimplicialComplex ℝ V3) (f : V3 →ᴬ[ℝ] V2),
      T.faces.Finite ∧ T.space = convexHull ℝ (A '' (s : Set E)) ∧ InjOn f T.space := by
  obtain ⟨F, R, hRF, hFR⟩ := mE0 K g hgi hs hs3 Q A hmap hA
  obtain ⟨T, hT, hTs⟩ := K.mGE hs A
  let E₂ := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let f : V3 →ᴬ[ℝ] V2 := E₂.toContinuousAffineEquiv.toContinuousAffineMap.comp R
  refine ⟨T, f, hT, hTs, ?_⟩
  intro x hx y hy hxy
  have cEa := convexHull_subset_affineSpan (A '' (s : Set E)) (hTs.subset hx)
  have iNN := convexHull_subset_affineSpan (A '' (s : Set E)) (hTs.subset hy)
  exact (hFR cEa).symm.trans ((congrArg F (E₂.injective hxy)).trans (hFR iNN))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaQA
    {E X : Type*} [Qd E] [Qe ℝ E]
    [DecidableEq E] (K : SimplicialComplex ℝ E)
    (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (kO : Disjoint S (g '' K.vertices))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (γ : {s : K.acf 3 // s.1 ⊆ t} → Type*)
    (d r : ∀ s, γ s → Set E)
    (hdis : ∀ s, Pairwise fun i j => Disjoint (d s i) (d s j))
    (aar : ∀ s, g '' (⋃ i, d s i) = S ∩ (g '' convexHull ℝ (s.1.1 : Set E)))
    (hsub : ∀ s, (⋃ i, d s i) ⊆ convexHull ℝ (s.1.1 : Set E))
    (lW : ∀ s i, r s i = d s i ∩ intrinsicFrontier ℝ
      (convexHull ℝ (s.1.1 : Set E))) :
    (∀ i j : Σ s, γ s, i ≠ j → d i.1 i.2 ∩ d j.1 j.2 ⊆ r i.1 i.2 ∩ r j.1 j.2) ∧
    ∀ p ∈ ⋃ i : Σ s, γ s, r i.1 i.2, {i : Σ s, γ s | p ∈ r i.1 i.2}.ncard = 2 := by
  classical
  let F := {s : K.acf 3 // s.1 ⊆ t}
  have hd (s : F) (i : γ s) : d s i ⊆ convexHull ℝ (s.1.1 : Set E) :=
    fun _ hx => hsub s (mem_iUnion.mpr ⟨i, hx⟩)
  have cQ (s : F) {a : Finset E} (has : a ⊆ s.1.1) (ha : a.card = 2) :
      convexHull ℝ (a : Set E) ⊆ intrinsicFrontier ℝ
        (convexHull ℝ (s.1.1 : Set E)) := by
    apply (K.indep s.1.2.1).bGV
    exact Finset.ssubset_iff_subset_ne.mpr ⟨has, fun heq => by
      have hh := congrArg Finset.card heq
      rw [ha, s.1.2.2] at hh
      omega⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨s, i⟩ ⟨u, j⟩ hne x ⟨hxi, hxj⟩
    by_cases hsu : s = u
    · subst u
      have hij : i ≠ j := fun h => hne (by cases h; rfl)
      exact (disjoint_left.mp (hdis s hij) hxi hxj).elim
    · have mLY : s.1.1 ≠ u.1.1 := fun h => hsu (Subtype.ext (Subtype.ext h))
      have hc := aaQp s.2 u.2 s.1.2.2 u.1.2.2 ht4 mLY
      have hx : x ∈ convexHull ℝ ((s.1.1 ∩ u.1.1 : Finset E) : Set E) := by
        rw [Finset.coe_inter, ← K.convexHull_inter_convexHull s.1.2.1 u.1.2.1]
        exact ⟨hd s i hxi, hd u j hxj⟩
      exact ⟨(lW s i).symm ▸ ⟨hxi, cQ s Finset.inter_subset_left hc hx⟩,
        (lW u j).symm ▸ ⟨hxj, cQ u Finset.inter_subset_right hc hx⟩⟩
  · intro p hp
    obtain ⟨z, hz⟩ := mem_iUnion.mp hp
    have hpz := (lW z.1 z.2).subset hz
    have hpS : g p ∈ S := ((aar z.1).subset
      ⟨p, mem_iUnion.mpr ⟨z.2, hpz.1⟩, rfl⟩).1
    have hpv : p ∉ K.vertices := fun hv =>
      disjoint_left.mp kO hpS (mem_image_of_mem g hv)
    obtain ⟨v, hv, cwt⟩ := ((K.indep z.1.1.2.1).bYE
      (K.nonempty_of_mem_faces z.1.1.2.1) p).mp hpz.2
    let a := z.1.1.1.erase v
    have ha2 : a.card = 2 := by dsimp [a]; rw [Finset.card_erase_of_mem hv, z.1.1.2.2]
    have has : a ⊆ z.1.1.1 := Finset.erase_subset _ _
    have ha : a ∈ K.faces := K.down_closed z.1.1.2.1 has
      (Finset.card_pos.mp (by omega))
    have hpa : p ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E)) := by
      by_contra hn
      have hpf : p ∈ intrinsicFrontier ℝ (convexHull ℝ (a : Set E)) := by
        rw [← intrinsicClosure_sdiff_intrinsicInterior]
        exact ⟨subset_intrinsicClosure cwt, hn⟩
      obtain ⟨w, hw, hpw⟩ := ((K.indep ha).bYE
        (K.nonempty_of_mem_faces ha) p).mp hpf
      have hc : (a.erase w).card = 1 := by rw [Finset.card_erase_of_mem hw, ha2]
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
      have hpb : p = b := by simpa only [hb, Finset.coe_singleton,
        convexHull_singleton, mem_singleton_iff] using hpw
      apply hpv
      change {p} ∈ K.faces
      rw [hpb, ← hb]
      exact K.down_closed ha (Finset.erase_subset _ _) (by rw [hb]; exact Finset.singleton_nonempty b)
    obtain ⟨s, u, hsu, hsK, huK, has', hau, hst, hut, hs3, hu3, q7⟩ :=
      aaQV K g hgi ha ht
        (has.trans z.1.2) ha2 ht4 hpa
    let s' : F := ⟨⟨s, hsK, hs3⟩, hst⟩
    let u' : F := ⟨⟨u, huK, hu3⟩, hut⟩
    have kS (b : F) (hpb : p ∈ convexHull ℝ (b.1.1 : Set E)) :
        ∃! i, p ∈ d b i := by
      obtain ⟨x, hx, hxp⟩ := (aar b).symm.subset ⟨hpS, p, hpb, rfl⟩
      have fFK : x = p := hgi (K.convexHull_subset_space b.1.2.1 (hsub b hx))
        (K.convexHull_subset_space b.1.2.1 hpb) hxp
      obtain ⟨i, hi⟩ := mem_iUnion.mp (fFK ▸ hx)
      refine ⟨i, hi, fun j hj => ?_⟩
      by_contra hji
      exact disjoint_left.mp (hdis b hji) hj hi
    obtain ⟨i, hi, hiu⟩ := kS s' (convexHull_mono has' cwt)
    obtain ⟨j, hj, hju⟩ := kS u' (convexHull_mono hau cwt)
    have hri : p ∈ r s' i := (lW s' i).symm ▸ ⟨hi, cQ s' has' ha2 cwt⟩
    have hrj : p ∈ r u' j := (lW u' j).symm ▸ ⟨hj, cQ u' hau ha2 cwt⟩
    apply ncard_eq_two.mpr
    refine ⟨⟨s', i⟩, ⟨u', j⟩, ?_, ?_⟩
    · exact fun h => hsu (congrArg (fun q : Σ s, γ s => q.1.1.1) h)
    · ext q
      constructor
      · intro hq
        have hqd := ((lW q.1 q.2).subset hq).1
        have aRd := (q7 q.1.1.1 q.1.2 q.1.1.2.2).mp
          (mem_image_of_mem g (hd q.1 q.2 hqd))
        rcases aRd with hqs | hqu
        · have he : q.1 = s' := Subtype.ext (Subtype.ext hqs)
          obtain ⟨b, k⟩ := q
          dsimp only at he
          subst b
          have hk := hiu k hqd
          exact Or.inl (by cases hk; rfl)
        · have he : q.1 = u' := Subtype.ext (Subtype.ext hqu)
          obtain ⟨b, k⟩ := q
          dsimp only at he
          subst b
          have hk := hju k hqd
          exact Or.inr (by cases hk; rfl)
      · rintro (rfl | rfl)
        · exact hri
        · exact hrj
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "V0" => (Fin 0 → ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "L1" => afI (Fin 2)
local notation "L2" => afI (Fin 1)
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "X1" => lY (Fin 1) (Fin 2) L1
local notation "X2" => lY (Fin 2) (Fin 1) L2
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "R1" => p7 (Fin 1) (Fin 2) L1
local notation "R2" => p7 (Fin 2) (Fin 1) L2
theorem abtJ :
    (∀ (charts : Set (Qa X0 V3))
      (d : (V0 × V3) → Qa X0 V3),
      dhz
        (fun c : charts => (c : Qa X0 V3)) d R0) ∧
    (∀ (charts : Set (Qa X1 V3))
      (d : (V1 × V2) → Qa X1 V3),
      dhz
        (fun c : charts => (c : Qa X1 V3)) d R1) ∧
    (∀ (charts : Set (Qa X2 V3))
      (d : (V2 × V1) → Qa X2 V3),
      dhz
        (fun c : charts => (c : Qa X2 V3)) d R2) := by
  exact ⟨fun charts d => m0A _ d R0,
    fun charts d => m0A _ d R1,
    fun charts d => m0A _ d R2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qc X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem iXk (p : (T.marked 2).vertices) :
    T.apH {(p : T.index → ℝ × V3)} ∩ ((T.aiQ p).link p).space =
      ⋃ s ∈ (T.marked 2).faces, ⋃ (_ : s.card = 2),
        ⋃ (_ : (p : T.index → ℝ × V3) ∈ s), T.apH s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let N := T.aiQ p
  let L := (T.marked 2).m6 {(p : T.index → ℝ × V3)}
  have hLN : L ≤ N := T.ambient.bG0
    (T.marked 2) (T.arG 2) {(p : T.index → ℝ × V3)}
  have ab8 : L.jZ p = L := by
    simpa only [L, Finset.centroid_singleton, id_eq] using
      (T.marked 2).bpt p.property
  have ace : (L.link p).space = L.space ∩ (N.link p).space :=
    N.cEv L hLN p ab8
  have hbase : T.apH {(p : T.index → ℝ × V3)} = L.space :=
    T.eEc {(p : T.index → ℝ × V3)}
  ext x
  constructor
  · intro hx
    have hxL : x ∈ (L.link p).space := ace.symm.subset ⟨hbase.subset hx.1, hx.2⟩
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hxL
    obtain ⟨a, ha, q7, hchain, hfa⟩ :=
      ((T.marked 2).bD8 f).mp hf.1.1
    have z4 (u : Finset (T.index → ℝ × V3)) (hu : u ∈ a) :
        (p : T.index → ℝ × V3) ∈ u ∧ u ≠ {(p : T.index → ℝ × V3)} := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : (T.marked 2).faces) = ⟨u, q7 u hu⟩ :=
        (T.marked 2).aGt hvu
      have bW7 : v = u := congrArg Subtype.val he
      refine ⟨bW7 ▸ hpv (Finset.mem_singleton_self _), ?_⟩
      intro hueq
      apply hf.2.1
      simpa only [hueq, Finset.centroid_singleton, id_eq] using hcu
    obtain ⟨v, hv, aFM⟩ := a.exists_min_image Finset.card ha
    have asM (u : Finset (T.index → ℝ × V3)) (hu : u ∈ a) : v ⊆ u := by
      rcases hchain v hv u hu with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (aFM u hu)).symm.subset
    have hnot : ¬ v ⊆ {(p : T.index → ℝ × V3)} := fun h => (z4 v hv).2
      (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr (z4 v hv).1))
    obtain ⟨q, hqv, bEZ⟩ := Finset.not_subset.mp hnot
    have hqp : q ≠ (p : T.index → ℝ × V3) := by
      simpa only [Finset.mem_singleton] using bEZ
    let s : Finset (T.index → ℝ × V3) := {(p : T.index → ℝ × V3), q}
    have hps : (p : T.index → ℝ × V3) ∈ s := Finset.mem_insert_self _ _
    have hsv : s ⊆ v := Finset.insert_subset_iff.mpr
      ⟨(z4 v hv).1, Finset.singleton_subset_iff.mpr hqv⟩
    have hs : s ∈ (T.marked 2).faces :=
      (T.marked 2).down_closed (q7 v hv) hsv ⟨p, hps⟩
    have hcard : s.card = 2 := by simp only [s, Finset.card_pair (Ne.symm hqp)]
    have cKU : f ∈ ((T.marked 2).m6 s).faces := by
      refine ⟨hf.1.1, ?_⟩
      intro y hy
      obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact ⟨u, q7 u hu, hsv.trans (asM u hu), huy⟩
    have brx : x ∈ T.apH s :=
      (T.eEc s).symm.subset
        (((T.marked 2).m6 s).convexHull_subset_space cKU hxf)
    exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨hcard, hps, brx⟩⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨hcard, hps, hx⟩ := mem_iUnion₂.mp hx
    have hxN : x ∈ N.space := SimplicialComplex.zV
      (T.ambient.a04 (Finset.singleton_subset_iff.mpr hps)) hx.1.1
    exact ⟨(T.cpR p).symm.subset ⟨hxN, hx.2⟩,
      T.e3W p hs hcard hps hx.1.1⟩
open Classical in
theorem iXd (p : (T.marked 2).vertices) :
    T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space =
      (⋃ s ∈ (T.marked 2).faces, ⋃ (_ : s.card = 2),
        ⋃ (_ : (p : T.index → ℝ × V3) ∈ s), T.apH s) ∪
          (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) := by
  rw [T.cWy, T.iXk]
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qc X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem fwZ (p : (T.marked 2).vertices)
    (w : ℝ) (hw : w ≠ 0) :
    let Z : Set (T.index → ℝ × V3) :=
      {x | 0 ≤ w * (T.chart (T.aS5 p) (T.inverse x)).2}
    c8 C3 (T.ad3 {(p : T.index → ℝ × V3)} ∩ Z)
      ((T.ak6 {(p : T.index → ℝ × V3)} ∩ Z) ∪
        T.apH {(p : T.index → ℝ × V3)}) ∧
      (((T.ak6 {(p : T.index → ℝ × V3)} ∩ Z) ∪
          T.apH {(p : T.index → ℝ × V3)}) \
        T.apH {(p : T.index → ℝ × V3)}).Nonempty := by
  classical
  let N := T.aiQ p
  let Z : Set (T.index → ℝ × V3) :=
    {x | 0 ≤ w * (T.chart (T.aS5 p) (T.inverse x)).2}
  let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
  let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
  obtain ⟨kF, _, hout⟩ := T.m1o p w hw
  have lW : O ∪ C = (T.ak6 {(p : T.index → ℝ × V3)} ∩ Z) ∪
      T.apH {(p : T.index → ℝ × V3)} := by
    have hq : T.ak6 {(p : T.index → ℝ × V3)} =
        ((N.link p).space ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space) := by
      dsimp only [ak6]
      rw [Finset.centroid_singleton]
      rfl
    rw [hq, T.cpR]
    ext x
    change (x ∈ O ∨ x ∈ C) ↔ _
    simp only [O, C, mem_union, mem_inter_iff]
    tauto
  have hball : c8 C3 (T.ad3 {(p : T.index → ℝ × V3)} ∩ Z)
      ((T.ak6 {(p : T.index → ℝ × V3)} ∩ Z) ∪
        T.apH {(p : T.index → ℝ × V3)}) := by
    change c8 C3 (T.ad3 {(p : T.index → ℝ × V3)} ∩ Z)
      (O ∪ C) at kF
    rwa [lW] at kF
  refine ⟨hball, ?_⟩
  obtain ⟨x, hx, hnot⟩ := hout
  refine ⟨x, lW.subset (Or.inl hx), ?_⟩
  intro hxB
  exact hnot (Or.inr ((T.cpR p).subset hxB))
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY
theorem alo.rrt
    {X ι σ : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R N : Set X}
    (hI : alo e R) (he : j3 e N) (hNR : N ⊆ R)
    (M : σ → Set X) (a3u : ∀ i, M i ⊆ frontier N)
    (j8 : ∀ x ∈ frontier N, x ∈ interior R → ∃ i, x ∈ M i)
    (bNd : ∀ i, IsPreconnected (M i))
    (nZ : ∀ i, (M i ∩ frontier R).Nonempty) :
    alo e N := by
  refine ⟨he, ?_⟩
  intro S hSN hs
  obtain ⟨sphere⟩ := hs
  have aVG : S ⊆ interior R := hSN.trans (interior_mono hNR)
  obtain ⟨D, hDR, ⟨ball⟩⟩ := hI.2 S aVG ⟨sphere⟩
  have blO : D ⊆ interior R := ball.subset_interior hDR aVG
  have hDM (i : σ) : Disjoint D (M i) := by
    have hMS : Disjoint (M i) S :=
      disjoint_interior_frontier.symm.mono (a3u i) hSN
    apply disjoint_left.mpr
    intro x hxD hxM
    have aga : x ∈ interior D := by
      rw [ball.dH8]
      exact ⟨hxD, fun hxS => disjoint_left.mp hMS hxM hxS⟩
    have gb4 : M i ⊆ interior D := by
      apply (bNd i).subset_of_closure_inter_subset isOpen_interior ⟨x, hxM, aga⟩
      rw [ball.aJn, ball.dH8]
      exact fun y hy => ⟨hy.1, fun hyS => disjoint_left.mp hMS hy.2 hyS⟩
    obtain ⟨y, hyM, hyR⟩ := nZ i
    exact hyR.2 (blO (interior_subset (gb4 hyM)))
  have bbm : Disjoint D (frontier N) := by
    apply disjoint_left.mpr
    intro x hxD ag8
    obtain ⟨i, hxi⟩ := j8 x ag8 (blO hxD)
    exact disjoint_left.mp (hDM i) hxD hxi
  have cfZ : IsPreconnected D := by
    rw [← ball.aJn]
    exact ball.cDZ.isPreconnected.closure
  have hDN : D ⊆ interior N := by
    apply cfZ.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨x, hx⟩ := sphere.isConnected.nonempty
      exact ⟨x, ball.aoY hx, hSN hx⟩
    · intro x hx
      have hxN : x ∈ N := he.closed.closure_eq.subset (closure_mono interior_subset hx.1)
      exact (mem_interior_iff_notMem_frontier hxN).mpr
        (fun hxf => disjoint_left.mp bbm hx.2 hxf)
  exact ⟨D, hDN.trans interior_subset, ⟨ball⟩⟩
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab6Y
    {ι : Type*} {e : ι → Qa X0 V3}
    (phi : C(H0, H0)) {R : Set X0} (hI : alo e R)
    {u v : ℝ} {a b : C0}
    (he : j3 e (R ∩ wM phi ⁻¹'
      AddCircle.nV p u v))
    (cW : frontier (R ∩ wM phi ⁻¹'
        AddCircle.nV p u v) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p u v) ∩
        frontier R) ∪
        ((R ∩ wM phi ⁻¹' {a}) ∪
          (R ∩ wM phi ⁻¹' {b})))
    (aqt : ∀ theta ∈ ({a, b} : Set C0),
      ∀ x ∈ R ∩ wM phi ⁻¹' {theta},
        (connectedComponentIn (R ∩ wM phi ⁻¹' {theta}) x ∩
          frontier R).Nonempty) :
    alo e (R ∩ wM phi ⁻¹'
      AddCircle.nV p u v) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let F : Bool → Set X0 := fun side =>
    R ∩ wM phi ⁻¹' {if side then b else a}
  let M (i : Σ side : Bool, F side) := connectedComponentIn (F i.1) i.2
  have a3u (i : Σ side : Bool, F side) : M i ⊆ frontier
      (R ∩ wM phi ⁻¹' AddCircle.nV p u v) := by
    intro x hx
    have hxF := connectedComponentIn_subset (F i.1) i.2 hx
    rw [cW]
    apply Or.inr
    rcases i with ⟨side, y⟩
    cases side
    · exact Or.inl hxF
    · exact Or.inr hxF
  apply hI.rrt he inter_subset_left M a3u
  · intro x hx aga
    rw [cW] at hx
    rcases hx with ajL | hxa | hxb
    · exact (ajL.2.2 aga).elim
    · exact ⟨⟨false, ⟨x, hxa⟩⟩, mem_connectedComponentIn hxa⟩
    · exact ⟨⟨true, ⟨x, hxb⟩⟩, mem_connectedComponentIn hxb⟩
  · intro i
    exact isPreconnected_connectedComponentIn
  · rintro ⟨side, x⟩
    cases side
    · exact aqt a (Or.inl rfl) x x.property
    · exact aqt b (Or.inr rfl) x x.property
theorem ab6Z
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    (phi : C(H0, H0)) {R : Set X0} (hI : alo e R) {a b : ℝ}
    (aJO : ∀ side : Bool,
      let N := R ∩ wM phi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    (aqt : ∀ theta ∈ ({a, b} : Set ℝ),
      ∀ x ∈ R ∩ wM phi ⁻¹' {(theta : C0)},
        (connectedComponentIn (R ∩ wM phi ⁻¹' {(theta : C0)}) x ∩
          frontier R).Nonempty) :
    ∀ side : Bool, alo e (R ∩ wM phi ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)) := by
  intro side
  apply ab6Y phi hI
    (aJO side).1 (aJO side).2
  intro theta lX
  rcases lX with rfl | rfl
  · exact aqt a (Or.inl rfl)
  · exact aqt b (Or.inr rfl)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rr8
    {ι : Type*} {e : ι → Qa X0 V3}
    (phi psi : C(H0, H0)) {R D : Set X0} (hR : Qh R)
    {cut a b : ℝ} (ha : cut < a) (hab : a ≤ b) (hb : b < cut + p)
    (he : j3 e (R ∩ aau phi ⁻¹'
      AddCircle.nV p a b))
    (cW : frontier (R ∩ aau phi ⁻¹'
        AddCircle.nV p a b) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    (hD : IsClosed D) (hDR : D ⊆ interior R)
    (nT : ∀ x ∉ D, q5 psi x = q5 phi x)
    (kO : ∀ x ∈ D, aau psi x ≠ (a : C0) ∧
      aau psi x ≠ (b : C0)) :
    j3 e (R ∩ aau psi ⁻¹' AddCircle.nV p a b) ∧
      frontier (R ∩ aau psi ⁻¹' AddCircle.nV p a b) =
        ((R ∩ aau psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
          ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
            (R ∩ aau psi ⁻¹' {(b : C0)})) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let q (f : C(H0, H0)) : C(R, C0) :=
    (aau f).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hset (f : C(H0, H0)) (A : Set C0) :
      Subtype.val '' ((q f) ⁻¹' A) = R ∩ aau f ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  have aQt (f : C(H0, H0)) :
      Subtype.val '' ((q f) ⁻¹' frontier (AddCircle.nV p a b)) =
        (R ∩ aau f ⁻¹' {(a : C0)}) ∪
          (R ∩ aau f ⁻¹' {(b : C0)}) := by
    rw [AddCircle.d0i p ha hab hb]
    rw [show ({(a : C0), (b : C0)} : Set C0) = {(a : C0)} ∪ {(b : C0)} by
      ext; simp [or_comm], preimage_union, image_union, hset, hset]
  have he' : j3 e (Subtype.val '' ((q phi) ⁻¹' AddCircle.nV p a b)) := by
    rw [hset]; exact he
  have hf' : frontier (Subtype.val '' ((q phi) ⁻¹' AddCircle.nV p a b)) =
      (Subtype.val '' ((q phi) ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        Subtype.val '' ((q phi) ⁻¹' frontier (AddCircle.nV p a b)) := by
    rw [aQt, hset]; exact cW
  obtain ⟨hPL, hf⟩ := acr.m8O
    hR (q phi) (q psi) (AddCircle.br5 p a b).isClosed
    he' hf' hD hDR
    (by
      intro x hx
      change aau psi x = aau phi x
      rw [bBy, bBy, nT x hx])
    (by
      intro x hx
      rw [AddCircle.d0i p ha hab hb]
      exact fun h => h.elim (kO x hx).1 (kO x hx).2)
  rw [hset] at hPL
  rw [aQt, hset] at hf
  exact ⟨hPL, hf⟩
theorem ab5m
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    (phi psi : C(H0, H0)) {R D : Set X0} (hR : IsCompact R)
    {cut a b : ℝ} (ha : cut < a) (hab : a < b) (hb : b < cut + p)
    (aJO : ∀ side : Bool,
      let N := R ∩ aau phi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    (hD : IsClosed D) (hDR : D ⊆ interior R)
    (nT : ∀ x ∉ D, q5 psi x = q5 phi x)
    (kO : ∀ x ∈ D, aau psi x ≠ (a : C0) ∧
      aau psi x ≠ (b : C0)) :
    ∀ side : Bool,
      let N := R ∩ aau psi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau psi ⁻¹' {(b : C0)})) := by
  intro side
  cases side
  · exact rr8 phi psi hR
      ha hab.le hb (aJO false).1 (aJO false).2 hD hDR nT kO
  · have hf : frontier (R ∩ aau phi ⁻¹'
        AddCircle.nV p b (a + p)) =
        ((R ∩ aau phi ⁻¹' AddCircle.nV p b (a + p)) ∩
          frontier R) ∪ ((R ∩ aau phi ⁻¹' {(b : C0)}) ∪
            (R ∩ aau phi ⁻¹' {((a + p : ℝ) : C0)})) := by
      rw [AddCircle.coe_add_period, union_comm (R ∩ aau phi ⁻¹' {(b : C0)})]
      exact (aJO true).2
    obtain ⟨hPL, cW⟩ := rr8
      phi psi hR (cut := (a + b) / 2) (by linarith : (a + b) / 2 < b)
      (by linarith : b ≤ a + p) (by linarith : a + p < (a + b) / 2 + p)
      (aJO true).1 hf hD hDR nT (by
        intro x hx
        rw [AddCircle.coe_add_period]
        exact ⟨(kO x hx).2, (kO x hx).1⟩)
    rw [AddCircle.coe_add_period,
      union_comm (R ∩ aau psi ⁻¹' {(b : C0)})] at cW
    exact ⟨hPL, cW⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry amA
namespace PoincareMT.aY.acr
open Classical in
theorem abZN
    {E : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsPathConnected K.space) (hLK : L ≤ K)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces then 1 else 2)
    (delta : AddCircle (4 * (128 : ℝ)) ≃ₜ L.space)
    (hbij : Function.Bijective (FundamentalGroup.map
      ((ContinuousMap.inclusion (SimplicialComplex.zV hLK)).comp
        (delta : C(AddCircle (4 * (128 : ℝ)), L.space))) 0))
    (hlocal : ∀ x : L.space,
      ∃ c : Qa (L.space × Ico (0 : ℝ) 1) K.space,
        aeM x ∈ c.source ∧ ∀ a, aeM a ∈ c.source →
          c (aeM a) = Set.inclusion (SimplicialComplex.zV hLK) a) :
    False := by
  let inclusion := ContinuousMap.inclusion (SimplicialComplex.zV hLK)
  have hgen : Function.Surjective (FundamentalGroup.map inclusion (delta 0)) := by
    intro z
    obtain ⟨a, ha⟩ := hbij.2 z
    refine ⟨FundamentalGroup.map (delta : C(AddCircle (4 * (128 : ℝ)), L.space)) 0 a, ?_⟩
    rw [FundamentalGroup.map_comp, MonoidHom.comp_apply] at ha
    exact ha
  obtain ⟨_, Q, _, hcv, hne, H, _, _⟩ := abZh
    K L hK hpure abz hconn hLK gamma kN fq (delta 0) hgen hlocal
  let : ContractibleSpace Q := hcv.contractibleSpace (hne.mono interior_subset)
  let : ContractibleSpace K.space := H.contractibleSpace
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let : Nontrivial (FundamentalGroup (AddCircle (4 * (128 : ℝ))) 0) :=
    AddCircle.abZO _
  let : Nontrivial (FundamentalGroup K.space (inclusion (delta 0))) := hbij.1.nontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne (FundamentalGroup K.space (inclusion (delta 0)))
  exact hab (Subsingleton.elim _ _)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set PreAbstractSimplicialComplex.afK
open AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem ro6
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hconn : IsConnected K.space)
    (x : K.space) [IsCyclic (FundamentalGroup K.space x)] :
    letI : Fintype K.vertices := (K.asy hK).fintype
    let KA := K.lJ.toPreAbstractSimplicialComplex
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR KA)) + 1 := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let : ConnectedSpace K.space := isConnected_iff_connectedSpace.mp hconn
  let : LocallyPathConnectedSpace K.space := K.locallyPathConnectedSpace_of_finite hK
  let : PathConnectedSpace K.space := .of_locallyPathConnectedSpace
  let H := K.buq
  let q := H.symm x
  let : PathConnectedSpace K.lJ.toPreAbstractSimplicialComplex.asf :=
    H.symm.surjective.pathConnectedSpace H.symm.continuous
  let : IsCyclic (FundamentalGroup K.space (H q)) := by
    have hq : H q = x := H.apply_symm_apply x
    rw [hq]
    infer_instance
  let : IsCyclic (FundamentalGroup
      K.lJ.toPreAbstractSimplicialComplex.asf q) :=
    isCyclic_of_injective (FundamentalGroup.map ⟨H, H.continuous⟩ q)
      (FundamentalGroup.dJ2 ⟨H, H.continuous⟩ ⟨H.symm, H.symm.continuous⟩
        H.left_inv q)
  exact abYh _
    K.lJ.singleton_mem q
open Classical in
theorem ro5
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (x : K.space) [IsCyclic (FundamentalGroup K.space x)] :
    K.aiu = 2 := by
  classical
  by_contra hne
  have hlo := (K.mVJ hK hpure hconn abz
    k9 number aBt sign hcancel hne).2
  have hhi := K.ro6 hK hconn x
  dsimp only at hlo hhi
  omega
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open scoped unitInterval
namespace PoincareMT.aY.dO.Annuli
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
local notation "Ann" => m9 1 (1 / 8 : ℝ)
local notation "J" => Icc (-1 : ℝ) 1
variable {E X : Type*} [Qd E] [Qc X]
  {W N S B : Set E}
theorem acBg
    (c : Ann ≃ₜ N) (gamma : Q2 ≃ₜ S) (hSN : S ⊆ N) (hNW : N ⊆ W)
    (lP : ∀ x : Ann, (c x : E) ∈ S ↔ depth 1 x = 0)
    (side : Bool) (hBN : B ⊆ N)
    (oW : ∀ x : Ann, (c x : E) ∈ B ↔
      depth 1 x = if side then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
    (j : C(W, X)) :
    ∃ k : C(Q2, B),
      (j.comp ((ContinuousMap.inclusion (hBN.trans hNW)).comp k)).Homotopic
        (j.comp ((ContinuousMap.inclusion (hSN.trans hNW)).comp (gamma : C(Q2, S)))) := by
  obtain ⟨e, _, he⟩ := PoincareMT.aY.gU3
  let g : C(Q2, N) := ⟨fun u ↦ ⟨gamma u, hSN (gamma u).property⟩,
    (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
  let q : C(Q2, Q2 ×ˢ J) :=
    ⟨fun u ↦ e (c.symm (g u)), e.continuous.comp (c.symm.continuous.comp g.continuous)⟩
  have ajO (u : Q2) : (q u : (Fin 2 → ℝ) × ℝ).2 = 0 := by
    change (e (c.symm (g u)) : (Fin 2 → ℝ) × ℝ).2 = 0
    rw [he, (lP (c.symm (g u))).mp (by
      rw [c.apply_symm_apply]
      exact (gamma u).property), mul_zero]
  let a : ℝ := if side then 1 else -1
  have hta (t : unitInterval) : (t : ℝ) * a ∈ J := by
    cases side <;> simp only [a, Bool.false_eq_true, if_false, if_true, mul_one, mul_neg_one]
    all_goals constructor <;> linarith [t.property.1, t.property.2]
  let p : C(unitInterval × Q2, Q2 ×ˢ J) := {
    toFun := fun z ↦ ⟨((q z.2 : (Fin 2 → ℝ) × ℝ).1, (z.1 : ℝ) * a),
      (q z.2).property.1, hta z.1⟩
    continuous_toFun := by fun_prop }
  let m : C(unitInterval × Q2, N) :=
    ⟨fun z ↦ c (e.symm (p z)), c.continuous.comp (e.symm.continuous.comp p.continuous)⟩
  have hm0 (u : Q2) : m (0, u) = g u := by
    have hp : p (0, u) = q u := by
      apply Subtype.ext
      change ((q u : (Fin 2 → ℝ) × ℝ).1, (0 : ℝ) * a) = (q u).val
      apply Prod.ext
      · rfl
      · change (0 : ℝ) * a = (q u : (Fin 2 → ℝ) × ℝ).2
        rw [zero_mul, ajO]
    change c (e.symm (p (0, u))) = g u
    rw [hp]
    exact (congrArg c (e.symm_apply_apply _)).trans (c.apply_symm_apply _)
  have hmB (u : Q2) : (m (1, u) : E) ∈ B := by
    apply (oW _).mpr
    have ht := he (e.symm (p (1, u)))
    rw [e.apply_symm_apply] at ht
    change (1 : ℝ) * a = 8 * depth 1 (e.symm (p (1, u))) at ht
    cases side <;> simp only [a, Bool.false_eq_true, if_false, if_true] at ht ⊢ <;> linarith
  let k : C(Q2, B) := ⟨fun u ↦ ⟨m (1, u), hmB u⟩,
    (continuous_subtype_val.comp
      (m.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine ⟨k, ⟨?_⟩⟩
  exact {
    toFun := fun z ↦ j ⟨m (unitInterval.symm z.1, z.2),
      hNW (m (unitInterval.symm z.1, z.2)).property⟩
    continuous_toFun := j.continuous.comp ((continuous_subtype_val.comp
      (m.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd))).subtype_mk _)
    map_zero_left := by intro u; simp only [unitInterval.symm_zero]; rfl
    map_one_left := by
      intro u
      simp only [unitInterval.symm_one]
      exact (congrArg j (Subtype.ext (congrArg (fun x : N ↦ (x : E)) (hm0 u)))).trans
        (congrArg j (Subtype.ext rfl)) }
theorem acBh
    [Qe ℝ E]
    (c : Ann ≃ₜ N) (gamma : Q2 ≃ₜ S) (hSN : S ⊆ N) (hNW : N ⊆ W)
    (lP : ∀ x : Ann, (c x : E) ∈ S ↔ depth 1 x = 0)
    (side : Bool) (hBN : B ⊆ N)
    (oW : ∀ x : Ann, (c x : E) ∈ B ↔
      depth 1 x = if side then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
    (j : C(W, X))
    (anv : ¬ (j.comp
      ((ContinuousMap.inclusion (hSN.trans hNW)).comp (gamma : C(Q2, S)))).Nullhomotopic)
    {T Q : Set E} (hTW : T ⊆ W) (hBT : B ⊆ T) :
    ¬ c8 (ℝ × ℝ) T Q := by
  intro aj9
  obtain ⟨k, hk⟩ := acBg c gamma hSN hNW lP
    side hBN oW j
  obtain ⟨_, D, _, hcv, hne, H, _, _⟩ := aj9
  let : ContractibleSpace D := hcv.contractibleSpace (hne.mono interior_subset)
  let : ContractibleSpace T := H.contractibleSpace
  let kT : C(Q2, T) := (ContinuousMap.inclusion hBT).comp k
  let jT : C(T, X) := j.comp (ContinuousMap.inclusion hTW)
  obtain ⟨x, hx⟩ := ((id_nullhomotopic T).comp_left kT).comp_right jT
  exact anv ⟨x, hk.symm.trans hx⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU.bbC
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ P2} {j : P2 → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : wZ.m9 8 1} {W : Set s.Carrier} {ε : ℝ}
  (N : bbC step D.endpoint R wS a b W ε)
  (aq5 : D.K.space = wZ.m9 8 1)
include aq5
set_option maxHeartbeats 800000 in
theorem acym
    (hW : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    (B : SimplicialComplex ℝ V3)
    (q7 : B.faces = (fun face ↦ face.image (N.motion.map 1)) '' N.arP.faces)
    (edge : Finset V3) (heK : edge ∈ N.arP.faces) (he2 : edge.card = 2)
    (as4 : ∀ x ∈ edge, (N.coordinates x).2 = 0)
    (ca4 : ∀ x ∈ edge, (N.coordinates (N.motion.map 1 x)).2 = 0)
    (p : V3)
    (hp : p ∈ N.motion.map 1 '' intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (hpJ : p ∈ interior N.support.space) (hpR : 0 < (N.coordinates p).1.1)
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : Qa V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, x ∈ B.space ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, (T x).2 = (N.coordinates x).2 := by
  classical
  let K := N.arP
  have hK : K.faces.Finite := N.ci7.subset N.bQ7
  have hHK : K.n9 (N.motion.map 1) :=
    fun face n8 ↦ N.bQ6 face (N.bQ7 n8)
  have a8c : B = hHK.afc (N.motion.map 1).injective.injOn := by
    ext1
    exact q7.trans (hHK.aq0 _).symm
  have hB : B.faces.Finite := by
    rw [a8c]
    exact hHK.apx (N.motion.map 1).injective.injOn hK
  obtain ⟨z, brH, rfl⟩ := hp
  have hzJ : z ∈ interior N.support.space := by
    have hi := ((N.motion.map 1).image_interior N.support.space).trans (congrArg interior (N.motion.carrier 1))
    obtain ⟨x, hx, hxeq⟩ := hi.symm.subset hpJ
    exact (N.motion.map 1).injective hxeq ▸ hx
  have hzR : 0 < (N.coordinates z).1.1 := (N.height 1 z) ▸ hpR
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have dYJ : convexHull ℝ (edge : Set V3) ⊆ {x | ell x = 0} :=
    convexHull_min as4 ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap)
  have cUF : (N.coordinates z).2 = 0 := dYJ (intrinsicInterior_subset brH)
  have eZn : z ∈ K.space := K.convexHull_subset_space heK (intrinsicInterior_subset brH)
  have mPB := N.nf6 eZn hzJ hzR
  obtain ⟨mo, abH⟩ :=
    N.rBM aq5 hW (N.bKl.subset eZn) hzJ hzR cUF
  have heB : edge.image (N.motion.map 1) ∈ B.faces := by
    rw [a8c]
    exact (hHK.aNm (N.motion.map 1).injective.injOn
      (K.subset_space heK)).mpr heK
  have cc5 : N.motion.map 1 z ∈ convexHull ℝ (edge.image (N.motion.map 1) : Set V3) := by
    rw [Finset.coe_image, ← hHK.image_convexHull heK]
    exact mem_image_of_mem (N.motion.map 1) (intrinsicInterior_subset brH)
  have f8o : N.motion.map 1 z ∈
      intrinsicInterior ℝ (convexHull ℝ (edge.image (N.motion.map 1) : Set V3)) := by
    obtain ⟨face, n8, a7e⟩ := B.aYl hB
      (B.convexHull_subset_space heB cc5)
    have hsub := B.aIr n8 heB a7e cc5
    obtain ⟨f8p, e2j, rfl⟩ := q7.subset n8
    have a9M : z ∈ convexHull ℝ (f8p : Set V3) := by
      have hm := intrinsicInterior_subset a7e
      rw [Finset.coe_image, ← hHK.image_convexHull e2j] at hm
      exact (N.motion.map 1).injective.mem_set_image.mp hm
    have fCK := K.aIr heK e2j brH a9M
    have heq := Finset.Subset.antisymm hsub (Finset.image_subset_image fCK)
    exact heq ▸ a7e
  exact khr K B hK (N.motion.map 1) hHK (N.motion.map 1).injective
    a8c N.parameter N.bYV
    (N.c49.mono N.bKl.subset) edge heK he2 ell as4 ca4 z brH mPB
    mo abH
    (fun x hx hn ↦ N.signs x (N.bQ7 hx) hn 1)
    (N.motion.map 1 z) f8o O hO hpO
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU.bbC
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ P2} {j : P2 → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : wZ.m9 8 1} {W : Set s.Carrier} {ε : ℝ}
  (N : bbC step D.endpoint R wS a b W ε)
  (aq5 : D.K.space = wZ.m9 8 1)
include aq5
set_option maxHeartbeats 800000 in
theorem acyi
    (hW : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    (B : SimplicialComplex ℝ V3)
    (q7 : B.faces = (fun face ↦ face.image (N.motion.map 1)) '' N.arP.faces)
    (p : V3) (hpB : p ∈ B.vertices) (hpJ : p ∈ interior N.support.space)
    (hpR : 0 < (N.coordinates p).1.1) (hpzero : (N.coordinates p).2 = 0)
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : Qa V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, (N.coordinates x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ B.space ↔ (T x).2 = 0 := by
  classical
  let K := N.arP
  have hK : K.faces.Finite := N.ci7.subset N.bQ7
  have hHK : K.n9 (N.motion.map 1) :=
    fun face n8 => N.bQ6 face (N.bQ7 n8)
  have a8c : B = hHK.afc (N.motion.map 1).injective.injOn := by
    ext1
    exact q7.trans (hHK.aq0 _).symm
  have mPL : B.vertices = N.motion.map 1 '' K.vertices := by
    rw [a8c]
    exact hHK.aTS _
  obtain ⟨v, hvK, rfl⟩ := mPL.subset hpB
  have hvJ : v ∈ interior N.support.space := by
    have hi := ((N.motion.map 1).image_interior N.support.space).trans (congrArg interior (N.motion.carrier 1))
    obtain ⟨x, hx, hxeq⟩ := hi.symm.subset hpJ
    exact (N.motion.map 1).injective hxeq ▸ hx
  have hvR : 0 < (N.coordinates v).1.1 := (N.height 1 v) ▸ hpR
  have aom : (N.coordinates v).2 = 0 := by
    have hs : ({v} : Finset V3) ∈ K.faces := hvK
    exact N.nf5 {v} hs (by simpa using hpzero) v (by simp)
  have f7r : v ∈ K.space := K.vertices_subset_space hvK
  have f8n := N.nf6 f7r hvJ hvR
  obtain ⟨n, P, hPi, hP, hPs⟩ := q1m K hK
    N.bYV (N.c49.mono N.bKl.subset) hvK f8n
  obtain ⟨aUI, hpos, hneg⟩ := N.acyg aq5 hW hvK hvJ hvR aom
  let A := N.bQ6.afc (N.motion.map 1).injective.injOn
  have hA : A.faces.Finite := N.bQ6.apx
    (N.motion.map 1).injective.injOn N.ci7
  have hAs : A.space = N.support.space := by
    rw [N.bQ6.akX, N.subdivision.aaN]
    exact N.motion.carrier 1
  have hBA : B ≤ A := by
    intro face n8
    obtain ⟨g, hg, rfl⟩ := q7.subset n8
    exact (N.bQ6.aq0 _).symm.subset
      ⟨g, N.bQ7 hg, rfl⟩
  have ace : (B.link (N.motion.map 1 v)).space = N.motion.map 1 '' (K.link v).space := by
    rw [a8c]
    exact hHK.blI (N.motion.map 1).injective.injOn hvK
  exact khv K B A hK hA hBA (N.motion.map 1) hHK
    (N.motion.map 1).injective v hpB (hAs.symm ▸ hpJ) ace N.coordinates hpzero P hP hPi hPs
    aUI hpos hneg
    (fun x hx hn => N.signs x (N.bQ7 hx) hn 1)
    O hO hpO
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qd U] [Qe ℝ U]
  [Qd V] [Qe ℝ V]
  [Qc M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier}
  {D : aLz step K₀ A₀ j R wS}
theorem dvF.nfY
    (F : dvF D) :
    ∃ G : I → t.Carrier ≃ₜ t.Carrier,
      Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
      Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
        (G a) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
      F.composite 1 ∘ D.endpoint = G 1 ∘ j := by
  obtain ⟨H, hH, hHi, hzero, aKF, hfinal⟩ := D.nfY
  let G (a : I) := (H a).trans (F.composite a)
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · exact F.acxw.comp (continuous_fst.prodMk hH)
  · exact hHi.comp (continuous_fst.prodMk F.acxx)
  · intro x
    change F.composite 0 (H 0 x) = x
    rw [hzero, F.acxy]
  · intro a
    constructor
    · change (H a) ⁻¹' ((F.composite a) ⁻¹' (t.projection ⁻¹' R)) = _
      rw [F.iTY, (aKF a).1]
    · change (H a) ⁻¹' ((F.composite a) ⁻¹' (t.projection ⁻¹' wS)) = _
      rw [F.rBB, (aKF a).2]
  · have he : D.endpoint = D.initial.map := D.dYI.symm
    rw [he, hfinal]
    rfl
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.cjy
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : D.K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjy step D.K D.endpoint R a b W ε)
theorem iT0
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.fixed.space) (hvJ : v ∈ interior N.support.space)
    (aom : (N.coordinates v).2 = 0) :
    ∃ H : Qa V3 C3,
      (0 : V3) ∈ H.source ∧ H 0 = 0 ∧
      k7 H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ (fun x : V3 ↦ -v + x) '' N.arP.space ↔
        (H z).1.1 = 0) ∧
      ∀ z ∈ H.source, (N.coordinates z).2 = 0 ↔ (H z).2 = 0 := by
  obtain ⟨x, y, left, right, T, coord, hxl, hyr, dA2, f9P, hxz, hyz,
    hleq, hreq, hzT, aGz, aw1, e18, e19⟩ :=
    N.mWg hW hv hvJ aom
  let p := step.projection ∘ step.inclusion
  let Q := N.chart
  let w := N.window
  let z₀ := Q.symm v
  have hzQ : z₀ ∈ Q.source := Q.map_target (N.aTZ (interior_subset hvJ))
  have hQz : Q z₀ = v := Q.right_inv (N.aTZ (interior_subset hvJ))
  let V₀ := (w.left.target ∩ w.left.symm ⁻¹' left.source) ∩
    (w.right.target ∩ w.right.symm ⁻¹' right.source)
  have hV₀ : IsOpen V₀ := (w.left.symm.isOpen_inter_preimage left.open_source).inter
    (w.right.symm.isOpen_inter_preimage right.open_source)
  have hzV : z₀ ∈ V₀ := by
    have hl : w.left (D.endpoint x) = z₀ := by rw [congrFun w.aU2]; exact hxz
    have hr : w.right (D.endpoint y) = z₀ := by rw [congrFun w.arF]; exact hyz
    refine ⟨⟨hl ▸ w.left.map_source hxl, ?_⟩,
      ⟨hr ▸ w.right.map_source hyr, ?_⟩⟩
    · change w.left.symm z₀ ∈ left.source
      rw [← hl, w.left.left_inv hxl]
      exact dA2
    · change w.right.symm z₀ ∈ right.source
      rw [← hr, w.right.left_inv hyr]
      exact f9P
  have dtZ (B₀ B₁ : Qa t.Carrier s.Carrier)
      (hB₀ : (B₀ : t.Carrier → s.Carrier) = p)
      (hB₁ : (B₁ : t.Carrier → s.Carrier) = p) (z : s.Carrier)
      (hz : z ∈ B₀.target ∩ B₀.symm ⁻¹' B₁.source) :
      (z ∈ p '' (D.endpoint '' D.K.space ∩ B₀.source) ↔
        z ∈ p '' (D.endpoint '' D.K.space ∩ B₁.source)) := by
    have hp : p (B₀.symm z) = z := by rw [← hB₀]; exact B₀.right_inv hz.1
    have hBz := B₀.map_target hz.1
    constructor
    · rintro ⟨u, ⟨hu, huB⟩, huz⟩
      have heu : u = B₀.symm z := B₀.injOn huB hBz
        (by rw [hB₀]; exact huz.trans hp.symm)
      exact ⟨u, ⟨hu, heu.symm ▸ hz.2⟩, huz⟩
    · rintro ⟨u, ⟨hu, huB⟩, huz⟩
      have heu : u = B₀.symm z := B₁.injOn huB hz.2
        (by rw [hB₁]; exact huz.trans hp.symm)
      exact ⟨u, ⟨hu, heu.symm ▸ hBz⟩, huz⟩
  obtain ⟨i, hzi⟩ := s.cover z₀
  let A₀ := (s.charts i).symm.trans Q
  let B₀ := (s.charts i).symm.trans T
  let F := A₀.symm.trans B₀
  have hF : F ∈ jz V3 :=
    (jz V3).trans
      ((jz V3).symm (N.dZf i)) (aw1 i)
  have hvA : v ∈ A₀.target := ⟨N.aTZ (interior_subset hvJ), hzi⟩
  have hvB : A₀.symm v ∈ B₀.source := by
    refine ⟨(s.charts i).map_source hzi, ?_⟩
    change (s.charts i).symm ((s.charts i) z₀) ∈ T.source
    rw [(s.charts i).left_inv hzi]
    exact hzT
  have hvF : v ∈ F.source := ⟨hvA, hvB⟩
  have cpA (z : V3) (hz : z ∈ F.source) : F z = T (Q.symm z) := by
    change T ((s.charts i).symm ((s.charts i) (Q.symm z))) = T (Q.symm z)
    rw [(s.charts i).left_inv hz.1.2]
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have dt0 : shift.symm 0 = v := by rw [← hshift, shift.symm_apply_apply]
  let b7S := coord.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let H₀ := shift.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (F.trans b7S.toHomeomorph.toOpenPartialHomeomorph)
  let O := shift '' (interior N.support.space ∩ (Q.target ∩ Q.symm ⁻¹' V₀))
  have hO : IsOpen O := shift.toHomeomorph.isOpenMap _
    (isOpen_interior.inter (Q.symm.isOpen_inter_preimage hV₀))
  let H := H₀.restrOpen O hO
  have a6S : (0 : V3) ∈ H.source := by
    refine ⟨⟨mem_univ _, ?_, mem_univ _⟩, ?_⟩
    · change shift.symm 0 ∈ F.source
      rw [dt0]
      exact hvF
    · exact ⟨v, ⟨hvJ, N.aTZ (interior_subset hvJ), hzV⟩, hshift⟩
  have bkv : H 0 = 0 := by
    change b7S (F (shift.symm 0)) = 0
    rw [dt0, cpA v hvF, aGz]
    exact map_zero coord
  have aNc : k7 H.symm H.target := by
    have fO := hF.2.comp
      (adV b7S.symm.toContinuousAffineMap isOpen_univ)
    have kJ := (adV
      shift.toContinuousAffineMap isOpen_univ).comp fO
    apply kJ.mono H.open_target
    intro z hz
    exact ⟨⟨mem_univ _, hz.1.1.2⟩, mem_univ _⟩
  have ju (z : V3) : (N.coordinates (shift z)).2 = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  refine ⟨H, a6S, bkv, aNc, ?_⟩
  suffices ∀ z ∈ H.source,
      (z ∈ shift '' N.arP.space ↔ (H z).1.1 = 0) ∧
        ((N.coordinates z).2 = 0 ↔ (H z).2 = 0) from
    ⟨fun z hz ↦ (this z hz).1, fun z hz ↦ (this z hz).2⟩
  intro z hz
  let u := shift.symm z
  let y' := Q.symm u
  have huF : u ∈ F.source := hz.1.2.1
  have huJ : u ∈ interior N.support.space := by
    obtain ⟨a, ha, haz⟩ := hz.2
    change shift.symm z ∈ interior N.support.space
    rw [← haz, shift.symm_apply_apply]
    exact ha.1
  have hyV : y' ∈ V₀ := by
    obtain ⟨a, ha, haz⟩ := hz.2
    change Q.symm (shift.symm z) ∈ V₀
    rw [← haz, shift.symm_apply_apply]
    exact ha.2.2
  have hyQ : y' ∈ Q.source := Q.map_target (N.aTZ (interior_subset huJ))
  have hyT : y' ∈ T.source := by
    have h := huF.2.2
    change (s.charts i).symm ((s.charts i) y') ∈ T.source at h
    rwa [(s.charts i).left_inv huF.1.2] at h
  have hQy : Q y' = u := Q.right_inv (N.aTZ (interior_subset huJ))
  have e2a : u ∈ N.arP.space ↔
      y' ∈ p '' (D.endpoint '' D.K.space ∩ w.right.source) := by
    rw [N.bKl, N.ayU]
    constructor
    · rintro ⟨⟨q, ⟨hq, hqT⟩, hqu⟩, _⟩
      refine ⟨q, ⟨hq, hqT.1⟩, ?_⟩
      have hqQ : w.right q ∈ Q.source := hqT.2
      rw [congrFun w.arF q] at hqQ
      apply Q.injOn hqQ hyQ
      change Q (w.right q) = u at hqu
      rw [congrFun w.arF q] at hqu
      exact hqu.trans hQy.symm
    · rintro ⟨q, ⟨hq, hqw⟩, hqy⟩
      refine ⟨⟨q, ⟨hq, hqw, ?_⟩, ?_⟩, interior_subset huJ⟩
      · change w.right q ∈ Q.source
        rw [congrFun w.arF q]
        change p q ∈ Q.source
        rw [hqy]
        exact hyQ
      · change Q (w.right q) = u
        rw [congrFun w.arF q]
        change Q (p q) = u
        rw [hqy, hQy]
  have dXK : (N.coordinates u).2 = 0 ↔
      y' ∈ p '' (D.endpoint '' D.K.space ∩ w.left.source) := by
    have h := (N.eih y' hyQ).symm
    change (N.coordinates (Q y')).2 = 0 ↔
      y' ∈ p '' (D.endpoint '' D.K.space ∩ w.left.source) at h
    rwa [hQy] at h
  have wL : z ∈ shift '' N.arP.space ↔ u ∈ N.arP.space := by
    constructor
    · rintro ⟨q, hq, hqz⟩
      change shift.symm z ∈ N.arP.space
      rwa [← hqz, shift.symm_apply_apply]
    · intro h
      exact ⟨u, h, shift.apply_symm_apply z⟩
  have e2b : (N.coordinates z).2 = (N.coordinates u).2 := by
    have hh := ju u
    change (N.coordinates (shift (shift.symm z))).2 = (N.coordinates u).2 at hh
    simpa only [shift.apply_symm_apply] using hh
  have anh : H z = coord (T y') := by
    change b7S (F u) = coord (T y')
    rw [cpA u huF]
    rfl
  constructor
  · rw [wL, e2a, dtZ w.right right w.arF hreq y' hyV.2,
      e19 y' hyT, anh]
  · rw [e2b, dXK, dtZ w.left left w.aU2 hleq y' hyV.1,
      e18 y' hyT, anh]
end Geometry.aaU.cjy
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem acry
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3}
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Source K : SimplicialComplex ℝ V2) (axH : Source.faces.Finite) (hK : K.faces.Finite)
    (hKs : K.space = Ann)
    {f g : V2 → X} (hf : e5 e f Source.space)
    (hg : e5 e g K.space) (hfi : InjOn f Source.space) (hgi : InjOn g K.space)
    (R : Set X) (hfR : MapsTo f Source.space R) (hgR : MapsTo g K.space R)
    (hfp : ∀ x ∈ Source.space, f x ∈ frontier R ↔ x ∈ frontier Source.space)
    (hgp : ∀ x ∈ K.space, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (hconnected : IsPreconnected (Source.space \ frontier Source.space))
    (fq : ∀ x ∈ frontier Ann, g x ∈ f '' Source.space →
      ∃ C : aes e (f '' Source.space) (g '' K.space) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (hpoint : ((f '' Source.space) ∩ (g '' frontier Ann)).Nonempty)
    {Z : Set X} (hZ : IsClosed Z) (hZT : Disjoint Z (g '' K.space)) :
    ∃ (H : X ≃ₜ X) (k : V2 → X),
      e5 e k Source.space ∧ InjOn k Source.space ∧ MapsTo k Source.space R ∧
      (∀ x ∈ Source.space, k x ∈ frontier R ↔ x ∈ frontier Source.space) ∧
      EqOn k (H ∘ f) (Source.space ∩ frontier Source.space) ∧
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      H ⁻¹' (g '' K.space) = g '' K.space ∧ H ⁻¹' R = R ∧ EqOn H id Z ∧
      (∀ x ∈ frontier Ann, g x ∈ k '' Source.space →
        ∃ C : aes e (k '' Source.space) (g '' K.space) (g x) true,
          ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
      (∀ x ∈ interior Ann, g x ∈ k '' Source.space →
        Nonempty (aes e (k '' Source.space) (g '' K.space) (g x) false)) ∧
      Nonempty (aIt Source.space Ann k g (frontier Ann)) := by
  classical
  have aq5 : Qh Ann := hKs ▸ K.adC hK
  have bw5 : frontier Ann ⊆ K.space := aq5.isClosed.frontier_subset.trans hKs.symm.subset
  obtain ⟨c, N, L, H, hc, hN, hNK, hLN, hLs, acrN, apQ, aNc, hHT, hHR,
      hHZ, aeu, j8, ac6, aaD, acrO, acrP⟩ :=
    acrQ hcover he Source K axH hK hKs hf hg hfi hgi
      R hgR hgp fq hZ hZT
  have hNs := hNK.aaN.trans hKs
  have bDZ : H ⁻¹' frontier R = frontier R := by rw [H.preimage_frontier, hHR]
  have hfH := hf.cwp Source axH H hcover apQ
  have hfHi : InjOn (H ∘ f) Source.space := fun x hx y hy hh => hfi hx hy (H.injective hh)
  have hfHR : MapsTo (H ∘ f) Source.space R := fun x hx => hHR.symm.subset (hfR hx)
  have rz8 : ∀ x ∈ Source.space, (H ∘ f) x ∈ frontier R ↔ x ∈ frontier Source.space := by
    intro x hx
    exact (Set.ext_iff.mp bDZ (f x)).trans (hfp x hx)
  have himage : (H ∘ f) '' Source.space = H '' (f '' Source.space) :=
    (image_image H f Source.space).symm
  have acrT : ∀ x ∈ Source.space, x ∉ interior Source.space → (H ∘ f) x ∈ frontier R := by
    intro x hx hxn
    exact (rz8 x hx).mpr ⟨subset_closure hx, hxn⟩
  have rz9 : ∀ x ∈ N.space \ interior N.space, g x ∈ (H ∘ f) '' Source.space →
      ∃ C : aes e ((H ∘ f) '' Source.space) (g '' N.space) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2 := by
    intro x hx hxf
    have aLw : x ∈ frontier Ann := by
      rw [← hNs, (N.adC hN).isClosed.frontier_eq]
      exact hx
    rw [himage, hNK.aaN]
    exact acrO x aLw (himage.subset hxf)
  obtain ⟨F, W, hW, hfix, hLW, bDQ, akw, auc, hk, hki, _, f4c,
      ksb, aqt⟩ :=
    acrU Source N L axH hN hLN hNs
      hfH hfHi (hNK.aaN.symm ▸ hg) (hNK.aaN.symm ▸ hgi) hcover he acrT
      (fun x hx => hgp x (hNK.aaN.subset hx)) hc.le (by rw [hNs]; exact hLs)
      (by simpa only [himage] using aeu) ac6 aaD (by
        intro a ha ha2 haP
        simpa only [himage] using j8 a ha ha2 (by
          intro z hz
          exact ⟨hNs.subset (haP hz).1, (haP hz).2⟩))
      rz9 (by
        intro x hx aga hxf
        simpa only [himage, hNK.aaN] using
          acrP x hx (hNs ▸ aga) (himage.subset hxf))
  obtain ⟨p, hpS, x, aLw, hxp⟩ := hpoint
  have ah0 : p ∈ frontier R := hxp ▸ (hgp x (bw5 aLw)).mpr aLw
  have hHpT : H p ∈ g '' K.space := hHT.symm.subset
    (hxp ▸ mem_image_of_mem g (bw5 aLw))
  obtain ⟨y, hyK, rAa⟩ := hHpT
  have auv : g y ∈ frontier R := rAa.symm ▸ bDZ.symm.subset ah0
  have gZg := (hgp y hyK).mp auv
  have hyS : g y ∈ H '' (f '' Source.space) := rAa.symm ▸ mem_image_of_mem H hpS
  obtain ⟨C, hC⟩ := rz9 y (by
    rw [hNs, ← aq5.isClosed.frontier_eq]
    exact gZg) (himage.symm.subset hyS)
  obtain ⟨hkR, hkp, brK, _⟩ := acrW
    hfH.continuousOn hfHR rz8 hconnected C hC F bDQ hW
      (hLW (mem_image_of_mem g (acrN gZg))) hfix
  refine ⟨H, F ∘ (H ∘ f), hk, hki, hkR, hkp, brK, apQ, aNc, hHT, hHR,
    hHZ, ?_, ?_, ?_⟩
  · intro z hz hzf
    have hzN : z ∈ N.space \ interior N.space := by
      rw [hNs, ← aq5.isClosed.frontier_eq]
      exact hz
    rw [← hNK.aaN]
    exact f4c z hzN hzf
  · intro z hz hzf
    simpa only [hNK.aaN] using ksb z (hNs.symm ▸ hz) hzf
  · simpa only [hNs, ← aq5.isClosed.frontier_eq] using aqt
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
open Classical in
theorem gdR.ab13 (P : gdR T) :
    ∃ k : V2 × ℝ → (T.index → ℝ × V3),
      fF k (D ×ˢ I) ∧ InjOn k (D ×ˢ I) ∧
      k '' (D ×ˢ I) =
        ⋃ p : (T.marked 2).vertices, T.ad3 {(p : T.index → ℝ × V3)} ∧
      (∀ z ∈ D, (T.inverse (k (z, 0)) : X) = j z) ∧
      ∀ x ∈ D ×ˢ I, k x ∈ (T.marked 1).space ↔ x.1 ∈ Q := by
  classical
  let E := T.index → ℝ × V3
  obtain ⟨g, hg, hgi, ax9, hgc, hgp⟩ := P.iWT
  obtain ⟨b, hb, hbi, daC, _, acie, f8J⟩ := T.ab10
  have hbm : MapsTo b D (T.marked 2).space := fun z hz =>
    daC.subset ⟨z, hz, rfl⟩
  have hid : fF (id : ℝ → ℝ) I := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
      aa2 (show (-1 : ℝ) < 1 by norm_num)
    exact ⟨K, hK, hKI, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let F : V2 × ℝ → E × ℝ := Prod.map b id
  have hF : MapsTo F (D ×ˢ I) ((T.marked 2).space ×ˢ I) :=
    fun x hx => ⟨hbm hx.1, hx.2⟩
  have bhU : F '' (D ×ˢ I) = (T.marked 2).space ×ˢ I := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hF hx
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      obtain ⟨z, hz, hzx⟩ := daC.symm.subset hx
      refine ⟨(z, t), ⟨hz, ht⟩, ?_⟩
      exact Prod.ext hzx rfl
  refine ⟨g ∘ F, hg.comp (hb.prodMap hid) hF, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have dYl : F x = F y := hgi (hF hx) (hF hy) hxy
    exact Prod.ext (hbi hx.1 hy.1 (congrArg (fun z : E × ℝ => z.1) dYl))
      (congrArg (fun z : E × ℝ => z.2) dYl)
  · rw [Set.image_comp, bhU, ax9]
  · intro z hz
    change (T.inverse (g (b z, 0)) : X) = j z
    rw [hgc (b z) (hbm hz)]
    exact acie z hz
  · intro x hx
    change g (F x) ∈ (T.marked 1).space ↔ x.1 ∈ Q
    rw [hgp (F x) (hF hx)]
    exact f8J x.1 hx.1
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qc X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem fwR (p : (T.marked 2).vertices)
    (ah0 : (p : T.index → ℝ × V3) ∈ (T.marked 1).space)
    (x : T.index → ℝ × V3) :
    x ∈ (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ∩
        ((T.aiQ p).link p).space ↔
      ∃ s : Finset (T.index → ℝ × V3), s ∈ (T.marked 2).faces ∧
        s ∈ (T.marked 1).faces ∧ (p : T.index → ℝ × V3) ∈ s ∧
        s.card = 2 ∧ s.centroid ℝ id = x := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  let N := T.aiQ p
  let M := (T.marked 3).m6 {(p : T.index → ℝ × V3)}
  have hpB : {(p : T.index → ℝ × V3)} ∈ (T.marked 1).faces :=
    (SimplicialComplex.fux (T.arG 1)
      (T.arG 2 p.property)).mp ah0
  have hpQ : {(p : T.index → ℝ × V3)} ∈ (T.marked 3).faces :=
    (T.gX4 p.property).mp hpB
  have hM : T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space = M.space := by
    change (T.ad3 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ∩
      (T.marked 1).space = M.space
    rw [T.eEc, T.kpJ]
  have ab8 : M.jZ p = M := by
    simpa only [Finset.centroid_singleton, id_eq] using
      (T.marked 3).bpt hpQ
  have ace : (M.link p).space = M.space ∩ (N.link p).space :=
    SimplicialComplex.cEv N M
      (T.ambient.bG0
        (T.marked 3) (T.arG 3) {(p : T.index → ℝ × V3)}) p ab8
  rw [hM, ← ace]
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨a, ha, q7, hchain, hfa⟩ :=
      ((T.marked 3).bD8 f).mp hf.1.1
    have z4 (u : Finset (T.index → ℝ × V3)) (hu : u ∈ a) :
        (p : T.index → ℝ × V3) ∈ u ∧ u.card = 2 := by
      have hcu : u.centroid ℝ id ∈ f := by
        rw [hfa]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hpv, hvu⟩ := hf.1.2 _ hcu
      have he : (⟨v, hv⟩ : (T.marked 3).faces) = ⟨u, q7 u hu⟩ :=
        (T.marked 3).aGt hvu
      have bW7 : v = u := congrArg Subtype.val he
      have hpu : (p : T.index → ℝ × V3) ∈ u :=
        bW7 ▸ hpv (Finset.mem_singleton_self _)
      have hne : {(p : T.index → ℝ × V3)} ≠ u := by
        intro hueq
        apply hf.2.1
        simpa only [← hueq, Finset.centroid_singleton, id_eq] using hcu
      have hlt := Finset.card_lt_card
        ((Finset.singleton_subset_iff.mpr hpu).ssubset_of_ne hne)
      have hle := T.i0k (q7 u hu)
      rw [Finset.card_singleton] at hlt
      exact ⟨hpu, by omega⟩
    obtain ⟨s, hs⟩ := ha
    have aap (u : Finset (T.index → ℝ × V3)) (hu : u ∈ a) : u = s := by
      rcases hchain u hu s hs with h | h
      · exact Finset.eq_of_subset_of_card_le h (by rw [(z4 u hu).2, (z4 s hs).2])
      · exact (Finset.eq_of_subset_of_card_le h
          (by rw [(z4 u hu).2, (z4 s hs).2])).symm
    have hsub : (f : Set (T.index → ℝ × V3)) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact congrArg (fun v : Finset (T.index → ℝ × V3) => v.centroid ℝ id) (aap u hu)
    have hxs : x = s.centroid ℝ id := by
      simpa only [convexHull_singleton, mem_singleton_iff] using convexHull_mono hsub hxf
    exact ⟨s, T.ab1x (q7 s hs), T.eD2 (q7 s hs),
      (z4 s hs).1, (z4 s hs).2, hxs.symm⟩
  · rintro ⟨s, hsD, hsB, hps, hcard, rfl⟩
    have hsQ := (T.gX4 hsD).mp hsB
    have hstrict : {(p : T.index → ℝ × V3)} ≠ s := by
      intro heq
      have hc := congrArg Finset.card heq
      simp only [Finset.card_singleton, hcard] at hc
      omega
    simpa only [Finset.centroid_singleton, id_eq] using
      (T.marked 3).gWx hpQ hsQ
        (Finset.singleton_subset_iff.mpr hps) hstrict
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qc X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem iWC (p : (T.marked 2).vertices)
    (ah0 : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) :
    ∃ a : Bool → (T.index → ℝ × V3), a false ≠ a true ∧
      c8 ℝ
        (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space)
        {a false, a true} ∧
      Qj (T.height p) ((T.aiQ p).space ∩ (T.marked 1).space) ∧
      ((T.aiQ p).space ∩ (T.marked 1).space) ∩ {x | T.height p x = 0} =
        T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space ∧
      (((T.aiQ p).space ∩ (T.marked 1).space) ∩
        ((T.aiQ p).link p).space) ∩ {x | T.height p x = 0} =
          {a false, a true} := by
  classical
  obtain ⟨u, v, huv, hA, _, hinter⟩ := T.iWD p ah0
  let a : Bool → (T.index → ℝ × V3) := fun k => if k then v else u
  let F := (T.aiQ p).space ∩ (T.marked 1).space
  let Q := F ∩ ((T.aiQ p).link p).space
  let A := T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space
  have hFU : F ⊆ T.ad3 {(p : T.index → ℝ × V3)} :=
    fun _ hx => ⟨hx.1, T.m9h hx.2⟩
  have hzero (x : T.index → ℝ × V3) (hx : x ∈ F) :
      T.height p x = 0 ↔ x ∈ (T.marked 2).space :=
    T.cpQ p (Finset.mem_singleton_self _) (hFU hx)
  have a5e : F ∩ {x | T.height p x = 0} = A := by
    ext x
    constructor
    · intro hx
      exact ⟨(T.cpR p).symm.subset
        ⟨hx.1.1, (hzero x hx.1).mp hx.2⟩, hx.1.2⟩
    · intro hx
      have hxB := (T.cpR p).subset hx.1
      exact ⟨⟨hxB.1, hx.2⟩, (hzero x ⟨hxB.1, hx.2⟩).mpr hxB.2⟩
  have hAF : A ⊆ F :=
    fun _ hx => ⟨((T.cpR p).subset hx.1).1, hx.2⟩
  have hAQ : A ∩ Q = {u, v} := by
    rw [← hinter]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.1.1, hx.2.2⟩,
      fun hx => ⟨hx.1, hAF hx.1, hx.2.2⟩⟩
  have hQzero : Q ∩ {x | T.height p x = 0} = {u, v} := by
    rw [← hAQ]
    ext x
    exact ⟨fun hx => ⟨a5e.subset ⟨hx.1.1, hx.2⟩, hx.1⟩,
      fun hx => ⟨hx.2, (a5e.symm.subset hx.1).2⟩⟩
  exact ⟨a, huv, hA,
    (T.dZP p (Finset.mem_singleton_self _)).mono hFU,
    a5e, hQzero⟩
end PoincareMT.aY.aoJ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Classical AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem acFG
    (K : SimplicialComplex ℝ E) (number : E → ℕ) (a1a : Finset E → ZMod 2)
    (charts : Finset E → E →ᴬ[ℝ] (ℝ × ℝ))
    (abp : ∀ T ∈ K.faces, T.card = 3 →
      InjOn (charts T) (convexHull ℝ (T : Set E)) ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
        aS3 (SignType.sign
          (axS (charts T b - charts T a) (charts T c - charts T a))) =
          dO.aSr number T a b)
    (hcancel : ∀ T ∈ K.faces, ∀ U ∈ K.faces, T.card = 3 → U.card = 3 → T ≠ U →
      ∀ a b : E, a ≠ b → {a, b} ⊆ T → {a, b} ⊆ U →
      (a1a T + aqM number T {a, b}) +
        (a1a U + aqM number U {a, b}) = 1)
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (F : (ℝ × ℝ) → E)
    (hF : L.n9 F) (bgw : (ℝ × ℝ) → ℕ)
    {t u s : Finset (ℝ × ℝ)} (ht : t ∈ L.faces) (hu : u ∈ L.faces)
    (htc : t.card = 3) (huc : u.card = 3) (htu : t ≠ u)
    (hsc : s.card = 2) (hst : s ⊆ t) (hsu : s ⊆ u)
    (hi : InjOn F (convexHull ℝ (t : Set (ℝ × ℝ)) ∪
      convexHull ℝ (u : Set (ℝ × ℝ))))
    (T U : Finset E) (hTf : T ∈ K.faces) (hUf : U ∈ K.faces)
    (hTc : T.card = 3) (hUc : U.card = 3)
    (hT : MapsTo F (convexHull ℝ (t : Set (ℝ × ℝ)))
      (convexHull ℝ (T : Set E)))
    (hU : MapsTo F (convexHull ℝ (u : Set (ℝ × ℝ)))
      (convexHull ℝ (U : Set E)))
    (p q : Fin 3 → ℝ × ℝ) (hpi : Function.Injective p) (hqi : Function.Injective q)
    (hpt : Finset.univ.image p = t) (hqu : Finset.univ.image q = u)
    (hpn : StrictMono (bgw ∘ p)) (hqn : StrictMono (bgw ∘ q)) :
    ((a1a T + aS3 (SignType.sign
        (axS (charts T (F (p 1)) - charts T (F (p 0)))
          (charts T (F (p 2)) - charts T (F (p 0)))))) +
      aqM bgw t s) +
    ((a1a U + aS3 (SignType.sign
        (axS (charts U (F (q 1)) - charts U (F (q 0)))
          (charts U (F (q 2)) - charts U (F (q 0)))))) +
      aqM bgw u s) = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsc
  obtain ⟨x, hx, hxt⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hst, by simp [hab, htc]⟩
  obtain ⟨y, hy, hyu⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hsu, by simp [hab, huc]⟩
  have aF3 : x ≠ a ∧ x ≠ b := by simpa using hx
  have hyne : y ≠ a ∧ y ≠ b := by simpa using hy
  have hxy : x ≠ y := by intro h; exact htu (hxt.symm.trans (h ▸ hyu))
  have htx : ({a, x, b} : Finset (ℝ × ℝ)) = t := by
    rw [← hxt]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have huy : ({a, b, y} : Finset (ℝ × ℝ)) = u := by
    rw [← hyu]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have rEG : ({a, x, b} : Set (ℝ × ℝ)) = (t : Set (ℝ × ℝ)) := by
    rw [← htx]
    simp
  have rEH : ({a, b, y} : Set (ℝ × ℝ)) = (u : Set (ℝ × ℝ)) := by
    rw [← huy]
    simp
  have geN := ktQ L F hF ht
    (hi.mono subset_union_left) (charts T) (abp T hTf hTc).1 hT p hpi hpt
  have fKY := ktQ L F hF hu
    (hi.mono subset_union_right) (charts U) (abp U hUf hUc).1 hU q hqi hqu
  have hpa := ktd bgw p hpi hpn (charts T ∘ F)
    (fyX _ geN) a b x
    (hpt.symm ▸ hst (by simp)) (hpt.symm ▸ hst (by simp))
    (hpt.symm ▸ hxt ▸ Finset.mem_insert_self _ _) hab aF3.1.symm aF3.2.symm
  have hqa := ktd bgw q hqi hqn (charts U ∘ F)
    (fyX _ fKY) a b y
    (hqu.symm ▸ hsu (by simp)) (hqu.symm ▸ hsu (by simp))
    (hqu.symm ▸ hyu ▸ Finset.mem_insert_self _ _) hab hyne.1.symm hyne.2.symm
  have hsign := acFf K number a1a charts abp hcancel
    L F hF a b x y hab aF3.1.symm hyne.1.symm aF3.2.symm hyne.2.symm hxy
    (htx.symm ▸ ht) (huy.symm ▸ hu) (by rwa [rEG, rEH])
    T U hTf hUf hTc hUc (by rwa [rEG]) (by rwa [rEH])
  dsimp only [Function.comp_apply] at hpa hqa
  rw [hpa, hqa, hpt, hqu] at hsign
  unfold dO.aSr at hsign
  linear_combination (norm := ring_nf) hsign
  simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, neg_zero]
structure d0M
    (K : SimplicialComplex ℝ E) (number : E → ℕ) (a1a : Finset E → ZMod 2)
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (bgw : (ℝ × ℝ) → ℕ)
    (F : (ℝ × ℝ) → E) where
  charts : Finset E → E →ᴬ[ℝ] (ℝ × ℝ)
  acFH : ∀ T ∈ K.faces, T.card = 3 →
    InjOn (charts T) (convexHull ℝ (T : Set E)) ∧
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      aS3 (SignType.sign
        (axS (charts T b - charts T a) (charts T c - charts T a))) =
        dO.aSr number T a b
  owner : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3} →
    {T : Finset E // T ∈ K.faces ∧ T.card = 3}
  ngO : ∀ t, MapsTo F (convexHull ℝ (t.val : Set (ℝ × ℝ)))
    (convexHull ℝ ((owner t).val : Set E))
  enumeration : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3} → Fin 3 → ℝ × ℝ
  e5F : ∀ t, Function.Injective (enumeration t) ∧
    Finset.univ.image (enumeration t) = t.val ∧ StrictMono (bgw ∘ enumeration t)
  rEI : ∀ t,
    AffineIndependent ℝ ((charts (owner t).val ∘ F) ∘ enumeration t)
  sign : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3} → ZMod 2
  sign_eq : ∀ t, sign t = a1a (owner t).val + aS3 (SignType.sign
    (axS
      (charts (owner t).val (F (enumeration t 1)) - charts (owner t).val (F (enumeration t 0)))
      (charts (owner t).val (F (enumeration t 2)) - charts (owner t).val (F (enumeration t 0)))))
  coherent : ∀ t u, t ≠ u → ∀ s : Finset (ℝ × ℝ),
    s.card = 2 → s ⊆ t.val → s ⊆ u.val →
    (sign t + aqM bgw t.val s) +
      (sign u + aqM bgw u.val s) = 1
theorem acFI
    (K : SimplicialComplex ℝ E) (number : E → ℕ) (aBt : InjOn number K.vertices)
    (a1a : Finset E → ZMod 2)
    (hcancel : ∀ T ∈ K.faces, ∀ U ∈ K.faces, T.card = 3 → U.card = 3 → T ≠ U →
      ∀ a b : E, a ≠ b → {a, b} ⊆ T → {a, b} ⊆ U →
      (a1a T + aqM number T {a, b}) +
        (a1a U + aqM number U {a, b}) = 1)
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (bgw : (ℝ × ℝ) → ℕ)
    (nif : InjOn bgw L.vertices)
    (F : (ℝ × ℝ) → E) (hF : L.n9 F)
    (cwI : ∀ t ∈ L.faces, ∃ T ∈ K.faces, T.card = 3 ∧
      MapsTo F (convexHull ℝ (t : Set (ℝ × ℝ))) (convexHull ℝ (T : Set E)))
    (q7 : ∀ t ∈ L.faces, InjOn F (convexHull ℝ (t : Set (ℝ × ℝ))))
    (aqI : ∀ (s t u : Finset (ℝ × ℝ)), s.card = 2 → t ∈ L.faces → u ∈ L.faces →
      t.card = 3 → u.card = 3 → s ⊆ t → s ⊆ u → t ≠ u →
      InjOn F (convexHull ℝ (t : Set (ℝ × ℝ)) ∪
        convexHull ℝ (u : Set (ℝ × ℝ)))) :
    Nonempty (d0M K number a1a L bgw F) := by
  have lC (T : Finset E) : ∃ R : E →ᴬ[ℝ] (ℝ × ℝ),
      T ∈ K.faces → T.card = 3 → InjOn R (convexHull ℝ (T : Set E)) ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
        aS3 (SignType.sign
          (axS (R b - R a) (R c - R a))) =
          dO.aSr number T a b := by
    by_cases hT : T ∈ K.faces ∧ T.card = 3
    · obtain ⟨R, hR⟩ := acCz K number aBt hT.1 hT.2
      exact ⟨R, fun _ _ ↦ hR⟩
    · exact ⟨0, fun hTf hTc ↦ (hT ⟨hTf, hTc⟩).elim⟩
  choose charts abp using lC
  let Tri := {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3}
  have ayR (t : Tri) : ∃ T : {T : Finset E // T ∈ K.faces ∧ T.card = 3},
      MapsTo F (convexHull ℝ (t.val : Set (ℝ × ℝ))) (convexHull ℝ (T.val : Set E)) := by
    obtain ⟨T, hTf, hTc, hm⟩ := cwI t.val t.property.1
    exact ⟨⟨T, hTf, hTc⟩, hm⟩
  choose owner ayR using ayR
  obtain ⟨p, _, hp, _, _⟩ := rDs L bgw nif
  let sign : Tri → ZMod 2 := fun t ↦ a1a (owner t).val +
    aS3 (SignType.sign
      (axS (charts (owner t).val (F (p t 1)) - charts (owner t).val (F (p t 0)))
        (charts (owner t).val (F (p t 2)) - charts (owner t).val (F (p t 0)))))
  have acFJ (t : Tri) : AffineIndependent ℝ ((charts (owner t).val ∘ F) ∘ p t) :=
    ktQ L F hF t.property.1 (q7 _ t.property.1)
      (charts (owner t).val) (abp _ (owner t).property.1 (owner t).property.2).1
      (ayR t) (p t) (hp t).1 (hp t).2.1
  refine ⟨⟨charts, abp, owner, ayR, p,
    fun t ↦ ⟨(hp t).1, (hp t).2.1, (hp t).2.2.1⟩,
    acFJ, sign, fun _ ↦ rfl, ?_⟩⟩
  intro t u htu s hsc hst hsu
  have cL4 : t.val ≠ u.val := fun h ↦ htu (Subtype.ext h)
  exact acFG K number a1a charts abp hcancel
    L F hF bgw t.property.1 u.property.1 t.property.2 u.property.2 cL4
    hsc hst hsu
    (aqI s t.val u.val hsc t.property.1 u.property.1 t.property.2 u.property.2 hst hsu cL4)
    (owner t).val (owner u).val (owner t).property.1 (owner u).property.1
    (owner t).property.2 (owner u).property.2 (ayR t) (ayR u)
    (p t) (p u) (hp t).1 (hp u).1 (hp t).2.1 (hp u).2.1 (hp t).2.2.1 (hp u).2.2.1
omit [FiniteDimensional ℝ E] in
theorem d0M.acFK
    {K : SimplicialComplex ℝ E} {number : E → ℕ} {a1a : Finset E → ZMod 2}
    {L : SimplicialComplex ℝ (ℝ × ℝ)} {bgw : (ℝ × ℝ) → ℕ}
    {F : (ℝ × ℝ) → E}
    (O : d0M K number a1a L bgw F)
    (t : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3})
    (a b x : ℝ × ℝ) (ha : a ∈ t.val) (hb : b ∈ t.val) (hx : x ∈ t.val)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    O.sign t + dO.aSr bgw t.val a b =
      a1a (O.owner t).val + aS3 (SignType.sign
        (axS (O.charts (O.owner t).val (F b) - O.charts (O.owner t).val (F a))
          (O.charts (O.owner t).val (F x) - O.charts (O.owner t).val (F a)))) := by
  have h := ktd bgw (O.enumeration t)
    (O.e5F t).1 (O.e5F t).2.2
    (O.charts (O.owner t).val ∘ F)
    (fyX _ (O.rEI t)) a b x
    ((O.e5F t).2.1.symm ▸ ha) ((O.e5F t).2.1.symm ▸ hb)
    ((O.e5F t).2.1.symm ▸ hx) hab hax hbx
  rw [(O.e5F t).2.1] at h
  dsimp only [Function.comp_apply] at h
  rw [O.sign_eq, h]
  exact add_assoc _ _ _
omit [FiniteDimensional ℝ E] in
theorem d0M.acFL
    {K : SimplicialComplex ℝ E} {number : E → ℕ} {a1a : Finset E → ZMod 2}
    {L : SimplicialComplex ℝ (ℝ × ℝ)} {bgw : (ℝ × ℝ) → ℕ}
    {F : (ℝ × ℝ) → E}
    (O : d0M K number a1a L bgw F)
    (t : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3})
    (a b x : ℝ × ℝ) (ha : a ∈ t.val) (hb : b ∈ t.val) (hx : x ∈ t.val)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    axS (O.charts (O.owner t).val (F b) - O.charts (O.owner t).val (F a))
      (O.charts (O.owner t).val (F x) - O.charts (O.owner t).val (F a)) ≠ 0 := by
  obtain ⟨ia, _, hia⟩ := Finset.mem_image.mp ((O.e5F t).2.1.symm ▸ ha)
  obtain ⟨ib, _, hib⟩ := Finset.mem_image.mp ((O.e5F t).2.1.symm ▸ hb)
  obtain ⟨ix, _, hix⟩ := Finset.mem_image.mp ((O.e5F t).2.1.symm ▸ hx)
  have dsC : ia ≠ ib := fun h ↦ hab (hia.symm.trans ((congrArg (O.enumeration t) h).trans hib))
  have kte : ia ≠ ix := fun h ↦ hax (hia.symm.trans ((congrArg (O.enumeration t) h).trans hix))
  have ktf : ib ≠ ix := fun h ↦ hbx (hib.symm.trans ((congrArg (O.enumeration t) h).trans hix))
  let p : Fin 3 → Fin 3 := ![ia, ib, ix]
  have hpi : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hind := (O.rEI t).comp_embedding ⟨p, hpi⟩
  simpa [Function.comp_def, p, hia, hib, hix] using fyX _ hind
omit [FiniteDimensional ℝ E] in
theorem d0M.acBV
    {K : SimplicialComplex ℝ E} {number : E → ℕ} {a1a : Finset E → ZMod 2}
    {L : SimplicialComplex ℝ (ℝ × ℝ)} {bgw : (ℝ × ℝ) → ℕ}
    {F : (ℝ × ℝ) → E}
    (O : d0M K number a1a L bgw F)
    (t : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3})
    (a b x : ℝ × ℝ) (ha : a ∈ t.val) (hb : b ∈ t.val) (hx : x ∈ t.val)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (v w c : E) (ayR : (O.owner t).val = {v, w, c})
    (hvw : v ≠ w) (hvc : v ≠ c) (hwc : w ≠ c)
    (r s : ℝ) (har : F a - v = r • (w - v)) (hbs : F b - v = s • (w - v)) :
    s - r ≠ 0 ∧
      O.sign t + dO.aSr bgw t.val a b =
        a1a (O.owner t).val + dO.aSr number (O.owner t).val v w +
          aS3 (SignType.sign (s - r)) := by
  have mD := O.acFL t a b x ha hb hx hab hax hbx
  have acFM : F x ∈ convexHull ℝ ({v, w, c} : Set E) := by
    simpa only [ayR, Finset.coe_insert, Finset.coe_singleton] using
      O.ngO t (subset_convexHull ℝ _ hx)
  have hsign := ng6 (O.charts (O.owner t).val)
    v w c (F a) (F b) (F x) r s har hbs acFM mD
  have hn : SignType.sign (s - r) * SignType.sign
      (axS (O.charts (O.owner t).val w - O.charts (O.owner t).val v)
        (O.charts (O.owner t).val c - O.charts (O.owner t).val v)) ≠ 0 := by
    rw [← hsign]
    exact sign_ne_zero.mpr mD
  have hpar := (O.acFH _ (O.owner t).property.1 (O.owner t).property.2).2
    v (by simp [ayR]) w (by simp [ayR]) c (by simp [ayR]) hvw hvc hwc
  refine ⟨sign_ne_zero.mp (mul_ne_zero_iff.mp hn).1, ?_⟩
  rw [O.acFK t a b x ha hb hx hab hax hbx, hsign,
    ng7 _ _ (mul_ne_zero_iff.mp hn).1
      (mul_ne_zero_iff.mp hn).2, hpar]
  ac_rfl
end PoincareMT.aY.ash
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : SimpleGraph K.vertices}
  {D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
  (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
include hbound
theorem acFD
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 3)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (a1a : Finset E → ZMod 2)
    (hcancel : ∀ T ∈ K.faces, ∀ U ∈ K.faces, T.card = 3 → U.card = 3 → T ≠ U →
      ∀ a b : E, a ≠ b → {a, b} ⊆ T → {a, b} ⊆ U →
      (a1a T + aqM number T {a, b}) +
        (a1a U + aqM number U {a, b}) = 1) :
    ∃ C : (aqa.aMN 1) ≃ₜ A.carrier, C.f8 ∧
      (∀ x, (C x).val ∈ A.aIx 0 ↔ x.val.2 = 0) ∧
      (∀ x, (C x).val ∈ A.aIx 2 ↔ x.val.2 = 1) ∧
      (∀ x, (C x).val ∈ A.aIx 3 ↔ x.val.1 = 0) ∧
      (∀ x, (C x).val ∈ A.aIx 1 ↔ x.val.1 = 1) ∧
      ∃ (f : (ℝ × ℝ) →
          ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)))
        (L : SimplicialComplex ℝ (ℝ × ℝ)),
        (∀ x, f x.val = (C x).val) ∧ L.faces.Finite ∧
        L.space = aqa.aMN 1 ∧ L.n9 f ∧
        L.n9 (A.af8 ∘ f) ∧
        (∀ t ∈ L.faces, InjOn (A.af8 ∘ f)
          (convexHull ℝ (t : Set (ℝ × ℝ)))) ∧
        (A.af8 ∘ f) '' L.space = K.space ∧
        ∀ bgw : (ℝ × ℝ) → ℕ, InjOn bgw L.vertices →
          Nonempty (d0M K number a1a L bgw
            (A.af8 ∘ f)) := by
  obtain ⟨C, hC, acR, htop, hleft, hright, f, F, L, hval, hF,
    hf, _, hfinite, oD, hFL, himage, q7, _, cwI⟩ :=
    A.acEq hbound hpure
  subst F
  refine ⟨C, hC, acR, htop, hleft, hright, f, L,
    hval, hfinite, oD, hf, hFL, q7, himage, ?_⟩
  intro bgw nif
  apply acFI K number aBt a1a hcancel
    L bgw nif (A.af8 ∘ f) hFL cwI q7
  intro s t u hs ht hu htc huc hst hsu htu
  exact A.acCU hbound C acR htop hleft hright L oD
    f (fun x ↦ (hval x).symm) hf s t u hs ht hu htc huc hst hsu htu
end PoincareMT.aY.ash.aLA
end
section
open Set Metric
open scoped ContDiff Topology
namespace PoincareMT.M74
noncomputable def gPs (f : ℝ → ℝ) (R : ℝ)
    (hm : StrictMonoOn f (Ioo 0 R)) (himage : f '' Ioo 0 R = Ioi 0) :
    Qa ℝ ℝ := by
  let F : Ioo (0 : ℝ) R → Ioi (0 : ℝ) := fun x =>
    ⟨f x.1, himage ▸ mem_image_of_mem f x.2⟩
  have hFm : StrictMono F := fun x y hxy => hm x.2 y.2 hxy
  have hFs : Function.Surjective F := by
    intro y
    obtain ⟨x, hx, hxy⟩ : y.1 ∈ f '' Ioo 0 R := by rw [himage]; exact y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e := hFm.orderIsoOfSurjective F hFs
  have hb : BijOn f (Ioo 0 R) (Ioi 0) :=
    ⟨fun x hx => himage ▸ mem_image_of_mem _ hx, hm.injOn, by
      intro y hy
      rw [← himage] at hy
      exact hy⟩
  let p := hb.toPartialEquiv f (Ioo 0 R) (Ioi 0)
  have hc : Qj f (Ioo 0 R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.continuous
  have ho : IsOpenMap ((Ioo (0 : ℝ) R).domRestrict f) :=
    isOpen_Ioi.isOpenMap_subtype_val.comp e.toHomeomorph.isOpenMap
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict p hc ho isOpen_Ioo
@[simp] theorem afws (f : ℝ → ℝ) (R : ℝ)
    (hm : StrictMonoOn f (Ioo 0 R)) (himage : f '' Ioo 0 R = Ioi 0) :
    (gPs f R hm himage).source = Ioo 0 R := rfl
@[simp] theorem afwt (f : ℝ → ℝ) (R : ℝ)
    (hm : StrictMonoOn f (Ioo 0 R)) (himage : f '' Ioo 0 R = Ioi 0) :
    (gPs f R hm himage).target = Ioi 0 := rfl
@[simp] theorem afwu (f : ℝ → ℝ) (R : ℝ)
    (hm : StrictMonoOn f (Ioo 0 R)) (himage : f '' Ioo 0 R = Ioi 0) (x : ℝ) :
    gPs f R hm himage x = f x := rfl
theorem z49 (f : ℝ → ℝ) (R : ℝ)
    (hm : StrictMonoOn f (Ioo 0 R)) (himage : f '' Ioo 0 R = Ioi 0)
    (hf : Qg ℝ ∞ f (Ioo 0 R))
    (hfd : ∀ x ∈ Ioo 0 R, deriv f x ≠ 0) :
    Qg ℝ ∞ (gPs f R hm himage).symm (Ioi 0) := by
  let e := gPs f R hm himage
  intro y hy
  have hyt : y ∈ e.target := hy
  have hx : e.symm y ∈ Ioo (0 : ℝ) R := e.map_target hyt
  have hfx : ContDiffAt ℝ ∞ f (e.symm y) := hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  exact (e.contDiffAt_symm_deriv (hfd _ hx) hyt
    (hfx.differentiableAt (by simp)).hasDerivAt hfx).contDiffWithinAt
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.a66
open M74 M25.abJ
variable {A B C : l5.{u}} (S : a66 A B C)
  (EA : Diffeomorph (𝓡 3) (𝓡 3)
    (⟨S.aP1.closedBallᶜ, S.aP1.efy.isOpen_compl⟩ :
      TopologicalSpace.Opens A.carrier) cZ ∞)
  (bL6 : ℝ) (agt : 0 < bL6) (c9v : bL6 < 1)
  (hEA : ∀ (q : aZ) (s : ℝ) (hs : s ∈ Ioo 0 bL6),
    EA ⟨S.aP1.map ((1 + s) • q.val), S.aP1.dWX q
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩ = (1 / s) • q.val)
  (EB : Diffeomorph (𝓡 3) (𝓡 3)
    (⟨S.aYi.closedBallᶜ, S.aYi.efy.isOpen_compl⟩ :
      TopologicalSpace.Opens B.carrier) cZ ∞)
  (bPd : ℝ) (am1 : 0 < bPd) (j9P : bPd < 1)
  (hEB : ∀ (q : aZ) (s : ℝ) (hs : s ∈ Ioo 0 bPd),
    EB ⟨S.aYi.map ((1 + s) • q.val), S.aYi.dWX q
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩ = (1 / s) • q.val)
noncomputable def z6o (q0 : aZ)
    (D : cgm S.bMX.symm) : efA C := by
  let w := min bL6 (min bPd (1 / 2 : ℝ))
  have hwA : w ≤ bL6 := min_le_left _ _
  have hwB : w ≤ bPd := (min_le_right _ _).trans (min_le_left _ _)
  have hw2 : w ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hw1 : w ≤ 1 := hw2.trans (by norm_num)
  have ar3 : 0 < w := lt_min agt (lt_min am1 (by norm_num))
  let R := eZu D q0 (a := 1) (b := 2) (by norm_num) (by norm_num)
  let EB' := EB.trans R
  let a0 := S.bet.f4H
    S.aP1.efy.isOpen_compl EA S.bC6
  let a1 := S.bbe.f4H
    S.aYi.efy.isOpen_compl EB' S.bAM
  refine {
    first := a0
    second := a1
    j9Q := rfl
    j9R := rfl
    disjoint := S.b2H
    bWC := S.bet.myL _ EA
    caB := S.bbe.myL _ EB'
    j9G := S.bet.myM _ EA
    j9I := S.bbe.myM _ EB'
    width := w
    anr := ar3
    b9 := S.frW w hw1
    eZv := rfl
    j9H := S.z6p w hw1
    j9F := S.z6q w hw1
    j9S := ?_
    j9T := ?_
    eAW := ?_
    efB := ?_
    b2I := S.myq
    cover := S.cover }
  · intro q s hs
    exact S.j9n q ⟨by linarith [hs.1], hs.2⟩
  · intro q s hs
    exact S.j9o q ⟨hs.1, by linarith [hs.2]⟩
  · intro q s hs
    have kL : s ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hs.1], hs.2⟩
    have cQ : -s ∈ Ioo 0 bL6 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    let a : (⟨S.aP1.closedBallᶜ, S.aP1.efy.isOpen_compl⟩ :
        TopologicalSpace.Opens A.carrier) :=
      ⟨S.aP1.map ((1 + (-s)) • q.val), S.aP1.dWX q
        ⟨by linarith [cQ.1], by linarith [cQ.2]⟩⟩
    change a0 (S.collar (q, s)) = (-1 / s) • q.val
    rw [S.cKM q s kL]
    change S.bet.f4H _ EA S.bC6
      (S.bet.map a.val) = (-1 / s) • q.val
    rw [S.bet.qDC _ EA S.bC6 a]
    have h := hEA q (-s) cQ
    change EA a = (1 / (-s)) • q.val at h
    rw [h]
    congr 1
    simp [div_eq_mul_inv]
  · intro q s hs
    have kL : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have cQ : s ∈ Ioo 0 bPd := ⟨hs.1, by linarith [hs.2]⟩
    have bOQ : (2 : ℝ) ≤ 1 / s := by
      apply (le_div_iff₀ hs.1).mpr
      linarith [hs.2]
    let a : (⟨S.aYi.closedBallᶜ, S.aYi.efy.isOpen_compl⟩ :
        TopologicalSpace.Opens B.carrier) :=
      ⟨S.aYi.map ((1 + s) • (S.bMX q).val),
        S.aYi.dWX (S.bMX q)
          ⟨by linarith [cQ.1], by linarith [cQ.2]⟩⟩
    change a1 (S.collar (q, s)) = (1 / s) • q.val
    rw [S.deS q s kL]
    change S.bbe.f4H _ EB' S.bAM
      (S.bbe.map a.val) = (1 / s) • q.val
    rw [S.bbe.qDC _ EB' S.bAM a]
    change eZu D q0 (a := 1) (b := 2) (by norm_num) (by norm_num)
      (EB a) = (1 / s) • q.val
    have h := hEB (S.bMX q) s cQ
    change EB a = (1 / s) • (S.bMX q).val at h
    rw [h, qDJ D q0 (S.bMX q)
      (a := 1) (b := 2) (by norm_num) (by norm_num) bOQ,
      S.bMX.symm_apply_apply]
include S EA bL6 agt c9v hEA EB bPd am1 j9P hEB in
theorem z6r (hD : cgn) :
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) C.carrier aBi ∞) := by
  obtain ⟨D⟩ := hD S.bMX.symm
  let q0 : aZ := Classical.choice
    (NormedSpace.sphere_nonempty (E := cZ).mpr zero_le_one).coe_sort
  let v : aBi := Classical.choice
    (NormedSpace.sphere_nonempty (E := Qb ℝ (Fin 4)).mpr zero_le_one).coe_sort
  exact ⟨(S.z6o EA bL6 agt c9v hEA EB bPd am1 j9P hEB
    q0 D).z5t q0 v⟩
end PoincareMT.a66
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
open M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Diffeomorph (𝓡 3) (𝓡 3) A.carrier aBi ∞)
private theorem z5R {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsConnected {x : cZ | r < ‖x‖ ∧ ‖x‖ < R} := by
  have himage : (fun p : e8 => p.2 • p.1.1) '' (univ ×ˢ Ioo r R) =
      {x : cZ | r < ‖x‖ ∧ ‖x‖ < R} := by
    ext x
    constructor
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have hn : ‖t • q.1‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans hr ht.1),
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
      simpa only [mem_ofPred_eq, hn, mem_Ioo] using ht
    · intro hx
      have hn : 0 < ‖x‖ := lt_trans hr hx.1
      let q : aZ := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ (ne_of_gt hn)]⟩
      refine ⟨(q, ‖x‖), ⟨mem_univ _, hx⟩, ?_⟩
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hn), one_smul]
  rw [← himage]
  have hc := (eah.myp r R hrR).isPathConnected
  exact hc.isConnected.image _ (continuous_snd.smul
    (continuous_subtype_val.comp continuous_fst)).continuousOn
theorem z5S
    (D : aY1 (B.bpm d) (1 / 4)) :
    D.chart '' sphere (0 : cZ) (D.radial (1 / 2)) =
      B.brE d '' (univ ×ˢ {0}) := by
  have hr : 0 < D.radial (1 / 2) := D.bqT _ (by norm_num)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    let q : aZ := ⟨(D.radial (1 / 2))⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), mem_sphere_zero_iff_norm.mp hx,
        inv_mul_cancel₀ (ne_of_gt hr)]⟩
    refine ⟨(D.amf.symm q, 0), ⟨mem_univ _, mem_singleton 0⟩, ?_⟩
    rw [← B.qDN d D, D.amf.apply_symm_apply]
    change D.chart (D.radial (1 / 2) • ((D.radial (1 / 2))⁻¹ • x)) = D.chart x
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]
  · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    subst s
    refine ⟨D.radial (1 / 2) • (D.amf q).1, ?_,
      B.qDN d D q⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp (D.amf q).2, mul_one]
private theorem z5T (c : cZ → cZ)
    {r R : ℝ} (hrR : r < R) (hinj : InjOn c (ball 0 R))
    (himage : c '' ball 0 R = univ) :
    c '' ball 0 r ∪ c '' {x | r < ‖x‖ ∧ ‖x‖ < R} = (c '' sphere 0 r)ᶜ := by
  ext y
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) ⟨z, hz, hzx⟩
    · have hzR : z ∈ ball (0 : cZ) R := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]
        exact hrR
      have bcz := hinj hzR (ball_subset_ball hrR.le hx) hzx
      subst z
      exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hz).ge) (mem_ball_zero_iff.mp hx)
    · have hzR : z ∈ ball (0 : cZ) R := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]
        exact hrR
      have bcz := hinj hzR (mem_ball_zero_iff.mpr hx.2) hzx
      subst z
      exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hz).le) hx.1
  · intro hy
    obtain ⟨x, hx, rfl⟩ : y ∈ c '' ball 0 R := by rw [himage]; trivial
    have hne : ‖x‖ ≠ r := by
      intro h
      exact hy (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h))
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (mem_image_of_mem _ (mem_ball_zero_iff.mpr h))
    · exact Or.inr (mem_image_of_mem _ ⟨h, mem_ball_zero_iff.mp hx⟩)
theorem qDm
    (D : aY1 (B.bpm d) (1 / 4)) :
    D.chart '' ball (0 : cZ) (D.radial (1 / 2)) =
      B.aDb d '' B.closedBallᶜ := by
  let r := D.radial (1 / 2)
  have hr : 0 < r := D.bqT _ (by norm_num)
  have hrR : r < D.radius := D.cIm _ (by norm_num)
  let W := D.chart '' ball (0 : cZ) r
  let Z := D.chart '' {x : cZ | r < ‖x‖ ∧ ‖x‖ < D.radius}
  let U := B.aDb d '' ((B.map '' ball (0 : cZ) 1) \ {B.map 0})
  let V := B.aDb d '' B.closedBallᶜ
  let S := B.brE d '' (univ ×ˢ {0})
  have hcover : W ∪ Z = Sᶜ := by
    rw [show S = D.chart '' sphere (0 : cZ) r from
      (B.z5S d D).symm]
    exact z5T D.chart hrR D.jCj
      (B.myy d D)
  have frT : U ∪ V = Sᶜ := B.z5j d
  have hU : IsOpen U := B.qDs d (by norm_num)
  have hV : IsOpen V := B.z5U d
  have hUV : Disjoint U V := B.z5i d
  have z5V : Bornology.IsBounded W :=
    ((isCompact_closedBall (0 : cZ) r).image_of_continuousOn
      (D.a4n.continuousOn.mono (closedBall_subset_ball hrR))).isBounded.subset
        (image_mono ball_subset_closedBall)
  have iKg : IsConnected W :=
    (show IsConnected (ball (0 : cZ) r) from
      ⟨nonempty_ball.mpr hr, (convex_ball (0 : cZ) r).isPreconnected⟩).image _
        (D.a4n.continuousOn.mono (ball_subset_ball hrR.le))
  have gJP : IsConnected Z :=
    (z5R hr hrR).image _
      (D.a4n.continuousOn.mono (fun _ hx => mem_ball_zero_iff.mpr hx.2))
  have z5W : ¬Bornology.IsBounded U :=
    B.qDM d (by norm_num) (by norm_num)
  obtain ⟨u, huU, huW⟩ : ∃ u, u ∈ U ∧ u ∉ W := by
    by_contra h
    apply z5W
    apply z5V.subset
    intro x hx
    by_contra hxW
    exact h ⟨x, hx, hxW⟩
  have huZ : u ∈ Z := by
    have hu : u ∈ W ∪ Z := by rw [hcover, ← frT]; exact Or.inl huU
    exact hu.resolve_left huW
  have hZU : Z ⊆ U := gJP.isPreconnected.subset_left_of_subset_union hU hV hUV
    (fun x hx => by rw [frT, ← hcover]; exact Or.inr hx) ⟨u, huZ, huU⟩
  have hVW : V ⊆ W := by
    intro x hx
    have z5X : x ∈ W ∪ Z := by rw [hcover, ← frT]; exact Or.inr hx
    rcases z5X with hxW | hxZ
    · exact hxW
    · exact False.elim (Set.disjoint_left.mp hUV (hZU hxZ) hx)
  obtain ⟨v, hv⟩ := B.z5Y d
  have hWV : W ⊆ V := iKg.isPreconnected.subset_right_of_subset_union hU hV hUV
    (fun x hx => by rw [frT, ← hcover]; exact Or.inl hx) ⟨v, hVW hv, hv⟩
  exact subset_antisymm hWV hVW
end PoincareMT.ahm
end
