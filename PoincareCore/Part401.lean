/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import PoincareCore.Part395
import PoincareCore.Part396
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem o00 (E : acB G T x)
    (Z W : G.Horizontal x) {b : ℝ} {U : Set ℝ}
    (akt : ∀ r ∈ U, (Z + r • W, b) ∈ E.domain) :
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : ℝ × ℝ => E.gamma (Z + z.2 • W) z.1) (Icc 0 b ×ˢ U) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have hk : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (Z + z.2 • W, z.1)) :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_fst
  have hkM : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × ℝ => (Z + z.2 • W, z.1)) := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod,
      chartedSpaceSelf_prod, chartedSpaceSelf_prod]
    exact hk.contMDiff
  exact E.dCi.comp hkM.contMDiffOn
    (fun z hz => (E.bIZ _).out (E.bkW _) (akt z.2 hz.2) hz.1)
theorem jF0 (E : acB G T x)
    (Z W : G.Horizontal x) {b c r : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (akt : ∀ v ∈ U, (Z + v • W, b) ∈ E.domain)
    (hc : c ∈ Ioo 0 b) (hr : r ∈ U) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : ℝ × ℝ => E.gamma (Z + z.2 • W) z.1) (c, r) := by
  apply (o00 E Z W akt (c, r)
    ⟨Ioo_subset_Icc_self hc, hr⟩).contMDiffAt
  exact mem_of_superset ((isOpen_Ioo.prod hU).mem_nhds ⟨hc, hr⟩)
    (fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
theorem vFm
    (E : acB G T x) (Z W : G.Horizontal x)
    {b c r : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (akt : ∀ v ∈ U, (Z + v • W, b) ∈ E.domain)
    (hc : c ∈ Ioo 0 b) (hr : r ∈ U) (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j)
    (hlift : ContMDiffAt (gI n) (gI n) ∞ lift
      (E.gamma (Z + r • W) c)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (lift (E.gamma (Z + z.2 • W) z.1)).2.val) (c, r) ∧
    ContDiffAt ℝ ∞ (fun v => deriv (fun s => (lift (E.gamma (Z + v • W) s)).2.val) c) r := by
  have hF := jF0 E Z W hU akt hc hr
  have hL := hlift.comp (c, r) hF
  have hq : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ => (lift (E.gamma (Z + z.2 • W) z.1)).2.val) (c, r) := by
    have h := (contMDiff_subtype_val.contMDiffAt.comp (c, r)
      (contMDiff_snd.contMDiffAt.comp (c, r) hL))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt
  refine ⟨hq, ?_⟩
  have hswap : ContDiffAt ℝ ∞
      (fun z : ℝ × ℝ => (lift (E.gamma (Z + z.1 • W) z.2)).2.val) (r, c) := by
    have hk : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.2, z.1)) (r, c) :=
      contDiffAt_snd.prodMk contDiffAt_fst
    have h := hq.comp (r, c) hk
    exact h
  have hd : ContDiffAt ℝ ∞
      (fun v => fderiv ℝ (fun s => (lift (E.gamma (Z + v • W) s)).2.val) c) r :=
    hswap.fderiv (g := fun _ => c) contDiffAt_const (by simp)
  simpa only [fderiv_apply_one_eq_deriv] using hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : TopologicalSpace G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQc
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (hcompact : IsCompact (univ : Set G.limit.rS.carrier))
    {L : ℝ} (hL : 1 < L) :
    ∀ᶠ k in atTop,
      let f := bll G F R k
      let g := M13.ado
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      G.exhaustion.space k = univ ∧
        f.target = connectedComponent (f G.limit.base) ∧
        aog g f.target ≤
          ENNReal.ofReal L * aog (G.limit.flow.metric 0) univ ∧
        aog (G.limit.flow.metric 0) univ ≤
          ENNReal.ofReal L * aog g f.target := by
  have alq : 0 < L := zero_lt_one.trans hL
  have hinv : L⁻¹ < 1 := (inv_lt_one₀ alq).mpr hL
  filter_upwards [Proofs.je.l1L G F R
    hcompact 0 G.limit.zero_mem (inv_pos.mpr alq) hinv,
    l2y G F R hcompact] with k hk kL
  let f := bll G F R k
  let g0 := G.limit.flow.metric 0
  let g : RiemannianMetric 3
      ((F (G.subsequence k)).slice
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).carrier :=
    M13.ado ((F (G.subsequence k)).metric
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
      (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  have h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have ht := dU0 G k
  have hsource : f.source = univ :=
    (ddH _ _ _ _ _ _).trans kL.1
  have hroot : 0 < Real.sqrt (V.scale (G.subsequence k)) :=
    Real.sqrt_pos.mpr (V.aez (G.subsequence k))
  have hnorm (x : G.limit.rS.carrier) (v : TangentSpace (𝓡 3) x) :
      g0.cV x v ≤ L * g.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ∧
      g.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ L * g0.cV x v := by
    have hn := hk.2.2 h0 ht x (mem_univ x) v
    change g0.cV x v ≤ (Real.sqrt (V.scale (G.subsequence k)) / L⁻¹) *
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).cV
          (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ∧
      ((F (G.subsequence k)).metric
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).cV
        (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
          (1 / (L⁻¹ * Real.sqrt (V.scale (G.subsequence k)))) * g0.cV x v at hn
    constructor
    · refine hn.1.trans_eq ?_
      change _ = L * RiemannianMetric.cV (M13.ado _ _ _) _ _
      rw [M13.dkM, div_inv_eq_mul]
      ring
    · change RiemannianMetric.cV (M13.ado _ _ _) _ _ ≤ _
      rw [M13.dkM]
      apply (mul_le_mul_of_nonneg_left hn.2 hroot.le).trans_eq
      field_simp
  have yI : aog g f.target ≤
      ENNReal.ofReal L * aog g0 univ := by
    have h := g0.gFR g f isOpen_univ
      (hsource ▸ f.contMDiffOn_toFun.of_le (by simp)) alq
      (fun x _ v => (hnorm x v).2)
    have himage : f '' univ = f.target := by
      simpa only [hsource] using f.toPartialEquiv.image_source_eq_target
    rwa [himage] at h
  have yQ : aog g0 univ ≤
      ENNReal.ofReal L * aog g f.target := by
    have hf : ContMDiffOn (𝓡 3) (𝓡 3) 1 f f.source :=
      f.contMDiffOn_toFun.of_le (by simp)
    have hi : ContMDiffOn (𝓡 3) (𝓡 3) 1 f.symm f.target :=
      f.contMDiffOn_invFun.of_le (by simp)
    have h := g.gFR g0 f.symm f.open_target hi alq
      (fun y hy v => g0.flU g
        f.toOpenPartialHomeomorph hf hi hy (fun w => (hnorm (f.symm y) w).1) v)
    have himage : f.symm '' f.target = univ := by
      exact f.toPartialEquiv.symm.image_source_eq_target.trans hsource
    rwa [himage] at h
  exact ⟨kL.1, kL.2 0 h0 ht, yI, yQ⟩
end PoincareMT.je
end
