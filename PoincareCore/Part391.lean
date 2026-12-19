/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import PoincareCore.Part387
import PoincareCore.Part388
import PoincareCore.Part389
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => NormedSpace
local notation:max "Qh" => ChartedSpace
local notation:max "Qi" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
noncomputable def eQY
    (G : wN n X time I) (T : ℝ) (x : G.Point)
    (Z : G.Horizontal x) (s : ℝ) :
    G.Horizontal x →L[ℝ] G.Horizontal (aNV G T x Z s) :=
  letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  (G.e9.aou (aNV G T x Z s)).comp
    (dof G (aNV G T x) s Z)
theorem o0C (Z : G.Horizontal x) :
    dof G (aNV G T x) 0 Z = 0 := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qd (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  unfold dof
  have aak : (fun V => aNV G T x V 0) = fun _ => x :=
    funext fiz
  rw [aak]
  exact mfderiv_const
theorem vGf
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ aXj G T x) (W : G.Horizontal x) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW
      (aNV G T x Z s)
      (dof G (aNV G T x) s Z W)) = 0 := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qd (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  rcases eq_or_lt_of_le (euk hs) with hs0 | hs0
  · subst s
    rw [o0C]
    simp only [zero_apply, map_zero]
    rfl
  obtain ⟨U, hU, hZU, ajU, hsm⟩ :=
    gAo jo j5 hbase hs0 hs
  have sO : Qi (𝓘(ℝ, G.Horizontal x)) (gI n) ∞
      (fun V => aNV G T x V s) U :=
    hsm.comp (contMDiff_id.prodMk (contMDiff_const (c := s))).contMDiffOn
      (fun _ hV => ⟨hV, hs0.le, le_rfl⟩)
  have hdiff := ((sO Z hZU).contMDiffAt (hU.mem_nhds hZU)).mdifferentiableAt
    (by simp)
  have htime : ContMDiff (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have ht := (htime.mdifferentiable (by simp)
    (aNV G T x Z s)).hasMFDerivAt.comp Z hdiff.hasMFDerivAt
  have hc : HasFDerivAt (fun V => G.e9.rW (aNV G T x V s))
      (0 : G.Horizontal x →L[ℝ] ℝ) Z := by
    apply (hasFDerivAt_const (T - s ^ 2) Z).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hZU] with V hV
    exact gAp hbase (ajU ⟨hV, hs0.le, le_rfl⟩)
  set_option backward.isDefEq.respectTransparency false in
    exact DFunLike.congr_fun (ht.hasFDerivAt.unique hc) W
set_option backward.isDefEq.respectTransparency false in
theorem lwJ
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ aXj G T x) (W : G.Horizontal x) :
    (eQY G T x Z s W).val =
      dof G (aNV G T x) s Z W := by
  let v : Qe (gI n) (aNV G T x Z s) :=
    dof G (aNV G T x) s Z W
  change (G.e9.aou _ v).val = v
  rw [G.e9.cRj]
  change v - (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW
    (aNV G T x Z s) v) •
      G.e9.ajt (aNV G T x Z s) = v
  rw [vGf jo j5 hbase hs W,
    zero_smul, sub_zero]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ylS
    (j5 : aaM.{u} 3) (LG : bmH G)
    {K : agd} (p : afC K)
    {B T S tau : ℝ} (hB : 1 ≤ B) {x y : G.Point}
    (path : zH G T 0 S x y) (hmin : ajV path)
    (kB : 0 < tau) (b18 : tau ≤ S)
    (hS : S ≤ wO (p.i + 1))
    (ajC : tau + a60 B (p.r (Fin.last p.i)) ≤ wO (p.i + 1))
    (hscalar : ∀ s ∈ Icc 0 S,
      -6 ≤ afA G.wC (path.curve s))
    (tO : ag5 G path ≤ 3 * Real.sqrt S)
    (beta : ℝ → G.Point)
    (aam : Qi 𝓘(ℝ, ℝ) (gI 3) 1 beta
      (Icc (Real.sqrt tau) (Real.sqrt (tau + a60 B (p.r (Fin.last p.i))))))
    (l9G : ∀ s ∈ Icc (Real.sqrt tau)
      (Real.sqrt (tau + a60 B (p.r (Fin.last p.i)))),
        G.e9.rW (beta s) = T - s ^ 2)
    (hjoin : beta (Real.sqrt tau) = path.curve tau)
    (l9H : ∀ s ∈ Ioo (Real.sqrt tau)
      (Real.sqrt (tau + a60 B (p.r (Fin.last p.i)))),
      k6.a4q G beta (Icc (Real.sqrt tau)
        (Real.sqrt (tau + a60 B (p.r (Fin.last p.i))))) s ≤
          2 * s ^ 2 * (4 * (p.r (Fin.last p.i))⁻¹ ^ 2 +
            8 * bJB B (p.r (Fin.last p.i)) ^ 2 /
              a60 B (p.r (Fin.last p.i)) ^ 2)) :
    ∃ comparison : zH G T 0
      (tau + a60 B (p.r (Fin.last p.i))) x
      (beta (Real.sqrt (tau + a60 B (p.r (Fin.last p.i))))),
      ag5 G comparison < aPZ p / 2 := by
  let d := a60 B (p.r (Fin.last p.i))
  let rho := bJB B (p.r (Fin.last p.i))
  let H := wO (p.i + 1)
  let C := 4 * (p.r (Fin.last p.i))⁻¹ ^ 2 + 8 * rho ^ 2 / d ^ 2
  have hd : 0 < d := fYp hB (p.r_pos _)
  have htd : 0 < tau + d := add_pos kB hd
  have hH : 0 < H := htd.trans_le ajC
  have hc : 0 < Real.sqrt tau := Real.sqrt_pos.mpr kB
  have hcb : Real.sqrt tau < Real.sqrt (tau + d) :=
    Real.sqrt_lt_sqrt kB.le (lt_add_of_pos_right _ hd)
  obtain ⟨E0, hE0⟩ := LG.fNE.idl T 0 S x y path hmin
  obtain ⟨R, _, _⟩ := LG.fNE.idm T 0 S x y path E0 hE0
  have hsub : Icc 0 (Real.sqrt tau) ⊆ nU 0 S := by
    simpa only [nU, Real.sqrt_zero] using
      Icc_subset_Icc (le_refl (0 : ℝ)) (Real.sqrt_le_sqrt b18)
  have hR : Qi 𝓘(ℝ, ℝ) (gI 3) ∞ R.curve
      (Icc 0 (Real.sqrt tau)) := R.smooth.mono (hsub.trans R.adn)
  have hRc : R.curve (Real.sqrt tau) = path.curve tau := by
    simpa only [Real.sq_sqrt kB.le] using R.agrees _ (hsub ⟨hc.le, le_rfl⟩)
  have aFu : R.curve 0 = x := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), path.aTy] using
      R.agrees                0 (hsub ⟨le_rfl, hc.le⟩)
  obtain ⟨gamma, kN, hleft, hright, pZF, pZG⟩ :=
    ylT hc.le hcb.le R.curve beta
      (hR.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) aam (hRc.trans hjoin.symm)
  have lB : ∀ s ∈ Icc 0 (Real.sqrt (tau + d)),
      G.e9.rW (gamma s) = T - s ^ 2 := by
    intro s hs
    by_cases hsc : s ≤ Real.sqrt tau
    · rw [hleft ⟨hs.1, hsc⟩]
      exact R.ay6 s (hsub ⟨hs.1, hsc⟩)
    · rw [hright ⟨(lt_of_not_ge hsc).le, hs.2⟩]
      exact l9G s ⟨(lt_of_not_ge hsc).le, hs.2⟩
  obtain ⟨partition, aev⟩ := ylU
    (Real.sqrt_pos.mpr htd) hc.le hcb.le gamma kN pZF pZG
  obtain ⟨hint, afT⟩ := ylV j5 gamma kN
    pZF pZG partition aev
  let D := k6.a4q G gamma (Icc 0 (Real.sqrt (tau + d)))
  have ylW : IntervalIntegrable D volume 0 (Real.sqrt tau) := hint.mono_set (by
    rw [uIcc_of_le hc.le, uIcc_of_le (Real.sqrt_nonneg _)]
    exact Icc_subset_Icc_right hcb.le)
  have pZH : IntervalIntegrable D volume (Real.sqrt tau) (Real.sqrt (tau + d)) :=
    hint.mono_set (by
      rw [uIcc_of_le hcb.le, uIcc_of_le (Real.sqrt_nonneg _)]
      exact Icc_subset_Icc_left hc.le)
  have ylX : (∫ s in 0..Real.sqrt tau, D s) =
      ag5 G (k6.cmv path tau kB b18) := by
    have heq : (∫ s in 0..Real.sqrt tau, D s) = ∫ s in 0..Real.sqrt tau,
        k6.a4q G R.curve (Icc 0 (Real.sqrt tau)) s := by
      apply intervalIntegral.integral_congr_Ioo_of_le hc.le
      intro s hs
      apply pZI
        (Icc_mem_nhds hs.1 (hs.2.trans_le hcb.le)) (Icc_mem_nhds hs.1 hs.2)
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
      exact hleft hz
    rw [heq]
    have h := k6.o0s j5
      (k6.cmv path tau kB b18) R.curve
      (by simpa only [nU, Real.sqrt_zero] using hR)
      (fun s hs => R.ay6 s (hsub (by
        simpa only [nU, Real.sqrt_zero] using hs)))
      (fun t ht => by
        have hs : Real.sqrt t ∈ Icc 0 (Real.sqrt tau) :=
          ⟨Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2⟩
        change R.curve (Real.sqrt t) = path.curve t
        simpa only [Real.sq_sqrt ht.1] using R.agrees _ (hsub hs))
    simpa only [Real.sqrt_zero, nU] using h
  have jtF : (∫ s in Real.sqrt tau..Real.sqrt (tau + d), D s) ≤
      Real.sqrt H * d * C := by
    apply ylY kB.le hd.le ajC (by dsimp [C]; positivity) pZH
    intro s hs
    have aap : D s = k6.a4q G beta
        (Icc (Real.sqrt tau) (Real.sqrt (tau + d))) s := by
      apply pZI (Icc_mem_nhds (hc.trans hs.1) hs.2)
        (Icc_mem_nhds hs.1 hs.2)
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
      exact hright hz
    rw [aap]
    exact l9H s hs
  have puf := ylZ p path kB b18 hS hscalar tO
  have aB6 : d * C ≤ 129 / 512 := yl0 hB (p.r_pos _)
  have afmf := mul_le_mul_of_nonneg_left aB6 (Real.sqrt_nonneg H)
  have afmg : partition.action ≤
      aPZ p / 2 - Real.sqrt H + Real.sqrt H * (129 / 512) := by
    rw [afT, ← intervalIntegral.integral_add_adjacent_intervals ylW pZH,
      ylX]
    nlinarith
  obtain ⟨q, hq⟩ := pZJ j5 htd gamma kN lB partition
  have aby : partition.action < aPZ p / 2 := by
    have hroot := Real.sqrt_pos.mpr hH
    linarith
  obtain ⟨k, hk⟩ := (hq.eventually_lt_const aby).exists
  have hstart : gamma 0 = x := (hleft ⟨le_rfl, hc.le⟩).trans aFu
  have j6 : gamma (Real.sqrt (tau + d)) = beta (Real.sqrt (tau + d)) :=
    hright ⟨hcb.le, le_rfl⟩
  have akj : ∃ comparison : zH G T 0 (tau + d)
      (gamma 0) (gamma (Real.sqrt (tau + d))),
      ag5 G comparison < aPZ p / 2 := ⟨q k, hk⟩
  rw [hstart, j6] at akj
  exact akj
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem xUr :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {S : aew.{u}} {J : Set ℝ}
        (G : ab9 S J) {t : ℝ}, t ∈ J →
        ∀ {P : Type v} [Qc P]
          (_Phi : (P × ℝ) ≃ₜ G.limit.carrier.carrier)
          {K : Set G.limit.carrier.carrier}, Qf K →
          (∀ x ∈ K, 0 < (G.limit.flow.connection t).aF x) →
          ∀ {B : ℝ}, 0 < B →
            ∀ᶠ k in atTop, ∃ htk : t ∈ Icc (-G.exhaustion.time k) 0,
              K ⊆ (bQa G k t htk).source ∧
                ∀ x ∈ K,
                  (∀ C : ℝ, C ≤ B → ∀ N : aBD
                    ((S.flow (G.subsequence k)).metric
                      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
                    ((S.flow (G.subsequence k)).connection
                      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))) C,
                    bQa G k t htk x ∉ N.carrier) ∧
                  (∀ epsilon : ℝ, epsilon ≤ oB → ∀ N : amn
                    ((S.flow (G.subsequence k)).metric
                      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))) epsilon,
                    bQa G k t htk x ∉ N.carrier) := by
  obtain ⟨oB, aQs, xUs, aeV⟩ :=
    xUe.{u}
  refine ⟨oB, aQs, xUs, ?_⟩
  intro S J G t ht P _ dQ K hK mo B hB
  let : ConnectedSpace G.limit.carrier.carrier := G.limit.connectedSpace
  have amp : ¬ Qf (univ : Set G.limit.carrier.carrier) := by
    intro hc
    let f : G.limit.carrier.carrier → ℝ := fun x => (dQ.symm x).2
    have hf : Continuous f := continuous_snd.comp dQ.symm.continuous
    have hsurj : Function.Surjective f := by
      intro r
      refine ⟨dQ ((dQ.symm G.limit.base).1, r), ?_⟩
      simp only [f, dQ.symm_apply_apply]
    have hcompact : Qf (range f) := by
      simpa only [image_univ] using hc.image hf
    exact noncompact_univ ℝ (hsurj.range_eq ▸ hcompact)
  have hf : ContinuousOn (G.limit.flow.connection t).aF K :=
    (G.limit.flow.connection t).ayr.continuousOn
  obtain ⟨b, hb, hbound⟩ := hK.exists_forall_le' hf mo
  let m := b / 2
  have hm : 0 < m := by dsimp [m]; positivity
  let r := max B 32 * m ^ (-1 / 2 : ℝ)
  have hr : 0 < r := mul_pos (hB.trans_le (le_max_left _ _))
    (Real.rpow_pos_of_pos hm _)
  obtain ⟨bkl, _, hKK, hcover⟩ := pPK G ht hK hr
  filter_upwards [hcover, iyD G ht hK hm] with k hc hs
  obtain ⟨htk, hsource, ahJ⟩ := hc
  obtain ⟨eVs, _, hscalar⟩ := hs
  refine ⟨htk, hKK.trans hsource, ?_⟩
  intro x hx
  have aiA : m ≤ ((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).aF
        (bQa G k t htk x) / S.scale (G.subsequence k) := by
    have h := hscalar x hx
    change |((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).aF
      (bQa G k t htk x) / S.scale (G.subsequence k) -
      (G.limit.flow.connection t).aF x| < m at h
    have hb' : b = 2 * m := by dsimp [m]; ring
    linarith [(abs_lt.mp h).1, hbound x hx]
  constructor
  · intro C hCB N hmem
    let : LocallyConnectedSpace ((S.flow (G.subsequence k)).slice
        ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).carrier :=
      ChartedSpace.locallyConnectedSpace (Qb ℝ (Fin 3)) _
    have hopen : IsOpen N.carrier := by
      rw [N.arX]
      exact isOpen_connectedComponent
    apply pQf (bQa G k t htk)
      amp N.compact hopen ⟨_, hmem⟩
    have o7 := xT0 N
      (S.aez (G.subsequence k)) hm hCB hmem aiA
    intro y hy
    apply ((ahJ x hx).2 y ?_).1
    exact (o7 hy).trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left B 32) (Real.rpow_nonneg hm.le _)))
  · intro epsilon hepsilon N hmem
    have hopen : IsOpen N.carrier := N.bPm ▸ N.az5.isOpen_range
    apply pQf (bQa G k t htk)
      amp N.compact hopen ⟨_, hmem⟩
    have o7 := (aeV ((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))) N hepsilon).2
      (S.aez (G.subsequence k)) hm hmem aiA
    intro y hy
    apply ((ahJ x hx).2 y ?_).1
    exact (o7 hy).trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right B 32) (Real.rpow_nonneg hm.le _)))
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
namespace aEd
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qb ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem lEP (D : aO g)
    (c : ℝ) (hc : 0 < c) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) :
    (asA g D c hc).laplacian f x = c⁻¹ * D.laplacian f x := by
  let A := D.connection (D.gradient f) x
  let B : Qe (𝓡 n) x →ₗ[ℝ] Qe (𝓡 n) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w => g.inner x (A v) w)
      (by intros; simp)
      (by intros; simp)
      (by intros; simp)
      (by intros; simp)
  have h := gl0 g c hc x B
  change (∑ i, D.k8 f x ((ac3 g c hc).orthonormalBasis x i)
      ((ac3 g c hc).orthonormalBasis x i)) =
    c⁻¹ * ∑ i, D.k8 f x (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  simpa only [B, A, LinearMap.mk₂_apply, D.aHf hf] using h
theorem xZq (D : aO g)
    (c : ℝ) (hc : 0 < c) (x : M) :
    (asA g D c hc).laplacian
        (asA g D c hc).aF x =
      c⁻¹ ^ 2 * D.laplacian D.aF x := by
  have heq : (asA g D c hc).aF =
      fun y => c⁻¹ * D.aF y := funext (bnW g D c hc)
  rw [heq, aO.beZ,
    lEP D c hc (D.atH x)]
  ring
theorem l4p
    {M' : Type*} [Qc M']
    [Qh (Qb ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']
    {g' : RiemannianMetric n M'} (D : aO g) (D' : aO g')
    {f : M → M'} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ v w : Qe (𝓡 n) y,
      g.inner y v w = g'.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v)
        (mfderiv (𝓡 n) (𝓡 n) f y w)) {x : M} (hx : x ∈ U) :
    D.laplacian D.aF x = D'.laplacian D'.aF (f x) := by
  have hscalar : D.aF =ᶠ[𝓝 x] D'.aF ∘ f :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
      (fun y hy => D.av9 D' hU hf d7 hy)
  rw [D.aUf hscalar]
  apply D.b89 D'
    ((hf x hx).contMDiffAt (hU.mem_nhds hx))
  · filter_upwards [hU.mem_nhds hx] with y hy
    have hb := g.aXJ g' y
      (fun v w => (d7 y hy v w).symm)
    let : FiniteDimensional ℝ (Qe (𝓡 n) y) := by
      unfold TangentSpace
      infer_instance
    let : FiniteDimensional ℝ (Qe (𝓡 n) (f y)) := by
      unfold TangentSpace
      infer_instance
    exact ⟨(LinearEquiv.ofBijective
      (mfderiv (𝓡 n) (𝓡 n) f y).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  · exact Filter.eventually_of_mem (hU.mem_nhds hx) d7
  · exact D'.atH (f x)
end aEd
namespace d9
variable {M : Type*} [Qc M]
  [Qh (Qb ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xZr
    (N : d9 g) (D' : aO g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {h : RiemannianMetric 3 (Qb ℝ (Fin 3))} (D : aO h)
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s) :
    D.laplacian D.aF 0 =
      N.scale ^ 4 * D'.laplacian D'.aF (N.cO (q, s)) := by
  let F := N.bmV q s
  let U : Set (Qb ℝ (Fin 3)) :=
    {x | ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp (continuous_const.add (RiemannianMetric.alu 2).symm.continuous))
  have h0U : 0 ∈ U := by simpa only [U, mem_ofPred_eq, map_zero, add_zero] using hs
  obtain ⟨V, hV, hVo, h0V⟩ := mem_nhds_iff.mp (heq.and (hU.mem_nhds h0U))
  have hF : Qi (𝓡 3) (𝓡 3) ∞ F V := fun x hx =>
    (N.pe3 q s (hV hx).2).contMDiffWithinAt
  have hc : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  let DN := asA g D' (N.scale⁻¹ ^ 2) hc
  have d7 : ∀ x ∈ V, ∀ v w : Qe (𝓡 3) x,
      h.inner x v w = (ac3 g (N.scale⁻¹ ^ 2) hc).inner (F x)
        (mfderiv (𝓡 3) (𝓡 3) F x v) (mfderiv (𝓡 3) (𝓡 3) F x w) := by
    intro x hx v w
    change h.jd x v w = _
    rw [(hV hx).1, N.pe4 q s (hV hx).2,
      a0l]
  have aeF := aEd.l4p D DN hVo hF d7 h0V
  simpa only [DN, aEd.xZq, inv_pow, inv_inv,
    ← pow_mul, F, jLe] using aeF
theorem xZm
    (N : d9 g) (D' : aO g) (q : aZ)
    (hcenter : N.cO (q, 0) = N.center)
    {h : RiemannianMetric 3 (Qb ℝ (Fin 3))} (D : aO h)
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q 0)
    (ab7 : -(1 / 6 : ℝ) ≤ D.laplacian D.aF 0) :
    (1 / 2 : ℝ) * D'.aF N.center ^ 2 ≤
      D'.laplacian D'.aF N.center + 2 * D'.z6 N.center := by
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have aeF := N.xZr D' q hzero D heq
  rw [hcenter] at aeF
  have hnormal := N.fkn D'
  have aCV : N.scale ^ 4 * D'.aF N.center ^ 2 = 1 := by
    nlinarith [sq_nonneg (N.scale ^ 2 * D'.aF N.center - 1),
      congrArg (fun r : ℝ => r ^ 2) hnormal]
  have mo : 0 < N.scale ^ 4 := pow_pos N.iO _
  have hbound : -(1 / 6 : ℝ) * D'.aF N.center ^ 2 ≤
      D'.laplacian D'.aF N.center := by
    apply (mul_le_mul_iff_right₀ mo).mp
    nlinarith [ab7, aeF, aCV]
  have htrace := D'.ibx N.center
  norm_num at htrace
  linarith
end d9
namespace bY
end bY
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.aho.byV
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private def c29 : ajl 3 :=
  ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩
private def pS4 (x : Qb ℝ (Fin 3)) :
    Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3) →L[ℝ] ℝ :=
  (16 / (‖x‖ ^ 2 + 4) ^ 2) • innerSL ℝ
private theorem x2w : ContDiff ℝ ∞ pS4 := by
  let : IsBoundedSMul ℝ (Qb ℝ (Fin 3) →L[ℝ]
      Qb ℝ (Fin 3) →L[ℝ] ℝ) := NormedSpace.toIsBoundedSMul
        (𝕜 := ℝ) (E := Qb ℝ (Fin 3) →L[ℝ]
          Qb ℝ (Fin 3) →L[ℝ] ℝ)
  have hs : ContDiff ℝ ∞ (fun x : Qb ℝ (Fin 3) =>
      16 / (‖x‖ ^ 2 + 4) ^ 2) :=
    contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
      (fun x => by positivity)
  exact hs.smul contDiff_const
def b65 : RiemannianMetric 3 (Qb ℝ (Fin 3)) :=
  RiemannianMetric.cyF pS4 x2w
    (fun x v w => by change _ * ⟪v, w⟫_ℝ = _ * ⟪w, v⟫_ℝ; rw [real_inner_comm])
    (fun x v hv => by
      change 0 < (16 / (‖x‖ ^ 2 + 4) ^ 2) * ⟪v, v⟫_ℝ
      exact mul_pos (by positivity) (real_inner_self_pos.mpr hv))
private theorem pS5 (q : ajl 3)
    (x v w : Qb ℝ (Fin 3)) :
    b65.inner x v w = (ady 3).inner
      ((chartAt (Qb ℝ (Fin 3)) q).symm x)
      (mfderiv (𝓡 3) (𝓡 3) (chartAt (Qb ℝ (Fin 3)) q).symm x v)
      (mfderiv (𝓡 3) (𝓡 3) (chartAt (Qb ℝ (Fin 3)) q).symm x w) :=
  (cOo q x v w).symm
theorem x2x : b65.abj.aF 0 = 6 := by
  have he := b65.abj.av9
    (ady 3).abj isOpen_univ
    (cer c29).contMDiffOn
    (fun x _ v w => pS5 c29 x v w)
    (mem_univ (0 : Qb ℝ (Fin 3)))
  rw [he]
  have hs := (ady 3).abj.e9d
    ((chartAt (Qb ℝ (Fin 3)) c29).symm 0) 1
    (emZ _)
  norm_num at hs
  exact hs
def jWD : ℝ :=
  dE0 b65.abj 0 (α := 1) (by norm_num)
theorem x2y : 0 < jWD :=
  x2p b65.abj 0 (by norm_num)
theorem x2z
    {M : Type*} [Qc M] [T2Space M] [CompactSpace M]
    [Qh (Qb ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g h : RiemannianMetric 3 M} (D : aO g) (DH : aO h)
    (hsec : ∀ (x : M) (v w : Qe (𝓡 3) x),
      aO.afl g x v w → D.oH x v w = 1)
    (x : M)
    (lZ : ∀ r : ℕ, r ≤ 2 → g.acp
      (D.aaC
        (fun y (v : Fin 2 → Qe (𝓡 3) y) =>
          h.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) x < jWD) :
    |DH.aF x - 6| < 1 := by
  have hsec' (y : M) (v w : Qe (𝓡 3) y)
      (hn : g.inner y v v * g.inner y w w - (g.inner y v w) ^ 2 ≠ 0) :
      D.oH y v w = 1 :=
    D.cOk y 1
      (fun a b haa hbb hab => hsec y a b ⟨haa, hbb, hab⟩) v w hn
  obtain ⟨F, hq, hFx, hF, _, hFm⟩ := akh.jfU
    (ady 3) g (ady 3).abj D
    emZ hsec' c29 x
  let c := chartAt (Qb ℝ (Fin 3)) c29
  let f := F ∘ c.symm
  let U : Set (Qb ℝ (Fin 3)) := c.symm ⁻¹' F.source
  have hU : IsOpen U := F.open_source.preimage
    (cer c29).continuous
  have hzero : (0 : Qb ℝ (Fin 3)) ∈ U := by
    simpa only [U, mem_preimage, c, a9O] using hq
  have hf : Qi (𝓡 3) (𝓡 3) ∞ f U :=
    hF.comp (cer c29).contMDiffOn (fun _ hy => hy)
  have hfm (y : Qb ℝ (Fin 3)) (hy : y ∈ U)
      (v w : Qb ℝ (Fin 3)) :
      b65.inner y v w = g.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    have hder := mfderiv_comp y
      ((hF.contMDiffAt (F.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      ((cer c29 y).mdifferentiableAt (by simp))
    change _ = g.inner (F (c.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (F ∘ c.symm) y v)
      (mfderiv (𝓡 3) (𝓡 3) (F ∘ c.symm) y w)
    rw [hder]
    exact (pS5 c29 y v w).trans (hFm _ hy _ _)
  have hinv (y : Qb ℝ (Fin 3)) (hy : y ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible := by
    have hb := b65.aXJ g y
      (fun u v => (hfm y hy u v).symm)
    let : FiniteDimensional ℝ (Qe (𝓡 3) y) :=
      VectorBundle.finiteDimensional ℝ (Qb ℝ (Fin 3))
        (Qe (𝓡 3) : Qb ℝ (Fin 3) → Type _) _
    let : FiniteDimensional ℝ (Qe (𝓡 3) (f y)) :=
      VectorBundle.finiteDimensional ℝ (Qb ℝ (Fin 3))
        (Qe (𝓡 3) : M → Type _) _
    exact ⟨(LinearEquiv.ofBijective
      (mfderiv (𝓡 3) (𝓡 3) f y).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  have hfzero : f 0 = x := by simpa only [f, Function.comp_apply, c,
    a9O] using hFx
  have he := x2q b65.abj 0
    (by norm_num : (0 : ℝ) < 1) D DH hU hzero hf hinv hfm
    (fun r hr => by simpa only [hfzero, jWD] using lZ r hr)
  simpa only [hfzero, x2x] using he
end PoincareMT.aho.byV
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aho.byV
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
theorem x1L
    {g₀ : RiemannianMetric 3 E} (D₀ : aO g₀) (p : E) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type u} [Qc X] [Qh E X] [IsManifold (𝓡 3) ∞ X]
        {g h₁ h₂ : RiemannianMetric 3 X} (D : aO g)
        {f : E → X} {U : Set E}, IsOpen U → p ∈ U →
        Qi (𝓡 3) (𝓡 3) ∞ f U →
        (∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible) →
        (∀ y ∈ U, ∀ v w : E, g₀.inner y v w = g.inner (f y)
          (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w)) →
        ∀ ρ : ℝ, 0 ≤ ρ →
        (∀ j ≤ m, ‖iteratedFDeriv ℝ j
          (h₁.c7 f - h₂.c7 f) p‖ ≤ ρ) →
        (∑ j ∈ Finset.range (m + 1),
          (g.acp (D.aaC (k := 2)
            (fun y v => h₁.inner y (v 0) (v 1) - h₂.inner y (v 0) (v 1)) j) (f p)) ^ 2) ≤
          C * ρ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := adY.jOd
    g₀ D₀ (K := {p}) isCompact_singleton m
  refine ⟨C, hC, ?_⟩
  intro X _ _ _ g h₁ h₂ D f U hU hp hf hinv d7 ρ hρ qO
  let B : E → Bilin := fun y => g₀.jd y +
    (h₁.c7 f y - h₂.c7 f y)
  have hB : ContDiffOn ℝ ∞ B U := by
    intro y hy
    have hfy := hf.contMDiffAt (hU.mem_nhds hy)
    exact ((g₀.afL y).add
      ((h₁.aii hfy).sub
        (h₂.aii hfy))).contDiffWithinAt
  obtain ⟨A, cQa, heq⟩ := adY.flp hU hB hp
  obtain ⟨V, asj, hV, hpV⟩ := mem_nhds_iff.mp (inter_mem heq (hU.mem_nhds hp))
  have hdiff : (A - g₀.jd) =ᶠ[𝓝 p]
      (h₁.c7 f - h₂.c7 f) := by
    filter_upwards [heq] with y hy
    change A y - g₀.jd y = _
    rw [hy]
    dsimp [B]
    abel
  have hb := hbound univ isOpen_univ (subset_univ _) A cQa.contDiffOn ρ hρ p
    (mem_singleton p) (fun j hj => by
      rw [(hdiff.iteratedFDeriv ℝ j).eq_of_nhds]
      exact qO j hj)
  have hnorm (j : ℕ) : g₀.acp (D₀.aaC (k := 2)
      (fun y v => A y (v 0) (v 1) - g₀.inner y (v 0) (v 1)) j) p =
      g.acp (D.aaC (k := 2)
        (fun y v => h₁.inner y (v 0) (v 1) - h₂.inner y (v 0) (v 1)) j) (f p) := by
    apply l48 D₀ D hV
      (hf.mono (fun y hy => (asj hy).2))
      (fun y hy => hinv y (asj hy).2) (fun y hy => d7 y (asj hy).2)
      ((adY.ebg cQa).sub
        (Poincare.bY.ad8.bES g₀))
      ((Poincare.bY.ad8.bES h₁).sub
        (Poincare.bY.ad8.bES h₂))
      (fun y hy v => ?_) j hpV
    rw [(asj hy).1]
    change (g₀.inner y (v 0) (v 1) +
      (h₁.inner (f y) _ _ - h₂.inner (f y) _ _)) - g₀.inner y (v 0) (v 1) = _
    abel
  change (∑ j ∈ Finset.range (m + 1),
    (g₀.acp (D₀.aaC (k := 2)
      (fun y v => A y (v 0) (v 1) - g₀.inner y (v 0) (v 1)) j) p) ^ 2) ≤ _ at hb
  simpa only [hnorm] using hb
end PoincareMT.aho.byV
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [Qh (Qb ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem dqZ
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t ≠ T) (x : H.aej g9)
    (v w : Qe (𝓡 3) x) :
    (H.cTD g9 t).inner x v w =
      (H.reference.flow.metric t).inner (x : M) v w := by
  rw [H.jWw g9 ht, bY.lhh,
    Poincare.Geometry.Manifold.ahV.a6g]
  rfl
theorem l4X
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t ∈ Ioo H.reference.kQ T)
    (x : H.aej g9) (v w : Qe (𝓡 3) x) :
    HasDerivAt (fun s => (H.cTD g9 s).inner x v w)
      (-2 * (H.reference.flow.connection t).e4 (x : M) v w) t := by
  apply ((H.reference.flow.equation t ⟨ht.1.le, ht.2⟩ (x : M) v w).hasDerivAt
    (Ico_mem_nhds_iff.mpr ht)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht.2] with s hs
  exact H.dqZ g9 (ne_of_lt hs) x v w
theorem x0N
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) (v w : Qe (𝓡 3) x) :
    HasDerivWithinAt (fun s => (H.cTD g9 s).inner x v w)
      (-2 * (H.agV g9).e4 x v w) (Ioc H.reference.kQ T) T := by
  let f : ℝ → ℝ := fun s => (H.cTD g9 s).inner x v w
  have abE : Tendsto f (𝓝[<] T) (𝓝 (f T)) := by
    have h := H.jWn g9 x.property v w
    have heq : f =ᶠ[𝓝[<] T] (fun t => (H.reference.flow.metric t).inner (x : M) v w) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact H.dqZ g9 (ne_of_lt ht) x v w
    have hT : f T = H.cvf g9 x.property v w := by
      dsimp only [f]
      rw [H.fZh g9]
      rfl
    rw [hT]
    exact h.congr' heq.symm
  have hderiv : Tendsto (deriv f) (𝓝[<] T)
      (𝓝 (-2 * (H.agV g9).e4 x v w)) := by
    have h := (tendsto_const_nhds (x := (-2 : ℝ))).mul
      (H.x0R g9 x v w)
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsLT H.reference.ag9] with t ht
    exact (H.l4X g9 ht x v w).deriv.symm
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun t ht => (H.l4X g9 ht x v w).differentiableAt.differentiableWithinAt)
    (abE.mono_left (nhdsWithin_mono T Ioo_subset_Iio_self))
    (Ioo_mem_nhdsLT H.reference.ag9) hderiv).mono Ioc_subset_Iic_self
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.aho.aXs
variable {G K : aXs.{u}}
def cCF (h : G = K) : G.slice.carrier ≃ₜ K.slice.carrier := by
  subst K
  exact Homeomorph.refl _
@[simp] theorem afkU (G : aXs.{u}) :
    cCF (rfl : G = G) = Homeomorph.refl _ := rfl
@[simp] theorem x7T (h : G = K) :
    (cCF h).symm = cCF h.symm := by
  subst K
  rfl
theorem l6g (h : G = K) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (cCF h) := by
  subst K
  exact contMDiff_id
theorem pUg (h : G = K) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (cCF h).symm := by
  rw [x7T]
  exact l6g h.symm
theorem x7U (h : G = K) (x : G.slice.carrier) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (cCF h) x) := by
  subst K
  change Function.Bijective (mfderiv (𝓡 3) (𝓡 3) id x)
  rw [mfderiv_id]
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
theorem x7V (h : G = K) (x : G.slice.carrier)
    (v w : Qe (𝓡 3) x) :
    K.metric.inner (cCF h x)
      (mfderiv (𝓡 3) (𝓡 3) (cCF h) x v)
      (mfderiv (𝓡 3) (𝓡 3) (cCF h) x w) = G.metric.inner x v w := by
  subst K
  change G.metric.inner x (mfderiv (𝓡 3) (𝓡 3) id x v)
    (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id]
  rfl
theorem pUh (h : G = K) (x : G.slice.carrier) :
    K.connection.aF (cCF h x) = G.connection.aF x := by
  subst K
  rfl
end PoincareMT.aho.aXs
namespace PoincareMT.zX
open aho
variable {M : Type u} [Qc M]
  [Qh (Qb ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def bA7 (H : zX F T M)
    (g9 : kD.{u}) {t : ℝ} (ht : t ≠ T) :
    (F.slice t).carrier ≃ₜ (H.aYf g9 t).slice.carrier :=
  aXs.cCF (H.gJv g9 ht).symm
theorem izW (H : zX F T M)
    (g9 : kD.{u}) {t : ℝ} (ht : t ≠ T) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (H.bA7 g9 ht) :=
  aXs.l6g (H.gJv g9 ht).symm
theorem l53 (H : zX F T M)
    (g9 : kD.{u}) {t : ℝ} (ht : t ≠ T) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (H.bA7 g9 ht).symm :=
  aXs.pUg (H.gJv g9 ht).symm
theorem l54 (H : zX F T M)
    (g9 : kD.{u}) {t : ℝ} (ht : t ≠ T)
    (x : (F.slice t).carrier) (v w : Qe (𝓡 3) x) :
    (H.aYf g9 t).metric.inner (H.bA7 g9 ht x)
      (mfderiv (𝓡 3) (𝓡 3) (H.bA7 g9 ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (H.bA7 g9 ht) x w) =
        (F.metric t).inner x v w :=
  aXs.x7V
    (G := aXs.jW3 F t) (K := H.aYf g9 t)
    (H.gJv g9 ht).symm x v w
theorem x7O (H : zX F T M)
    (g9 : kD.{u}) {t : ℝ} (ht : t ≠ T)
    (x : (F.slice t).carrier) :
    (H.aYf g9 t).connection.aF
      (H.bA7 g9 ht x) = (F.connection t).aF x :=
  aXs.pUh
    (G := aXs.jW3 F t) (K := H.aYf g9 t)
    (H.gJv g9 ht).symm x
def aQH (H : zX F T M)
    (g9 : kD.{u}) :
    (H.aYf g9 T).slice.carrier ≃ₜ H.aej g9 :=
  aXs.cCF (H.edb g9)
theorem izN (H : zX F T M)
    (g9 : kD.{u}) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (H.aQH g9) :=
  aXs.l6g (H.edb g9)
theorem l5S (H : zX F T M)
    (g9 : kD.{u}) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (H.aQH g9).symm :=
  aXs.pUg (H.edb g9)
theorem x7m (H : zX F T M)
    (g9 : kD.{u})
    (x : (H.aYf g9 T).slice.carrier) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (H.aQH g9) x) :=
  aXs.x7U (H.edb g9) x
theorem jWV (H : zX F T M)
    (g9 : kD.{u})
    (x : (H.aYf g9 T).slice.carrier) :
    (H.agV g9).aF (H.aQH g9 x) =
      (H.aYf g9 T).connection.aF x :=
  aXs.pUh
    (G := H.aYf g9 T) (K := H.izU g9)
    (H.edb g9) x
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w69 (P : aov)
    {g₀ : k5} (E : agj g₀)
    (epsilon C H₀ : ℝ) (hH₀ : 0 < H₀)
    (hbad : ∀ B : ℝ, 0 < B → ∃ t, ∃ ht : t ∈ Ico 0 E.flow.base.lifetime,
      ∃ x : cZ, B ≤ (E.flow.connection t).aF x ∧
        ¬aRg (F := aNe E.flow.base.flow)
          t ((ase ht).symm x) epsilon C) :
    ∃ (t : ℕ → ℝ) (x : ℕ → cZ)
      (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
      (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop),
      (∀ k : ℕ, H₀ + (k : ℝ) ≤ (E.flow.connection (t k)).aF (x k)) ∧
      (∀ k, ¬aRg (F := aNe E.flow.base.flow)
        (t k) ((ase (ht k)).symm (x k)) epsilon C) ∧
      ∀ k, esK
        ((afJ P E t x ht hR).flow k) epsilon C
        ((afJ P E t x ht hR).base k).1
        ((afJ P E t x ht hR).base k).2 := by
  let Good (t : ℝ) (x : cZ) : Prop :=
    ∀ ht : t ∈ Ico 0 E.flow.base.lifetime,
      aRg (F := aNe E.flow.base.flow)
        t ((ase ht).symm x) epsilon C
  have ctZ : ∀ B : ℝ, 0 < B → ∃ t ∈ Ico 0 E.flow.base.lifetime,
      ∃ x : cZ, B ≤ (E.flow.connection t).aF x ∧ ¬Good t x := by
    intro B hB
    obtain ⟨t, ht, x, hx, fWm⟩ := hbad B hB
    exact ⟨t, ht, x, hx, fun h => fWm (h ht)⟩
  obtain ⟨t, x, ht, hx, fWm, hR, bFZ⟩ :=
    w7a E.flow Good H₀ hH₀ ctZ
  refine ⟨t, x, ht, hR, hx, ?_, ?_⟩
  · intro k adX
    exact fWm k (fun _ => adX)
  · intro k s hs hst y tW
    have jg := scalar_eq P E.flow.base.flow (ht k) (x k)
    have hscalar := scalar_eq P E.flow.base.flow hs y.val
    have b8Y : 4 * (E.flow.connection (t k)).aF (x k) ≤
        (E.flow.connection s).aF y.val := by
      exact (congrArg (fun r : ℝ => 4 * r) jg).symm ▸ (hscalar ▸ tW)
    exact ⟨bFZ k s hs hst y.val b8Y hs⟩
end PoincareMT.lN.aiF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zMA
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (χ : Real → Real) (fWz : ContDiff Real ∞ χ)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh) :
    ∃ K : Set E3, Qf K ∧
      ∃ H₂ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, H₂ y = y) ∧ EqOn H₂ id data.toalJ.aqh ∧
        ∀ i, H₂ '' (H '' data.toalJ.C i) =
          data.toalJ.awq i := by
  obtain ⟨E, aRv, cUB, btA, K, hK, F, arE, brA, bkx, bxR⟩ :=
    zP7 data hg Φ hzero hΦ hΦinv χ fWz H
      hH hχ apm ae0
  have awY : ∀ i, ∃ U : Set E3, IsOpen U ∧
      (fun x => data.toalJ.aa7 (data.am9 i x)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      (E '' range g) ∩ U =
        (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U := by
    intro i
    obtain ⟨U, hU, lW, _, awY⟩ := btA i
    exact ⟨U, hU, lW, awY⟩
  let c := (data.ends.adT + data.ends.adM) / 2
  have hlc : data.ends.adT < c := by dsimp [c]; linarith [data.ends.bwz]
  have hcu : c < data.ends.adM := by dsimp [c]; linarith [data.ends.bwz]
  obtain ⟨Kl, hKl, Rl, hRl, qx7, zP8⟩ :=
    zP9 data hg Φ χ H hH hχ apm ae0
      E F aRv cUB brA bkx awY hlc hcu
  obtain ⟨Ku, hKu, Ru, hRu, qx9, zQa⟩ :=
    zPX data hg Φ χ H hH hχ apm ae0
      E F aRv cUB brA bkx awY hlc hcu
  have zQb : EqOn Rl id (data.toalJ.flatten ⁻¹'
      data.toalJ.aqh) := by
    rw [← qx6]
    exact qx7.mono subset_union_left
  have zQc : EqOn Ru id (data.toalJ.flatten ⁻¹'
      data.toalJ.aqh) := by
    rw [← qx6]
    exact qx9.mono subset_union_left
  obtain ⟨L, hL, R, bfi, mvM, b0t⟩ :=
    zPT data E Rl Ru aRv
      hKl hKu hRl hRu hlc.le hcu.le (qx7.mono subset_union_right)
      (qx9.mono subset_union_right) zQb zQc zP8 zQa
  exact zPW data H E F R hK hL
    arE brA bxR bfi mvM b0t
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abtO
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qa X V3) {R A : Set X}
    (hR : j3 e R) (beF : IsConnected R) (hB : Qf (frontier R))
    (j6 : bKn R) (hA : Qf A) (hAR : A ⊆ R) :
    ∃ (n : ℕ) (K : Set X) (S : Fin n → Set X),
      Qf K ∧ IsConnected K ∧ K ⊆ R ∧ j3 e K ∧
      (∀ i, Nonempty (oG e (S i))) ∧
      (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, S i ⊆ interior R) ∧
      frontier K = frontier R ∪ (⋃ i, S i) ∧
      (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
        interior ((Subtype.val : R → X) ⁻¹' K) := by
  classical
  obtain ⟨C, K, F, hC, _hCconn, _hCPL, _hCR, hBC, eDY,
    hK, a89, aRw, _hCK, hKR, hFne, hF, hFi, hBF, cW, hrel,
    aHb, hloops, abxC⟩ :=
    abuM e hR beF hB j6 hA hAR
  obtain ⟨_hY, hFY, j8⟩ := Set.eiM hC.isClosed hBC
    (hFi.trans interior_subset) aHb hrel cW
  obtain ⟨n, S, _hn, hcover, hdisjoint, aqt, halt⟩ :=
    aRw.abvg hK hF hFne
      (hFi.trans interior_subset) hBF cW hC hBC aHb hrel hloops
  have hS : ∀ i, Nonempty (oG e (S i)) := by
    intro i
    rcases halt i with aaW | ⟨d, P, hP, _hside, bpA, hsource, hval,
      g, gamma, hg, hgP, kN, anv⟩
    · exact aaW
    · exfalso
      let f : C(D, P) := ⟨fun x => ⟨g x, hgP x.property⟩,
        (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn).subtype_mk _⟩
      have hmark : (Subtype.val : ↥(R \ C) → X) ⁻¹' F ⊆ frontier P :=
        bpA.symm.subset
      have hopen : IsOpen ((Subtype.val : frontier P → ↥(R \ C)) ⁻¹'
          ((Subtype.val : ↥(R \ C) → X) ⁻¹' F)) := by
        have heq : (Subtype.val : frontier P → ↥(R \ C)) ⁻¹'
            ((Subtype.val : ↥(R \ C) → X) ⁻¹' F) = univ := by
          ext x
          exact iff_of_true (bpA.subset x.property) (mem_univ x)
        rw [heq]
        exact isOpen_univ
      obtain ⟨disk⟩ := dO.q1v d P hP _ hmark
        hopen f gamma kN ⊥ inferInstance
        (fun h => anv (Subgroup.mem_bot.mp h))
      obtain ⟨rim, hj, hemb, hjY, lW, kZ, hout, _⟩ :=
        disk.abvt aRw j8 hFY hsource hval bpA
      exact hout (abxC _ hj hemb hjY kZ rim (fun u => (lW u).symm))
  refine ⟨n, K, S, hK, a89, hKR, aRw, hS, hdisjoint,
    fun i => (aqt i).2.2.1.trans hFi, ?_, ?_⟩
  · simpa only [hcover] using cW
  · exact fun x hx => aHb (interior_subset (eDY hx))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Q" => sphere (0 : V2) 1
local notation "Rim" => Set.prod (sphere (0 : V1) 1) Q
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa A V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ A} {f : A → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s t : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem abfQ (step : Geometry.aaU.Step s t)
    (hS : S.space = source) (hSf : S.faces.Finite)
    (ae5 : ∀ x ∈ Rim, (f x : V3) = h (coordinates x))
    {R : Set (aIU L retained)}
    (he : j3 (fun _ : Unit ↦
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
        (aIU L retained) (b7R L retained)) R)
    {j : A → t.Carrier} (hj : e5 t.charts j S.space)
    (hji : IsEmbedding (fun x : S.space ↦ j x))
    (hjR : MapsTo j S.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ S.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Rim)
    (oL : ∀ (b : Bool) (u : Q), j (endpoint b, u) = t.aRB hS b u)
    (hinj : ∀ b : Bool, Function.Injective (fun u : Q ↦ f (endpoint b, u)))
    (hdis : Disjoint (range (fun u : Q ↦ f (endpoint false, u)))
      (range (fun u : Q ↦ f (endpoint true, u)))) :
    ∃ g : A → s.Carrier, e5 s.charts g S.space ∧
      IsEmbedding (fun x : S.space ↦ g x) ∧ MapsTo g S.space (s.projection ⁻¹' R) ∧
      (∀ x ∈ S.space, g x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim) ∧
      ∀ (b : Bool) (u : Q), g (endpoint b, u) = s.aRB hS b u := by
  obtain ⟨period, H, _, p, _, _, hHi, hHv, hHb, _, _, _, _, hp, hpR, ah0,
    dYs, _, _, _, h9U, gRV, _, ⟨M⟩, _⟩ :=
    step.abfV he hS hSf hj hji hjR kZ
      oL hinj hdis
  obtain ⟨g, hg, hgi, hgR, blU, c5A⟩ :=
    abfS L retained s hS ae5 period
      (s.f9U he) p hp hpR ah0 dYs M h9U gRV
  exact s.abe4 hS period H hHi hHv hHb
    g hg hgi hgR blU c5A
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] PoincareMT.aY.aeQ.axw.qXC PoincareMT.aY.aeQ.axw.qXF
open Set Geometry
namespace PoincareMT.aY.aeQ
def f6O
    {E X : Type*} [Qd E] [Qg ℝ E]
    (K J : SimplicialComplex ℝ E) (g : E → X) (S : Set X) :
    Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)) :=
  {c | ∃ x : (K.space \ g ⁻¹' S : Set E),
    (x : E) ∈ J.space ∧ ConnectedComponents.mk x = c}
theorem aazH
    {E X : Type*} [Qd E] [Qg ℝ E] [DecidableEq E]
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJK : J ≤ K)
    (g : E → X) (S : Set X) (hJS : Disjoint (g '' J.space) S) :
    (f6O K J g S).Finite ∧
      (f6O K J g S).ncard ≤ J.vertices.ncard := by
  classical
  have aazI : J.faces.Finite := hK.subset hJK
  have hV : J.vertices.Finite := by
    rw [J.vertices_eq]
    exact aazI.biUnion (fun a _ => a.finite_toSet)
  letI : Finite J.vertices := hV.to_subtype
  have hJP : J.space ⊆ K.space \ g ⁻¹' S := by
    intro x hx
    exact ⟨SimplicialComplex.zV hJK hx,
      fun hs => disjoint_left.mp hJS ⟨x,hx,rfl⟩ hs⟩
  let inc : J.vertices → (K.space \ g ⁻¹' S : Set E) :=
    fun p => ⟨p,hJP (J.vertices_subset_space p.property)⟩
  let mark := fun p : J.vertices => ConnectedComponents.mk (inc p)
  have hrange : range mark = f6O K J g S := by
    ext c
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨inc p,J.vertices_subset_space p.property,rfl⟩
    · rintro ⟨x,hxJ,rfl⟩
      obtain ⟨t,ht,hxt⟩ := SimplicialComplex.mem_space_iff.mp hxJ
      obtain ⟨p,hpt⟩ := J.nonempty_of_mem_faces ht
      have eB2 : p ∈ convexHull ℝ (t : Set E) := subset_convexHull ℝ _ hpt
      have hconn := (convex_convexHull ℝ (t : Set E)).isPreconnected
      have hpc : p ∈ connectedComponentIn (K.space \ g ⁻¹' S) (x : E) :=
        hconn.subset_connectedComponentIn hxt
          ((J.convexHull_subset_space ht).trans hJP) eB2
      refine ⟨⟨p,J.ala ht hpt⟩,?_⟩
      exact (Topology.cU7 x.property
        (hJP (J.vertices_subset_space (J.ala ht hpt)))).mp hpc
  rw [←hrange]
  refine ⟨finite_range mark,?_⟩
  have hbound : (range mark).ncard ≤ Nat.card J.vertices := by
    simpa only [image_univ,ncard_univ] using
      (ncard_image_le (s := (univ : Set J.vertices)) (f := mark))
  simpa only [Nat.card_coe_set_eq] using hbound
theorem mAJ
    {Y : Type*} [Qc Y] {P : Set Y} {x y : Y}
    (hx : x ∈ P) (hy : y ∈ P) (hyc : y ∈ closure (connectedComponentIn P x)) :
    y ∈ connectedComponentIn P x := by
  have heq : (Subtype.val : P → Y) ⁻¹' closure (connectedComponentIn P x) =
      connectedComponent (⟨x,hx⟩ : P) := by
    rw [connectedComponentIn_eq_image hx,
      ←Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      isClosed_connectedComponent.closure_eq]
  have hmem : (⟨y,hy⟩ : P) ∈ connectedComponent (⟨x,hx⟩ : P) := heq.subset hyc
  rw [connectedComponentIn_eq_image hx]
  exact ⟨⟨y,hy⟩,hmem,rfl⟩
theorem aazJ
    {E X : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qc X]
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) {R S : Set X} (hKR : g '' K.space ⊆ R)
    (hmark : ∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ J.space)
    (hS : S ⊆ interior R)
    (x : (K.space \ g ⁻¹' S : Set E))
    (hx : ConnectedComponents.mk x ∉ f6O K J g S) :
    MapsTo g (closure (connectedComponentIn (K.space \ g ⁻¹' S) (x : E))) (interior R) := by
  intro y hy
  have hyK : y ∈ K.space :=
    (K.adC hK).isClosed.closure_subset_iff.mpr
      ((connectedComponentIn_subset _ _).trans inter_subset_left) hy
  by_contra aB5
  have auv : g y ∈ frontier R := ⟨subset_closure (hKR ⟨y,hyK,rfl⟩),aB5⟩
  have hyP : y ∈ K.space \ g ⁻¹' S := ⟨hyK,fun hs => aB5 (hS hs)⟩
  have hyc := mAJ x.property hyP hy
  apply hx
  exact ⟨⟨y,hyP⟩,(hmark y hyK).mp auv,
    (Topology.cU7 x.property hyP).mp hyc⟩
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
variable {X E ι : Type*} [Qc X]
  [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
def aE2 (e : ι → Qa X V3)
    (f : X → E) (R : Set X) : Prop :=
  (∀ i, k7 (f ∘ (e i).symm) (e i).target) ∧
  ∃ (n : ℕ) (A r : Fin n → Set V4) (M : Set E)
    (G : R ≃ₜ M) (C : M ≃ₜ (Sphere \ ⋃ i, A i \ r i : Set V4)),
    (∀ i, c8 V3 (A i) (r i) ∧ A i ⊆ Sphere ∧
      IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A i \ r i))) ∧
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    (∀ x : R, (G x : E) = f x) ∧ C.f8 ∧
    ∀ x : R, (x : X) ∈ frontier R ↔ (C (G x) : V4) ∈ ⋃ i, r i
def ank (e : ι → Qa X V3)
    (f : X → E) (Q : Set X) : Prop :=
  ∀ x ∈ Q, ¬ aE2 e f (connectedComponentIn Q x)
theorem aE2.f5z
    {e : ι → Qa X V3} {f : X → E} {R : Set X} {M : Set E}
    {κ : Type*} [Finite κ]
    (A r : κ → Set V4) (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ Sphere)
    (aSX : Pairwise fun i j => Disjoint (A i) (A j))
    (hAo : ∀ i, IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A i \ r i)))
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (G : R ≃ₜ M) (hG : ∀ x : R, (G x : E) = f x)
    (C : M ≃ₜ (Sphere \ ⋃ i, A i \ r i : Set V4)) (hC : C.f8)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C (G x) : V4) ∈ ⋃ i, r i) :
    aE2 e f R := by
  classical
  letI := Fintype.ofFinite κ
  let l := Fintype.equivFin κ
  have eoQ (s : κ → Set V4) : (⋃ i : Fin (Fintype.card κ), s (l.symm i)) = ⋃ i, s i := by
    apply Subset.antisymm
    · exact iUnion_subset (fun i => subset_iUnion s (l.symm i))
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨l i, by simpa using hi⟩
  have htarget : (Sphere \ ⋃ i, A i \ r i : Set V4) =
      Sphere \ ⋃ i : Fin (Fintype.card κ), A (l.symm i) \ r (l.symm i) := by
    rw [eoQ (fun i => A i \ r i)]
  let C' := (Homeomorph.setCongr (rfl : M = M)).trans (C.trans (Homeomorph.setCongr htarget))
  refine ⟨hf, Fintype.card κ, A ∘ l.symm, r ∘ l.symm, M, G, C',
    (fun i => ⟨hA _, hAS _, hAo _⟩),
    (fun i j hij => aSX (l.symm.injective.ne hij)), hG, hC.setCongr rfl htarget, ?_⟩
  intro x
  change (x : X) ∈ frontier R ↔ (C (G x) : V4) ∈ ⋃ i, r (l.symm i)
  rw [eoQ r]
  exact hmark x
theorem aE2.aanw [T2Space X]
    {e : ι → Qa X V3} {f : X → E}
    {R : Set X} {j : (Fin 2 → ℝ) → X}
    (P : uY e R j) (hR : Qf R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY)
    (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b)
    (oq : aE2 e f (connectedComponentIn R (a false)))
    {ν : Type*} [Finite ν] (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier P.vY = ⋃ i, S i) :
    Disjoint (connectedComponentIn P.vY (a false))
      (connectedComponentIn P.vY (a true)) ∧
      ∀ b, aE2 e f (connectedComponentIn P.vY (a b)) := by
  obtain ⟨hf, n, A, r, M, G, C, hA, aSX, hG, hC, hmark⟩ := oq
  obtain ⟨hdis, _, ayf⟩ := P.aam3 hR hopen hPL a ha
    A r (fun i => (hA i).1) (fun i => (hA i).2.1) aSX (fun i => (hA i).2.2)
    f hf G hG C hC hmark S sS aP4 cW
  refine ⟨hdis, ?_⟩
  intro b
  obtain ⟨B, hB, avM, u, H, hH, hu, _, fq⟩ := ayf b
  exact aE2.f5z B _
    (fun i => (hB i).1) (fun i => (hB i).2.1) avM (fun i => (hB i).2.2)
    hf u hu H hH fq
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.keB
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    IsConnected (frontier (closure (p7 ι κ L \ D))) := by
  classical
  obtain ⟨hι⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hi
  let : Unique ι := hι
  let : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let q : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  let R := p7 ι κ L
  let E := closure (R \ D)
  let T := E ∩ D
  let A := (q '' Metric.ball (0 : κ → ℝ) (3/2))ᶜ
  let sides (t : ℝ) : Set (lY ι κ L) := {fun _ => t} ×ˢ A
  have hAc : IsConnected A := b.aaNk (by omega) (by omega)
  have kH (t : ℝ) : IsConnected (sides t) := isConnected_singleton.prod hAc
  have hmark : D ∩ frontier R = aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  obtain ⟨hEc,hER,hunion,kS,_,_,cW⟩ := b.bQQ he hdim hi
  have hold : E ∩ frontier R = sphere (0 : ι → ℝ) 1 ×ˢ A := by
    ext x
    have hf : x ∈ frontier R ↔ x.1 ∈ sphere (0 : ι → ℝ) 1 := by
      simp only [R,p7,frontier_prod_univ_eq,
        frontier_closedBall _ one_ne_zero,mem_prod,mem_univ,and_true]
    constructor
    · rintro ⟨hxE,hxf⟩
      refine ⟨hf.mp hxf,?_⟩
      rintro ⟨z,hz,hzx⟩
      have dtz : x ∈ aCn ι κ L (3/2) :=
        ⟨(x.1,z),⟨hf.mp hxf,ball_subset_closedBall hz⟩,Prod.ext rfl hzx⟩
      have hxD := (hmark.symm.subset dtz).1
      have hxT := kS.subset ⟨hxE,hxD⟩
      apply hxT.2
      refine ⟨dtz,?_⟩
      rintro ⟨w,hw,hwx⟩
      have heq := b.dIf (by omega)
        (sphere_subset_closedBall hw.2) (ball_subset_closedBall hz)
        ((congrArg Prod.snd hwx).trans hzx.symm)
      have hn : dist w.2 0 = 3/2 := hw.2
      have hz' : dist z 0 < 3/2 := hz
      rw [heq] at hn
      linarith
    · rintro ⟨hxf,hxA⟩
      exact ⟨b.keD he hdim hi (hf.mpr hxf) hxA,
        hf.mpr hxf⟩
  have ao6 : sphere (0 : ι → ℝ) 1 ×ˢ A = sides (-1) ∪ sides 1 := by
    ext x
    have hconst : x.1 = (fun _ => x.1 default) :=
      funext (fun i => congrArg x.1 (Subsingleton.elim i default))
    have hn : ‖x.1‖ = |x.1 default| := by
      conv_lhs => rw [hconst]
      simp only [pi_norm_const,Real.norm_eq_abs]
    simp only [sides,mem_prod,mem_sphere_zero_iff_norm,hn,mem_union,mem_singleton_iff]
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    constructor
    · rintro ⟨h|h,hA⟩
      · exact Or.inr ⟨hconst.trans (by rw [h]),hA⟩
      · exact Or.inl ⟨hconst.trans (by rw [h]),hA⟩
    · rintro (⟨h,hA⟩|⟨h,hA⟩)
      · exact ⟨Or.inr (congrFun h default),hA⟩
      · exact ⟨Or.inl (congrFun h default),hA⟩
  obtain ⟨p,hp,_,himage,_⟩ := b.qU8 he hdim hi
  have hTc : IsPreconnected T := by
    change IsPreconnected (closure (p7 ι κ L \ D) ∩ D)
    rw [← himage]
    exact (qVm (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (4 : ℝ) * 1 < 8)).image p hp.continuousOn
  have nZ (t : ℝ) (ht : |t| = 1) : (T ∩ sides t).Nonempty := by
    let z : κ → ℝ := fun _ => 3/2
    have hz : z ∈ sphere (0 : κ → ℝ) (3/2) := by
      simp [z,pi_norm_const]
    have hf : (fun _ : ι => t) ∈ sphere (0 : ι → ℝ) 1 := by
      simpa [mem_sphere_zero_iff_norm,pi_norm_const,Real.norm_eq_abs] using ht
    let x : lY ι κ L := (fun _ => t,q z)
    have lW : x ∈ awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3/2)) :=
      ⟨((fun _ => t),z),⟨hf,hz⟩,rfl⟩
    have dtz := image_mono (prod_mono subset_rfl sphere_subset_closedBall) lW
    have hxD := (hmark.symm.subset dtz).1
    have hxf := (hmark.symm.subset dtz).2
    have ag8 := ((b.ball.ftK b.a0c).symm.subset
      ⟨hxD,hxf⟩).1
    have hxT : x ∈ T := kS.symm.subset ⟨ag8,fun h => h.2 lW⟩
    refine ⟨x,hxT,?_,?_⟩
    · rfl
    · rintro ⟨w,hw,hwx⟩
      have heq := b.dIf (by omega)
        (ball_subset_closedBall hw) (sphere_subset_closedBall hz) hwx
      subst w
      have hn : dist z 0 = 3/2 := hz
      have hn' : dist z 0 < 3/2 := hw
      linarith
  have hm := nZ (-1) (by norm_num)
  have hp' := nZ 1 (by norm_num)
  have hc := hTc.union' hm (kH (-1)).isPreconnected
  have hc' := hc.union' (hp'.mono (by intro x hx; exact ⟨Or.inl hx.1,hx.2⟩))
    (kH 1).isPreconnected
  rw [cW,← kS,hold,ao6,← union_assoc]
  exact ⟨hm.mono (fun _ hx => Or.inl (Or.inl hx.1)),hc'⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
theorem aaHZ
    {V Y : Type*} [Qd V] [Qg ℝ V] [ProperSpace V]
    [Qc Y] [T2Space Y]
    (q : V → Y) (hq : Continuous q) (hqo : IsOpenMap q)
    (hi : InjOn q (closedBall (0 : V) (3/2))) :
    ∃ r : C({y : Y // y ∉ q '' ball (0 : V) 1},
        {y : Y // y ∉ q '' ball (0 : V) (3/2)}),
      ∀ x : {y : Y // y ∉ q '' ball (0 : V) 1},
        (x : Y) ∉ q '' ball (0 : V) (3/2) → (r x : Y) = x := by
  classical
  let C := closedBall (0 : V) (3/2)
  let Z := (q '' ball (0 : V) 1)ᶜ
  let W := (q '' ball (0 : V) (3/2))ᶜ
  let f : C → q '' C := fun x => ⟨q x, x, x.property, rfl⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hf : Continuous f := (hq.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (hi x.property y.property (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let H := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
  have hH (y : q '' C) : q (H.symm y) = y :=
    congrArg Subtype.val (H.apply_symm_apply y)
  let s : Set Z := Subtype.val ⁻¹' (q '' C)
  let t : Set Z := Subtype.val ⁻¹' W
  have hs : IsClosed s := ((isCompact_closedBall (0 : V) (3/2)).image hq).isClosed.preimage
    continuous_subtype_val
  have ht : IsClosed t := (hqo _ isOpen_ball).isClosed_compl.preimage continuous_subtype_val
  have hcover : s ∪ t = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ q '' ball (0 : V) (3/2)
    · exact Or.inl ((image_mono ball_subset_closedBall) hx)
    · exact Or.inr hx
  let v : s → V := fun x => H.symm ⟨x.val.val,x.property⟩
  have hv : Continuous v := continuous_subtype_val.comp (H.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have hvq (x : s) : q (v x) = x.val.val := hH _
  have aB7 (x : s) : 1 ≤ ‖v x‖ := by
    by_contra hn
    exact x.val.property ⟨v x, mem_ball_zero_iff.mpr (lt_of_not_ge hn), hvq x⟩
  have aZy (x : s) : ‖v x‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (aB7 x))
  let w : s → V := fun x => ((3/2 : ℝ) / ‖v x‖) • v x
  have hw : Continuous w := (continuous_const.div (continuous_norm.comp hv) aZy).smul hv
  have dMr (x : s) : ‖w x‖ = 3/2 := by
    change ‖((3/2 : ℝ) / ‖v x‖) • v x‖ = 3/2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ (aZy x)
  have hwC (x : s) : w x ∈ C := mem_closedBall_zero_iff.mpr (dMr x).le
  have hwW (x : s) : q (w x) ∈ W := by
    rintro ⟨y,hy,hyq⟩
    have heq := hi (ball_subset_closedBall hy) (hwC x) hyq
    have hyn := mem_ball_zero_iff.mp hy
    rw [heq,dMr] at hyn
    exact (lt_irrefl _ hyn)
  let a : C(s,W) := ⟨fun x => ⟨q (w x),hwW x⟩, (hq.comp hw).subtype_mk _⟩
  let b : C(t,W) := ⟨fun x => ⟨x.val.val,x.property⟩, by fun_prop⟩
  have hagree (x : Z) (hxs : x ∈ s) (hxt : x ∈ t) :
      a ⟨x,hxs⟩ = b ⟨x,hxt⟩ := by
    let y : s := ⟨x,hxs⟩
    have hbound : ‖v y‖ ≤ 3/2 := mem_closedBall_zero_iff.mp (H.symm ⟨x,hxs⟩).property
    have nW : 3/2 ≤ ‖v y‖ := by
      by_contra hn
      exact hxt ⟨v y,mem_ball_zero_iff.mpr (lt_of_not_ge hn),hvq y⟩
    have hn : ‖v y‖ = 3/2 := le_antisymm hbound nW
    apply Subtype.ext
    change q (w y) = x.val
    have heq : w y = v y := by simp [w,hn]
    rw [heq]
    exact hvq y
  obtain ⟨r,_,hrt⟩ := afP.e1k s t hs ht hcover a b hagree
  refine ⟨r,?_⟩
  intro x hx
  exact congrArg Subtype.val (hrt ⟨x,hx⟩)
theorem aiV.aaH0
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι) :
    let q : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup := QuotientAddGroup.mk
    ∃ r : C({y // y ∉ q '' Metric.ball (0 : κ → ℝ) 1},
        {y // y ∉ q '' Metric.ball (0 : κ → ℝ) (3/2)}),
      ∀ x : {y // y ∉ q '' Metric.ball (0 : κ → ℝ) 1},
        (x : (κ → ℝ) ⧸ L.toAddSubgroup) ∉ q '' Metric.ball (0 : κ → ℝ) (3/2) →
        (r x : (κ → ℝ) ⧸ L.toAddSubgroup) = x := by
  exact aaHZ QuotientAddGroup.mk
    QuotientAddGroup.continuous_mk
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.isLocalHomeomorph.isOpenMap
    (b.dIf hpos)
theorem aiV.aaHE
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (a : sphere (0 : ι → ℝ) 1) :
    let E := closure (p7 ι κ L \ D)
    let q : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup := QuotientAddGroup.mk
    ∃ r : C(E, frontier E),
      (∀ x, (r x : lY ι κ L).1 = a) ∧
      (∀ x, (r x : lY ι κ L).2 ∉
        q '' Metric.ball (0 : κ → ℝ) (3/2)) ∧
      ∀ x : E, (x : lY ι κ L).1 = a →
        (x : lY ι κ L).2 ∉ q '' Metric.ball (0 : κ → ℝ) (3/2) →
        (r x : lY ι κ L) = x := by
  classical
  let R := p7 ι κ L
  let E := closure (R \ D)
  let q : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  obtain ⟨ρ,hρ⟩ := b.aaH0 (by omega)
  obtain ⟨hEO,_⟩ := b.qTE he hdim hi
  have hER : E ⊆ R := by
    intro x hx
    exact (hEO hx).1
  have r8 (x : E) : (x.val).2 ∉ q '' Metric.ball (0 : κ → ℝ) 1 := by
    rintro ⟨z,hz,hzx⟩
    apply (hEO x.property).2
    exact ⟨(x.val.1,z),⟨(hER x.property).1,hz⟩,Prod.ext rfl hzx⟩
  let π : C(E,{y // y ∉ q '' Metric.ball (0 : κ → ℝ) 1}) :=
    ⟨fun x => ⟨x.val.2,r8 x⟩,by fun_prop⟩
  let f : C(E,lY ι κ L) :=
    ⟨fun x => (a,(ρ (π x)).val),by fun_prop⟩
  have bBl (x : E) : f x ∈ frontier R := by
    change (a.val,_) ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
      (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup)))
    rw [frontier_prod_univ_eq,frontier_closedBall _ one_ne_zero]
    exact ⟨a.property,mem_univ _⟩
  have hfE (x : E) : f x ∈ E :=
    b.keD he hdim hi (bBl x) (ρ (π x)).property
  have f68 (x : E) : f x ∈ frontier E := by
    rw [isClosed_closure.frontier_eq]
    refine ⟨hfE x,?_⟩
    intro hx
    exact (bBl x).2 (interior_mono hER hx)
  refine ⟨⟨fun x => ⟨f x,f68 x⟩,f.continuous.subtype_mk _⟩,
    fun _ => rfl,fun x => (ρ (π x)).property,?_⟩
  intro x ha hx
  exact Prod.ext ha.symm (hρ (π x) hx)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Filter Geometry Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaJt
    {X α : Type*} [Qc X]
    {e : α → Qa X V3} {S : Set X}
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    (H : K.space ≃ₜ S) (p : P2 → X) (hH : ∀ z : K.space,(H z : X)=p z)
    (hp : e5 e p K.space)
    (Q : Qa X V3)
    (hQ : ∀ i,(e i).symm.trans Q∈jz V3)
    (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (hv : ell.contLinear v=1)
    (hlocal : ∀ y∈Q.source,y∈S ↔ ell (Q y)=0)
    {x : P2} (hx : x∈K.space) (hxQ : p x∈Q.source) : x∈interior K.space := by
  classical
  have hell : ell.toAffineMap.linear≠0 := by
    intro h
    have hval : ell.toAffineMap.linear v=1 := hv
    rw [h,LinearMap.zero_apply] at hval
    exact zero_ne_one hval
  obtain ⟨a,r,hra,har,haz⟩ :=
    ell.toAffineMap.ccX (F := P2) hell (by simp)
  obtain ⟨N,W,hN,hNK,hW,hxW,hWN,hNQ,aae⟩ :=
    hp.eBY K hK Q hQ ⟨x,hx⟩ hxQ
  have hxN : x∈N.space := hWN ⟨⟨x,hx⟩,hxW,rfl⟩
  have hpS (z : P2) (hz : z∈K.space) : p z∈S :=
    (hH ⟨z,hz⟩) ▸ (H ⟨z,hz⟩).property
  have hzero (z : P2) (hz : z∈N.space) : ell (Q (p z))=0 :=
    (hlocal _ (hNQ hz)).mp (hpS z (hNK hz))
  let f : P2 → P2 := r ∘ Q ∘ p
  have hf : fF f N.space := aae.postcomp r
  have hfi : InjOn f N.space := by
    intro z hz w hw hzw
    have aoW : Q (p z)=Q (p w) := by
      rw [←har (hzero z hz),←har (hzero w hw)]
      exact congrArg a hzw
    have a5m := Q.injOn (hNQ hz) (hNQ hw) aoW
    have aYL : H ⟨z,hNK hz⟩=H ⟨w,hNK hw⟩ := by
      apply Subtype.ext
      simpa only [hH] using a5m
    exact congrArg Subtype.val (H.injective aYL)
  have hHW := H.isOpenMap.image_mem_nhds (hW.mem_nhds hxW)
  obtain ⟨U,hU,hUS⟩ := (mem_nhds_subtype S (H ⟨x,hx⟩) (H '' W)).mp hHW
  obtain ⟨O,hOU,hO,xQ⟩ := mem_nhds_iff.mp hU
  let V : Set P2 := a ⁻¹' (Q '' (Q.source∩O))
  have hV : IsOpen V := (Q.isOpen_image_source_inter hO).preimage a.continuous
  have hxV : f x∈V := by
    change a (r (Q (p x)))∈Q '' (Q.source∩O)
    rw [har (hzero x hxN)]
    exact ⟨p x,⟨hxQ,by simpa only [hH] using xQ⟩,rfl⟩
  have asj : V⊆f '' N.space := by
    intro z hz
    obtain ⟨y,⟨hyQ,hyO⟩,hya⟩ := hz
    have hyS : y∈S := (hlocal y hyQ).mpr (by rw [hya]; exact haz z)
    obtain ⟨w,hwW,hwH⟩ := hUS
      (show (⟨y,hyS⟩ : S)∈Subtype.val ⁻¹' U from hOU hyO)
    refine ⟨w,hWN ⟨w,hwW,rfl⟩,?_⟩
    have hwy : p w=y := by
      rw [←hH w]
      exact congrArg Subtype.val hwH
    change r (Q (p w))=z
    rw [hwy,hya,hra]
  obtain ⟨F,hF,aos⟩ := hf.akI hfi
  have aIa : f x∈interior (f '' N.space) :=
    interior_mono asj (hV.interior_eq.symm ▸ hxV)
  have hxFN : (F ⟨x,hxN⟩ : P2)∈interior (f '' N.space) := by
    rw [aos]
    exact aIa
  exact interior_mono hNK ((hF.mem_interior_iff rfl ⟨x,hxN⟩).mp hxFN)
theorem oG.qTC
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {S E : Set X}
    (s : oG e S) (he : j3 e E)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2}
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space=S∩E)
    (kZ : ∀ z∈K.space,p z∈frontier E ↔ z∈B) :
    K.space\B⊆interior K.space := by
  intro x hx
  have ftA := hps.subset (mem_image_of_mem p hx.1)
  have aga : p x∈interior E := (mem_interior_iff_notMem_frontier ftA.2).mpr
    (fun h => hx.2 ((kZ x hx.1).mp h))
  obtain ⟨G,hxG,hG0,hGe,hGS⟩ := s.gQH he.compatible
    (fun y _ => he.cover y) ftA.1
  obtain ⟨T,hxT,_,_,hTG,_,hdis,hval,_⟩ :=
    G.eBu hxG hG0 (isOpen_interior (s := E)).isClosed_compl
      (by simpa only [mem_compl_iff,not_not] using aga)
  have hTe (i : α) : (e i).symm.trans T∈jz V3 := by
    apply (amL _).mpr
    have h := (hGe i).1.mono ((e i).symm.trans T).open_source
      (fun _ hz => ⟨hz.1,hTG hz.2⟩)
    exact h.congr (fun z _ => (hval ((e i).symm z)).symm)
  have bO7 (y : X) (hy : y∈T.source) : y∈interior E := by
    by_contra hn
    exact disjoint_left.mp hdis hy hn
  let _ : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let H : K.space ≃ₜ ↥(S∩E) :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn p K.space hpi)
      (hp.continuousOn.domRestrict.subtype_mk _)).trans (Homeomorph.setCongr hps)
  apply aaJt K hK H p (fun _ => rfl) hp T hTe
    (ContinuousLinearMap.proj 0).toContinuousAffineMap (Pi.single 0 1) (by simp) ?_ hx.1 hxT
  intro y hy
  change (y∈S ∧ y∈E) ↔ T y 0=0
  rw [and_iff_left (interior_subset (bO7 y hy)),hval]
  exact hGS y (hTG hy)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private noncomputable def aaFh (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    V3 ≃L[ℝ] C3 :=
  ({ toFun := fun z => ((ε * z 0, z 2), z 1)
     invFun := fun z => ![ε * z.1.1, z.2, z.1.2]
     left_inv := by
       intro z
       rcases hε with rfl | rfl <;> funext i <;> fin_cases i <;> simp
     right_inv := by
       intro z
       rcases hε with rfl | rfl <;> ext <;> simp
     map_add' := by intro z w; ext <;> simp [mul_add]
     map_smul' := by intro a z; ext <;> simp [mul_left_comm] } : V3 ≃ₗ[ℝ] C3).toContinuousLinearEquiv
theorem j3.qSC
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {A B : Set X}
    (ha : j3 e A) (hb : j3 e B)
    (mD : ∀ x ∈ frontier A ∩ frontier B, ∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i, (e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source, y ∈ frontier A ↔ H y 0 = 0) ∧
      ∀ y ∈ H.source, y ∈ frontier B ↔ H y 1 = 0) :
    j3 e (A ∩ B) := by
  refine ⟨ha.cover, ha.compatible, ha.closed.inter hb.closed, ?_⟩
  intro x hx
  have ee3 : x ∈ A ∩ B := (ha.closed.inter hb.closed).frontier_subset hx
  by_cases hxa : x ∈ frontier A
  · by_cases hxb : x ∈ frontier B
    · obtain ⟨H, hxH, hHz, hHe, hHA, hHB⟩ := mD x ⟨hxa, hxb⟩
      obtain ⟨T, hxT, hTz, hcv, hTH, _, _, hval, _⟩ :=
        H.eBu hxH hHz isClosed_empty (notMem_empty x)
      have hTe (i : ι) : (e i).symm.trans T ∈ jz V3 := by
        apply (amL _).mpr
        exact ((hHe i).1.mono ((e i).symm.trans T).open_source
          (fun _ hz => ⟨hz.1, hTH hz.2⟩)).congr (fun z _ => (hval ((e i).symm z)).symm)
      have hTA (y : X) (hy : y ∈ T.source) : y ∈ frontier A ↔ T y 0 = 0 := by
        rw [hval]
        exact hHA y (hTH hy)
      have hTB (y : X) (hy : y ∈ T.source) : y ∈ frontier B ↔ T y 1 = 0 := by
        rw [hval]
        exact hHB y (hTH hy)
      have egD := dXw ha.closed ha.aJn
        hxa T hxT (ContinuousLinearMap.proj 0) hcv hTA
      have dbr := dXw hb.closed hb.aJn
        hxb T hxT (ContinuousLinearMap.proj 1) hcv hTB
      obtain ⟨ε, hε, hA⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          ∀ y ∈ T.source, y ∈ A ↔ 0 ≤ ε * T y 0 := by
        rcases egD with hp | hn
        · exact ⟨1, Or.inl rfl, fun y hy => by simpa using hp y hy⟩
        · exact ⟨-1, Or.inr rfl, fun y hy => by simpa using hn y hy⟩
      obtain ⟨η, hη, hB⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
          ∀ y ∈ T.source, y ∈ B ↔ 0 ≤ η * T y 1 := by
        rcases dbr with hp | hn
        · exact ⟨1, Or.inl rfl, fun y hy => by simpa using hp y hy⟩
        · exact ⟨-1, Or.inr rfl, fun y hy => by simpa using hn y hy⟩
      let c := aaFh ε hε
      let C := T.trans c.toHomeomorph.toOpenPartialHomeomorph
      have hC (i : ι) : k7 ((e i).symm.trans C)
          ((e i).symm.trans C).source := by
        have hc : k7 c.toHomeomorph.toOpenPartialHomeomorph
            c.toHomeomorph.toOpenPartialHomeomorph.source :=
          adV c.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ
        have hh : k7
            (((e i).symm.trans T).trans c.toHomeomorph.toOpenPartialHomeomorph)
            (((e i).symm.trans T).trans c.toHomeomorph.toOpenPartialHomeomorph).source :=
          hc.comp (hTe i).1
        simpa only [C, OpenPartialHomeomorph.trans_assoc] using hh
      apply iOF e C ⟨hxT, mem_univ _⟩
        (show C x = 0 by change c (T x) = 0; rw [hTz, map_zero]) hC η hη (Or.inr ?_)
      intro y hy
      exact and_congr (hA y hy.1) (hB y hy.1)
    · have f63 : x ∈ interior B := (mem_interior_iff_notMem_frontier ee3.2).mpr hxb
      obtain ⟨ell, v, H, hv, hxH, hzero, hHe, kF⟩ := ha.halfspace x hxa
      let T := H.restrOpen (interior B) isOpen_interior
      refine ⟨ell, v, T, hv, ⟨hxH, f63⟩, hzero, ?_, ?_⟩
      · intro i
        exact (e i).blG H (hHe i) isOpen_interior
      · intro y hy
        exact (and_iff_left (interior_subset hy.2)).trans (kF y hy.1)
  · have eBC : x ∈ interior A := (mem_interior_iff_notMem_frontier ee3.1).mpr hxa
    have hxb : x ∈ frontier B := by
      by_contra hn
      have f63 : x ∈ interior B := (mem_interior_iff_notMem_frontier ee3.2).mpr hn
      exact hx.2 (by rw [interior_inter]; exact ⟨eBC, f63⟩)
    obtain ⟨ell, v, H, hv, hxH, hzero, hHe, kF⟩ := hb.halfspace x hxb
    let T := H.restrOpen (interior A) isOpen_interior
    refine ⟨ell, v, T, hv, ⟨hxH, eBC⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG H (hHe i) isOpen_interior
    · intro y hy
      exact (and_iff_right (interior_subset hy.2)).trans (kF y hy.1)
theorem aaFi
    {F G X : Type*} [Qd F] [Qg ℝ F]
    [Qd G] [Qg ℝ G] [Qc X]
    {d q : Set F} (hd : c8 G d q)
    {f : F → X} (hf : ContinuousOn f d) {Q : Set X} (hQ : IsClosed Q)
    (hreg : closure (interior Q) = Q)
    (kO : Disjoint (f '' (d \ q)) (frontier Q)) :
    (f '' d ⊆ Q ∧ f '' (d \ q) ⊆ interior Q) ∨
      (f '' d ⊆ (interior Q)ᶜ ∧ f '' (d \ q) ⊆ interior (interior Q)ᶜ) := by
  have hconn := hd.bnp.isPreconnected.image f (hf.mono sdiff_subset)
  have hcl : f '' d ⊆ closure (f '' (d \ q)) := by
    have hh : ContinuousOn f (closure (d \ q)) := hd.closure_sdiff.symm ▸ hf
    simpa only [hd.closure_sdiff] using hh.image_closure
  have hav : Disjoint (frontier Qᶜ) (f '' (d \ q)) := by
    rw [frontier_compl]
    exact kO.symm
  rcases hconn.e0n hQ.isOpen_compl hav with hout | hin
  · right
    have hext : f '' (d \ q) ⊆ interior (interior Q)ᶜ := by
      rw [interior_compl, hreg]
      exact hout
    exact ⟨hcl.trans (closure_minimal (hext.trans interior_subset) isOpen_interior.isClosed_compl), hext⟩
  · left
    have hint : f '' (d \ q) ⊆ interior Q := by
      simpa only [← interior_eq_compl_closure_compl] using hin
    exact ⟨hcl.trans (closure_minimal (hint.trans interior_subset) hQ), hint⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aaHN
    {X α : Type*} [Qc X]
    {e : α → Qa X V3} {R S F : Set X}
    (he : j3 e R) (hSR : S ⊆ interior R)
    (Q : Qa X V3)
    (hQ : ∀ i,(e i).symm.trans Q ∈ jz V3)
    (hCQ : S ∩ F ⊆ Q.source)
    (mD : ∀ x ∈ S ∩ F,∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ F ↔ H y 0 = 0) :
    ∀ w ∈ Q '' (S ∩ F),∀ O : Set V3,IsOpen O → w ∈ O →
      ∃ C : Qa V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source,Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ y ∈ C.source,Q.symm y ∈ S ↔ (C y).2 = 0) ∧
        ∀ y ∈ C.source,Q.symm y ∈ F ↔ (C y).1.1 = 0 := by
  rintro w ⟨x,hx,rfl⟩ O hO xQ
  obtain ⟨H,hxH,hH0,hHe,hHS,hHF⟩ := mD x hx
  let A := Q.symm.trans H
  have hA : A ∈ jz V3 :=
    e1u e he.cover he.compatible Q H hQ hHe
  let U := O ∩ (Q.target ∩ Q.symm ⁻¹' interior R)
  have hU : IsOpen U := hO.inter (Q.symm.isOpen_inter_preimage isOpen_interior)
  let B := A.restrOpen U hU
  have hB : k7 B B.source :=
    hA.1.mono B.open_source inter_subset_left
  let C := B.trans cLQ.symm.toHomeomorph.toOpenPartialHomeomorph
  have hC : k7 C C.source :=
    (adV cLQ.symm.toContinuousAffineMap
      isOpen_univ).comp hB
  have hxQ := hCQ hx
  have hxC : Q x ∈ C.source := by
    refine ⟨⟨⟨Q.map_source hxQ,?_⟩,xQ,Q.map_source hxQ,?_⟩,mem_univ _⟩
    · change Q.symm (Q x) ∈ H.source
      rw [Q.left_inv hxQ]
      exact hxH
    · simpa only [mem_preimage,Q.left_inv hxQ] using hSR hx.1
  refine ⟨C,hxC,fun y hy => ⟨hy.1.2.1,hy.1.2.2.1⟩,
    fun y hy => hy.1.2.2.2,?_,hC,C.ftI hC,?_,?_⟩
  · change cLQ.symm (H (Q.symm (Q x))) = 0
    rw [Q.left_inv hxQ,hH0]
    rfl
  · intro y hy
    exact hHS (Q.symm y) hy.1.1.2
  · intro y hy
    exact hHF (Q.symm y) hy.1.1.2
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private def qTw (positive : Bool) : V3 ≃L[ℝ] C3 where
  toFun z := ((z 0,z 2),if positive then z 1 else -z 1)
  invFun z := ![z.1.1,if positive then z.2 else -z.2,z.1.2]
  left_inv z := by ext i; fin_cases i <;> cases positive <;> simp
  right_inv z := by cases positive <;> ext <;> simp
  map_add' z w := by cases positive <;> ext <;> simp [add_comm]
  map_smul' c z := by cases positive <;> ext <;> simp
  continuous_toFun := by cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  continuous_invFun := by cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
theorem aaDF
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {W S F : Set X}
    (hW : j3 e W) (cW : frontier W = S)
    {x : X} (hxS : x ∈ S)
    (H : Qa X V3) (hxH : x ∈ H.source) (hHx : H x = 0)
    (hHe : ∀ i,(e i).symm.trans H ∈ jz V3)
    (hHS : ∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0)
    (hHF : ∀ y ∈ H.source,y ∈ F ↔ H y 0 = 0) :
    ∃ (B : Qa X V3) (L : V3 ≃L[ℝ] C3),
      x ∈ B.source ∧ B x = 0 ∧ B.source ⊆ H.source ∧
      (∀ i,(e i).symm.trans B ∈ jz V3) ∧
      (∀ z ∈ B.target,B.symm z ∈ W ↔ 0 ≤ (L z).2) ∧
      (∀ z ∈ B.target,B.symm z ∈ S ↔ (L z).2 = 0) ∧
      ∀ z ∈ B.target,B.symm z ∈ F ↔ (L z).1.1 = 0 := by
  obtain ⟨B,hxB,hBx,hcv,hBH,_,_,hval,_⟩ :=
    H.eBu hxH hHx isClosed_empty (notMem_empty x)
  have hBe (i : ι) : (e i).symm.trans B ∈ jz V3 := by
    apply (amL _).mpr
    have h := (hHe i).1.mono ((e i).symm.trans B).open_source
      (fun _ hz => ⟨hz.1,hBH hz.2⟩)
    exact h.congr (fun z _ => (hval ((e i).symm z)).symm)
  have hBS (y : X) (hy : y ∈ B.source) : y ∈ S ↔ B y 1 = 0 := by
    rw [hval]
    exact hHS y (hBH hy)
  have hBF (y : X) (hy : y ∈ B.source) : y ∈ F ↔ B y 0 = 0 := by
    rw [hval]
    exact hHF y (hBH hy)
  have a6D (y : X) (hy : y ∈ B.source) : y ∈ frontier W ↔ B y 1 = 0 := by
    rw [cW]
    exact hBS y hy
  rcases dXw hW.closed hW.aJn
    (cW.symm ▸ hxS) B hxB (ContinuousLinearMap.proj 1) hcv a6D with hpos | hneg
  · refine ⟨B,qTw true,hxB,hBx,hBH,hBe,?_,?_,?_⟩
    · intro z hz
      change B.symm z ∈ W ↔ 0 ≤ z 1
      simpa only [ContinuousLinearMap.proj_apply,B.right_inv hz] using hpos (B.symm z) (B.map_target hz)
    · intro z hz
      change B.symm z ∈ S ↔ z 1 = 0
      simpa only [B.right_inv hz] using hBS (B.symm z) (B.map_target hz)
    · intro z hz
      change B.symm z ∈ F ↔ z 0 = 0
      simpa only [B.right_inv hz] using hBF (B.symm z) (B.map_target hz)
  · refine ⟨B,qTw false,hxB,hBx,hBH,hBe,?_,?_,?_⟩
    · intro z hz
      change B.symm z ∈ W ↔ 0 ≤ -z 1
      simpa only [ContinuousLinearMap.proj_apply,B.right_inv hz,neg_nonneg] using hneg (B.symm z) (B.map_target hz)
    · intro z hz
      change B.symm z ∈ S ↔ -z 1 = 0
      simpa only [B.right_inv hz,neg_eq_zero] using hBS (B.symm z) (B.map_target hz)
    · intro z hz
      change B.symm z ∈ F ↔ z 0 = 0
      simpa only [B.right_inv hz] using hBF (B.symm z) (B.map_target hz)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem oG.aaFp
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {E S : Set X}
    (s : oG e S) (he : j3 e E)
    (K0 B0 : SimplicialComplex ℝ P2) (hK0 : K0.faces.Finite) (dty : B0 ≤ K0)
    (p : P2 → X) (hp : e5 e p K0.space) (hpi : InjOn p K0.space)
    (hps : p '' K0.space = S ∩ E)
    (hpb : p '' B0.space = S ∩ frontier E)
    (kZ : ∀ z ∈ K0.space, p z ∈ frontier E ↔ z ∈ B0.space)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i, (e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0) :
    ∃ K B : SimplicialComplex ℝ P2,
      K.faces.Finite ∧ K.aqi K0 ∧ B ≤ K ∧ B.space = B0.space ∧
      e5 e p K.space ∧ InjOn p K.space ∧
      p '' K.space = S ∩ E ∧ p '' B.space = S ∩ frontier E ∧
      (∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B.space) ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
      (∀ t ∈ B.faces, t.card ≤ 2) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset P2 | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
      asa B.space := by
  classical
  let : CompactSpace K0.space := isCompact_iff_compactSpace.mp (K0.adC hK0)
  let H : K0.space ≃ₜ ↥(S ∩ E) :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn p K0.space hpi)
      (hp.continuousOn.domRestrict.subtype_mk _)).trans (Homeomorph.setCongr hps)
  have hH (z : K0.space) : (H z : X) = p z := rfl
  have hlocal := s.qSH he mD
  have a3J (z : P2) (hz : z ∈ K0.space) : p z ∈ S ∩ frontier E ↔ z ∈ B0.space := by
    have hzS := (hps.subset ⟨z,hz,rfl⟩).1
    exact (and_iff_right hzS).trans (kZ z hz)
  obtain ⟨K,B,hK,asp,hBK,hBs,kL,hpure,aKZ,abz,am5⟩ :=
    qSI e K0 B0 hK0 (hK0.subset dty)
      (SimplicialComplex.zV dty) H p hH hp a3J hlocal
  refine ⟨K,B,hK,asp,hBK,hBs,asp.aaN.symm ▸ hp,
    asp.aaN.symm ▸ hpi,by rwa [asp.aaN],by rwa [hBs],?_,
    kL,hpure,?_,aKZ,abz,am5⟩
  · intro z hz
    rw [hBs]
    exact kZ z (asp.aaN.subset hz)
  · intro t ht
    exact am5.dIe.aaFq
      (B.indep ht) (B.convexHull_subset_space ht)
open Classical in
theorem oG.aaFr
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R E S : Set X}
    (s : oG e S) (hR : Qf R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hE : Qf E) (heE : j3 e E)
    (hne : E.Nonempty)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i, (e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0) :
    S ⊆ E ∨
      ∃ (K B : SimplicialComplex ℝ P2) (p : P2 → X),
        K.faces.Finite ∧ B ≤ K ∧
        e5 e p K.space ∧ InjOn p K.space ∧
        p '' K.space = S ∩ E ∧ p '' B.space = S ∩ frontier E ∧
        (∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B.space) ∧
        (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
        (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
        (∀ t ∈ B.faces, t.card ≤ 2) ∧
        (∀ t ∈ K.faces, t.card = 2 →
          {q : Finset P2 | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
            if t ∈ B.faces then 1 else 2) ∧
        (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
        asa B.space := by
  rcases s.aaEQ hR he hSR hE heE hne with hsub | oq
  · exact Or.inl hsub
  · obtain ⟨K0,B0,p,hK0,hB0,_,hp,hpi,hps,hpb,kZ⟩ := oq
    obtain ⟨K,B,hK,_,hBK,_,hp',eZ8,kew,f65,a3J,kL,hpure,erQ,hcount,ace,am5⟩ :=
      s.aaFp heE K0 B0 hK0 hB0 p hp hpi hps hpb kZ mD
    exact Or.inr ⟨K,B,p,hK,hBK,hp',eZ8,kew,f65,a3J,kL,hpure,
      erQ,hcount,ace,am5⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaRb
    {E : Type u} {X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → OpenPartialHomeomorph X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4) :
    ∃ γ : Type u, Finite γ ∧ ∃ C : γ → SimplicialComplex ℝ E,
      (∀ c, (C c).faces.Finite ∧ IsConnected (C c).space ∧
        (C c).space ⊆ convexHull ℝ (t : Set E)) ∧
      Pairwise (fun c d => Disjoint (C c).space (C d).space) ∧
      (⋃ c, (C c).space) = convexHull ℝ (t : Set E) ∩ g ⁻¹' (⋃ i, S i) ∧
      let F := intrinsicFrontier ℝ (convexHull ℝ (t : Set E))
      let disk := fun c => c8 (ℝ × ℝ) (C c).space ((C c).space ∩ F)
      ∀ c, ¬ disk c → ((C c).space ∩ F).Nonempty →
        ∃ (n : ℕ) (P : Polygon E (n + 3)) (d : Set E),
          Function.Injective P ∧ P.vH ∧
          c8 (ℝ × ℝ) d (P.boundary ℝ) ∧
          d ⊆ convexHull ℝ (t : Set E) ∧ d ∩ F = P.boundary ℝ ∧
          d ∩ g ⁻¹' (⋃ i, S i) = P.boundary ℝ ∧
          (∃ c', ¬ disk c' ∧ P.boundary ℝ ⊆ (C c').space) ∧
          ∃ ρ : Type u, Finite ρ ∧ ∃ (m : ρ → ℕ) (L : ∀ j, Polygon E (m j + 3)) (j : ρ),
            (∀ k, Function.Injective (L k) ∧ (L k).vH ∧
              (L k).boundary ℝ ⊆ F) ∧
            Pairwise (fun k l => Disjoint (g '' (L k).boundary ℝ) (g '' (L l).boundary ℝ)) ∧
            (⋃ k, g '' (L k).boundary ℝ) = (⋃ i, S i) ∩ g '' F ∧
            P.boundary ℝ = (L j).boundary ℝ := by
  classical
  let F := intrinsicFrontier ℝ (convexHull ℝ (t : Set E))
  have hFT : F ⊆ convexHull ℝ (t : Set E) :=
    intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hFK := hFT.trans (K.convexHull_subset_space ht)
  obtain ⟨γ,hγ,C,hC,bgc,btb,β,hβ,B,R,hcard,hB,hR,dfV,hinter,_⟩ :=
    aaRc he K hK g hg hgi S sS hS hdis ht ht4
  let : Finite γ := hγ
  let : Finite β := hβ
  let disk := fun c => c8 (ℝ × ℝ) (C c).space ((C c).space ∩ F)
  let good := {c : γ // disk c}
  let bad := {c : γ // ¬ disk c}
  let cuts := ⋃ c : good, (C c).space
  obtain ⟨δ,hδ,n,P,hP,aLv,aaRd,aar⟩ :=
    qWD K hK g hgi Q A hmap hA
      kO arx ht ht4
  let : Finite δ := hδ
  have oL : (⋃ j, (P j).boundary ℝ) = F ∩ ⋃ c, (C c).space := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have hxF := (hP j).2.2 hj
      have hxS := (aar.subset (mem_iUnion.mpr ⟨j,mem_image_of_mem g hj⟩)).1
      exact ⟨hxF,btb.symm.subset ⟨hFT hxF,hxS⟩⟩
    · rintro x ⟨hxF,hxC⟩
      obtain ⟨j,y,hy,hyx⟩ := mem_iUnion.mp (aar.symm.subset
        ⟨(btb.subset hxC).2,mem_image_of_mem g hxF⟩)
      have heq := hgi (hFK ((hP j).2.2 hy)) (hFK hxF) hyx
      exact mem_iUnion.mpr ⟨j,heq ▸ hy⟩
  have bUU (j : δ) : IsConnected ((P j).boundary ℝ) := by
    obtain ⟨H⟩ := (P j).blL (hP j).2.1 (hP j).1
    exact isConnected_iff_connectedSpace.mpr (H.connectedSpace_iff.mpr inferInstance)
  have aFO (j : δ) : (P j).boundary ℝ ⊆ ⋃ c, (C c).space :=
    (subset_iUnion _ j).trans (oL.subset.trans inter_subset_right)
  choose piece aqP _ using fun j =>
    (bUU j).cDW (fun c => (C c).space)
      (fun c => ((C c).adC (hC c).1).isClosed) bgc (aFO j)
  let J := {j : δ // ¬ disk (piece j)}
  have aaRe : (⋃ j : J, (P j).boundary ℝ) = F ∩ ⋃ c : bad, (C c).space := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨(hP j).2.2 hj,mem_iUnion.mpr ⟨⟨piece j,j.property⟩,aqP j hj⟩⟩
    · rintro x ⟨hxF,hxC⟩
      obtain ⟨c,hxc⟩ := mem_iUnion.mp hxC
      obtain ⟨j,hxj⟩ := mem_iUnion.mp (oL.symm.subset
        ⟨hxF,mem_iUnion.mpr ⟨c,hxc⟩⟩)
      have hjc : piece j = c := by
        by_contra hn
        exact disjoint_left.mp (bgc hn) (aqP j hxj) hxc
      exact mem_iUnion.mpr ⟨⟨j,hjc ▸ c.property⟩,hxj⟩
  have aaRf (c : bad) : Disjoint (C c).space cuts := by
    apply disjoint_left.mpr
    intro x hxc hxt
    obtain ⟨d,hxd⟩ := mem_iUnion.mp hxt
    have hcd : (c : γ) ≠ d := fun heq => c.property (heq.symm ▸ d.property)
    exact disjoint_left.mp (bgc hcd) hxc hxd
  have hall : cuts ∪ (⋃ c : bad, (C c).space) = ⋃ c, (C c).space := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · obtain ⟨c,hc⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨c,hc⟩
      · obtain ⟨c,hc⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨c,hc⟩
    · intro x hx
      obtain ⟨c,hc⟩ := mem_iUnion.mp hx
      by_cases hd : disk c
      · exact Or.inl (mem_iUnion.mpr ⟨⟨c,hd⟩,hc⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨c,hd⟩,hc⟩)
  refine ⟨γ,hγ,C,hC,bgc,btb,?_⟩
  dsimp only
  intro c hc hne
  obtain ⟨x,hxc,hxF⟩ := hne
  obtain ⟨j,d,hd,hdT,hdF,hdC⟩ := aaQY B R hB hR dfV hinter
    (fun c : bad => C c) (fun c => (hC c).1) (fun c => (hC c).2.1)
    (fun c => (hC c).2.2) (fun c d hcd => bgc (fun heq => hcd (Subtype.ext heq)))
    aaRf (fun j : J => n j) (fun j : J => P j) (fun j => (hP j).2.1)
    (fun j => (hP j).1) (fun i j hij => aLv (fun heq => hij (Subtype.ext heq)))
    aaRe ⟨x,hxF,mem_iUnion.mpr ⟨⟨c,hc⟩,hxc⟩⟩
  have hds : d ∩ g ⁻¹' (⋃ i, S i) = (P j).boundary ℝ := by
    rw [hall,btb] at hdC
    rw [←hdC]
    ext x
    exact ⟨fun hx => ⟨hx.1,hdT hx.1,hx.2⟩,fun hx => ⟨hx.1,hx.2.2⟩⟩
  exact ⟨n j,P j,d,(hP j).1,(hP j).2.1,hd,hdT,hdF,hds,
    ⟨piece j,j.property,aqP j⟩,δ,hδ,n,P,j,hP,aaRd,aar,rfl⟩
end PoincareMT.aY
end
section
attribute [local instance] PoincareMT.aY.aeQ.axw.qXC PoincareMT.aY.aeQ.axw.qXF
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem mMN
    {E : Type*} [DecidableEq E] {a s t : Finset E}
    (has : a ⊆ s) (hst : s ⊆ t) (ha : a.card = 2) (hs : s.card = 3) (ht : t.card = 4) :
    ∃! u : Finset E, u ⊆ t ∧ u.card = 3 ∧ a ⊆ u ∧ u ≠ s := by
  obtain ⟨v,w,hvw,hav,haw,hvt,hwt,hv,hw,hall⟩ :=
    qWM (has.trans hst) ha ht
  rcases (hall s hst hs).mp has with rfl | rfl
  · refine ⟨w,⟨hwt,hw,haw,hvw.symm⟩,?_⟩
    intro u hu
    exact ((hall u hu.1 hu.2.1).mp hu.2.2.1).resolve_left hu.2.2.2
  · refine ⟨v,⟨hvt,hv,hav,hvw⟩,?_⟩
    intro u hu
    exact ((hall u hu.1 hu.2.1).mp hu.2.2.1).resolve_right hu.2.2.2
abbrev ax2 {E : Type*} [Qd E] [Qg ℝ E]
    (K : SimplicialComplex ℝ E) (t : Finset E) := {s : K.acf 3 // s.1 ⊆ t}
theorem qXK
    {E X : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    {B : Set E} (hB : IsClosed B)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional)
    (f : ax2 K t) (k : (D f).aP7) (b : Bool)
    (hk : (D f).carrier k ⊆ B) :
    ∃ (u : ax2 K t) (l : (D u).aP7) (c : Bool),
      u ≠ f ∧ (D u).carrier l ⊆ B ∧
      ({(D f).edge k b 0,(D f).edge k b 1} : Finset E) =
        {(D u).edge l c 0,(D u).edge l c 1} ∧
      (D f).side k b = (D u).side l c ∧
      (D f).ci1 k b = (D u).ci1 l c := by
  classical
  obtain ⟨hei,heK,hes,he2,hlo,hhi,hlt,o8,hleft,hright⟩ := (D f).cc3 k b
  obtain ⟨u,⟨hut,hu3,heu,huf⟩,_⟩ :=
    mMN hes f.2 he2 f.1.2.2 ht4
  have huK : u ∈ K.faces := K.down_closed ht hut (Finset.card_pos.mp (by omega))
  let uf : ax2 K t := ⟨⟨u,huK,hu3⟩,hut⟩
  obtain ⟨x,hx⟩ := (D f).qXR k b
  have hxB : x ∈ B := hk ((D f).cVD k b
    ((D f).cMb k b hx))
  have hxS : g x ∉ S := ((D f).e1T hgi f.1.2.1 k b).symm.subset hx |>.2
  have biI : x ∈ convexHull ℝ
      (({(D f).edge k b 0,(D f).edge k b 1} : Finset E) : Set E) := by
    obtain ⟨z,hz,rfl⟩ := hx
    have h := (iPX ((D f).edge k b)).subset
      (mem_image_of_mem ((D f).edge k b)
        (show z ∈ Icc (0 : ℝ) 1 from ⟨hlo.1.le.trans hz.1.le,hz.2.le.trans hhi.2.le⟩))
    simpa only [Finset.coe_insert,Finset.coe_singleton] using h
  have ag8 : x ∈ intrinsicFrontier ℝ (convexHull ℝ (u : Set E)) := by
    apply (K.indep huK).bGV ?_ biI
    exact Finset.ssubset_iff_subset_ne.mpr ⟨heu,fun he => by
      have hc := congrArg Finset.card he
      rw [he2,hu3] at hc
      omega⟩
  have aGG : x ∈ convexHull ℝ (u : Set E) := convexHull_mono heu biI
  have hxU : x ∈ convexHull ℝ (u : Set E) \ ⋃ i, (D uf).arc i :=
    ⟨aGG,fun hxT => hxS (((D uf).cLS.subset (mem_image_of_mem g hxT)).1)⟩
  obtain ⟨⟨l,c⟩,⟨hxc,kH,hopen⟩,_⟩ :=
    (D f).aaT3 (D uf) hgi f.1.2.1 huK k b
      hx hxU ag8 (l7 uf ⟨x,hxU⟩ hxB)
  have hxM : x ∈ (D uf).carrier l \ ⋃ i, (D uf).arc i :=
    ⟨(D uf).cVD l c ((D uf).cMb l c hxc),hxU.2⟩
  have hsub : (convexHull ℝ (u : Set E) \ ⋃ i, (D uf).arc i : Set E) ⊆
      convexHull ℝ (t : Set E) \ g ⁻¹' S := by
    intro y hy
    refine ⟨convexHull_mono hut hy.1,?_⟩
    intro hyS
    exact hy.2 ((c40 K g hgi huK (D uf).dXU
      (D uf).cLS hy.1).mpr hyS)
  have coV : (D uf).carrier l ⊆ B := by
    rw [←((D uf).eCt l x hxM).2]
    apply closure_minimal ?_ hB
    exact (connectedComponentIn_mono x hsub).trans
      ((hcomp x ⟨hxB,hxS⟩).subset.trans sdiff_subset)
  obtain ⟨u6,_,_⟩ := (D f).iPZ (D uf) hgi
    f.1.2.1 huK k b l c ⟨x,hx,hxc⟩
  refine ⟨uf,l,c,?_,coV,u6,kH,hopen⟩
  intro he
  exact huf (congrArg (fun z : ax2 K t => z.1.1) he)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
theorem aaTB
    {E ι : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] {S Q : Set E}
    (hS : c8 V3 S Q) (D q : ι → Set E)
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (q i))
    (hsub : ∀ i, D i ⊆ S) (lW : ∀ i, D i ∩ Q = q i)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (s : Finset ι) :
    ∃ κ : Type, Finite κ ∧ ∃ B R : κ → Set E,
      Nat.card κ = s.card + 1 ∧
      (∀ k, c8 V3 (B k) (R k)) ∧
      (∀ k, R k = B k ∩ (Q ∪ ⋃ i ∈ s, D i)) ∧
      (⋃ k, B k) = S ∧
      Pairwise (fun k l => B k ∩ B l ⊆ ⋃ i ∈ s, D i) ∧
      ∀ i ∈ s, eCu B (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => S,fun _ => Q,by simp,fun _ => hS,?_,?_,?_,?_⟩
    · intro _
      simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty,union_empty]
      exact (inter_eq_right.mpr hS.1).symm
    · exact iUnion_const S
    · intro k l hkl
      exact (hkl (Subsingleton.elim _ _)).elim
    · simp
  | @insert i s his ih =>
    obtain ⟨κ,hκ,B,R,hcard,hB,hR,hcover,hinter,cwI⟩ := ih
    let : Finite κ := hκ
    have hWT : Disjoint (D i) (⋃ j ∈ s, D j) := by
      apply disjoint_left.mpr
      intro x hxi hx
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
      have hij : i ≠ j := fun he => his (he.symm ▸ hj)
      exact disjoint_left.mp (hdis hij) hxi hxj
    obtain ⟨κ',hκ',B',R',hcard',hB',hR',asK,bSM,hnew,alI⟩ :=
      aaTC B R hB hR hcover hinter
        (hD i) (hsub i) (lW i) hWT
    have ahw : (⋃ j ∈ insert i s, D j) = (⋃ j ∈ s, D j) ∪ D i := by
      simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left]
      exact union_comm _ _
    refine ⟨κ',hκ',B',R',?_,hB',?_,asK,?_,?_⟩
    · rw [hcard',hcard,Finset.card_insert_of_notMem his]
    · intro k
      simpa only [ahw] using hR' k
    · simpa only [ahw] using bSM
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hnew
      · exact alI (D j) (hD j).isConnected
          (hdis (fun he => his (he ▸ hj))) (cwI j hj)
theorem aaTD
    {E ι : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] {S Q : Set E}
    (hS : c8 V3 S Q) (D q : ι → Set E)
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (q i))
    (hsub : ∀ i, D i ⊆ S) (lW : ∀ i, D i ∩ Q = q i)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ κ : Type, Finite κ ∧ ∃ B R : κ → Set E,
      Nat.card κ = Nat.card ι + 1 ∧
      (∀ k, c8 V3 (B k) (R k)) ∧
      (∀ k, R k = B k ∩ (Q ∪ ⋃ i, D i)) ∧
      (⋃ k, B k) = S ∧
      Pairwise (fun k l => B k ∩ B l ⊆ ⋃ i, D i) ∧
      (∀ i, eCu B (D i)) ∧
      (∀ k x, x ∈ B k \ ⋃ i, D i →
        connectedComponentIn (S \ ⋃ i, D i) x = B k \ ⋃ i, D i) ∧
      (∀ k, closure (B k \ ⋃ i, D i) = B k) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨κ,hκ,B,R,hcard,hB,hR,hcover,hinter,cwI⟩ :=
    aaTB hS D q hD hsub lW hdis Finset.univ
  let : Finite κ := hκ
  simp only [Finset.mem_univ,iUnion_true,Finset.card_univ] at hcard hR hinter cwI
  obtain ⟨_,hcomp,hclosure⟩ := qWj B R hB hR hcover hinter
  exact ⟨κ,hκ,B,R,by simpa only [Nat.card_eq_fintype_card] using hcard,
    hB,hR,hcover,hinter,(fun i => cwI i trivial),hcomp,hclosure⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acyv
    {X Z ι : Type*} [Qc X] [T2Space X] [Qc Z]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (period : Circle ≃ₜ Q) {R : Set X} (he : j3 e R)
    (f₀ : P2 → X) (hf : e5 e f₀ Ann)
    (hin : MapsTo f₀ Ann R)
    (kZ : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (projection : C(R, Z)) (rim : C(Q, Z)) (anv : ¬ rim.Nullhomotopic)
    (lW : ∀ u : Q,
      projection ⟨f₀ (ab3 false (period.symm u)),
        hin (ab3 false (period.symm u)).property⟩ = rim u)
    (M : asJ f₀ Ann)
    (hinterior : MapsTo f₀ (aac f₀ Ann) (interior R))
    (mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → f₀ x = f₀ y →
      Nonempty (arZ e f₀ Ann R x y)) :
    ∃ (g : P2 → X) (q : Bool → Circle ≃ₜ Circle),
      e5 e g Ann ∧ IsEmbedding (fun x : Ann ↦ g x) ∧
      MapsTo g Ann R ∧
      (∀ x ∈ Ann, g x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      ∀ b z, g (ab3 b z) = f₀ (ab3 b (q b z)) := by
  let nf7 : C(Q, R) := ⟨fun u ↦
    ⟨f₀ (ab3 false (period.symm u)),
      hin (ab3 false (period.symm u)).property⟩,
    (hf.continuousOn.domRestrict.comp
      ((b3t false).comp period.symm.continuous)).subtype_mk _⟩
  have heq : projection.comp nf7 = rim := ContinuousMap.ext lW
  have wD : ¬ nf7.Nullhomotopic := fun hh ↦
    anv (heq ▸ hh.comp_right projection)
  exact acyq e lV period he f₀ hf hin kZ
    nf7 wD (fun _ ↦ rfl) M hinterior mD
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acwO
    {E X : Type*} [Qc X]
    {S N C Q H : Set E} {R O F : Set X} {f g k : E → X}
    (hcover : S ⊆ N ∪ C) (hNH : Disjoint N H)
    (hkN : EqOn k g N) (hkC : EqOn k f (S ∩ C))
    (hfR : MapsTo f S R) (hgR : MapsTo g N R) (hgO : MapsTo g N O)
    (aBq : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ Q ∪ H)
    (aQQ : ∀ x ∈ N, g x ∈ frontier R ↔ x ∈ Q)
    (aZ8 : MapsTo f (S ∩ Q) F) (i1G : O ∩ frontier R ⊆ F) :
    MapsTo k S R ∧ EqOn k f (S ∩ H) ∧
      (∀ x ∈ S, k x ∈ frontier R ↔ x ∈ Q ∪ H) ∧ MapsTo k (S ∩ Q) F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hcover hx with hn | hc
    · rw [hkN hn]
      exact hgR hn
    · rw [hkC ⟨hx, hc⟩]
      exact hfR hx
  · intro x hx
    exact hkC ⟨hx.1, (hcover hx.1).resolve_left (fun hn ↦ disjoint_left.mp hNH hn hx.2)⟩
  · intro x hx
    rcases hcover hx with hn | hc
    · rw [hkN hn, aQQ x hn]
      exact ⟨Or.inl, fun h ↦ h.resolve_right (fun hh ↦ disjoint_left.mp hNH hn hh)⟩
    · rw [hkC ⟨hx, hc⟩]
      exact aBq x hx
  · intro x hx
    rcases hcover hx.1 with hn | hc
    · rw [hkN hn]
      exact i1G ⟨hgO hn, (aQQ x hn).mpr hx.2⟩
    · rw [hkC ⟨hx.1, hc⟩]
      exact aZ8 hx
theorem acwP
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S N C qN W : Set P2} {A : Set X}
    {f g k : P2 → X}
    (hN : c8 P2 N qN) (hNS : N ⊆ S)
    (hcover : S ⊆ N ∪ C) (agh : N ∩ C = W)
    (hf : e5 e f S) (hfi : InjOn f S)
    (hg : e5 e g N) (hfix : EqOn g f W)
    (kO : Disjoint (g '' N) A)
    (himage : k '' S = (g '' N) ∪ (f '' (S ∩ C))) :
    ∃ O : Set X, IsOpen O ∧ A ∩ (k '' S) ⊆ O ∧
      ∀ z ∈ O, z ∈ k '' S ↔ z ∈ f '' S := by
  have oL : S = N ∪ (S ∩ C) := by
    apply Subset.antisymm
    · intro x hx
      exact (hcover hx).elim Or.inl (fun hc ↦ Or.inr ⟨hx, hc⟩)
    · exact union_subset hNS inter_subset_left
  have b0H : f '' S = (f '' (S ∩ C)) ∪ (f '' N) := by
    conv_lhs => rw [oL, image_union]
    exact union_comm _ _
  have acwQ : k '' S = (f '' (S ∩ C)) ∪ (g '' N) := himage.trans (union_comm _ _)
  have ajN : (f '' (S ∩ C)) ∩ (f '' N) ⊆ g '' N := by
    rintro z ⟨⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩
    have hxy := hfi hx.1 (hNS hy) (hxz.trans hyz.symm)
    subst y
    exact ⟨x, hy, (hfix (agh.subset ⟨hy, hx.2⟩)).trans hxz⟩
  exact mKD
    (hN.isCompact.image_of_continuousOn (hf.continuousOn.mono hNS)).isClosed
    (hN.isCompact.image_of_continuousOn hg.continuousOn).isClosed b0H acwQ ajN kO
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
structure cW4
    {X ι : Type*} [Qc X]
    (e : ι → Qa X V3) (f₀ f₁ : P2 → X)
    (S₀ S₁ C₀ C₁ : Set P2) (R : Set X) where
  shift : P2 ≃ᴬ[ℝ] P2
  first : SimplicialComplex ℝ P2
  second : SimplicialComplex ℝ P2
  source : SimplicialComplex ℝ P2
  map : P2 → X
  rzO : first.faces.Finite
  rzP : second.faces.Finite
  a9B : source.faces.Finite
  neX : first.space ⊆ interior S₀
  neY : second.space ⊆ interior S₁
  gZd : C₀ ⊆ interior first.space
  gec : C₁ ⊆ interior second.space
  disjoint : Disjoint first.space (shift '' second.space)
  ayU : source.space = first.space ∪ shift '' second.space
  e2i : EqOn map f₀ first.space
  i2A : ∀ x ∈ second.space, map (shift x) = f₁ x
  dX5 : e5 e map source.space
  mTw : MapsTo map source.space R
  rzQ : InjOn map first.space
  acqn : InjOn map (shift '' second.space)
  kr1 : aac map source.space = C₀ ∪ shift '' C₁
  rzR : aac map source.space ⊆ interior source.space
  rzS : MapsTo map (aac map source.space) (interior R)
  crossings : ∀ x ∈ source.space, ∀ y ∈ source.space, x ≠ y → map x = map y →
    Nonempty (arZ e map source.space R x y)
  decomposition : asJ map source.space
theorem acqh
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) {f₀ f₁ : P2 → X} {S₀ S₁ C₀ C₁ : Set P2}
    (hS₀ : Qf S₀) (hS₁ : Qf S₁)
    (hf₀ : e5 e f₀ S₀) (hf₁ : e5 e f₁ S₁)
    (bZb : InjOn f₀ S₀) (hf₁i : InjOn f₁ S₁)
    (b3l : MapsTo f₀ S₀ R) (b7M : MapsTo f₁ S₁ R)
    (hC₀ : Qf C₀) (hC₁ : Qf C₁)
    (neO : C₀ ⊆ interior S₀) (neP : C₁ ⊆ interior S₁)
    (himage : f₀ '' C₀ = f₁ '' C₁)
    (hCR : MapsTo f₀ C₀ (interior R))
    (neQ : IsClosed ({x | x ∈ S₀ ∧ f₀ x ∈ f₁ '' S₁} \ C₀))
    (neR : IsClosed ({y | y ∈ S₁ ∧ f₁ y ∈ f₀ '' S₀} \ C₁))
    (abp : ∀ x ∈ C₀,
      Nonempty (aes e (f₀ '' S₀) (f₁ '' S₁) (f₀ x) false)) :
    Nonempty (cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R) := by
  obtain ⟨K₀,K₁,hK₀,hK₁,rzT,rzU,kr2,kr3,ba4,a5v⟩ :=
    acqo hC₀ hC₁ neO neP himage neQ neR
  have hsub₀ := rzT.trans interior_subset
  have hsub₁ := rzU.trans interior_subset
  have hfK₀ := hf₀.restrict_finite K₀ hK₀ hsub₀
  have hfK₁ := hf₁.restrict_finite K₁ hK₁ hsub₁
  obtain ⟨a,L,f,hdis,hL,hLs,hf,a4Y,beD⟩ :=
    rzy he.compatible K₀ K₁ hK₀ hK₁ f₀ f₁ hfK₀ hfK₁
  obtain ⟨bQT,bK5,aEM⟩ := rzz a hdis
    (bZb.mono hsub₀) (hf₁i.mono hsub₁) a4Y beD ba4 a5v
  have gd7 : aac f L.space = C₀ ∪ a '' C₁ := hLs ▸ aEM
  have neZ : aac f L.space ⊆ interior L.space := by
    rw [gd7,hLs]
    apply union_subset
    · exact kr2.trans (interior_mono subset_union_left)
    · rintro _ ⟨x,hx,rfl⟩
      apply interior_mono subset_union_right
      exact a.toHomeomorph.isOpenMap.image_interior_subset K₁.space ⟨x,kr3 hx,rfl⟩
  have gvC : MapsTo f (aac f L.space) (interior R) := by
    intro x hx
    rcases gd7.subset hx with hx | hx
    · rw [a4Y (interior_subset (kr2 hx))]
      exact hCR hx
    · obtain ⟨y,hy,rfl⟩ := hx
      rw [beD y (interior_subset (kr3 hy))]
      obtain ⟨z,hz,hzy⟩ := himage.symm.subset ⟨y,hy,rfl⟩
      exact hzy ▸ hCR hz
  have wD : MapsTo f L.space R := by
    intro x hx
    rcases hLs.subset hx with hx | hx
    · rw [a4Y hx]
      exact b3l (hsub₀ hx)
    · obtain ⟨y,hy,rfl⟩ := hx
      rw [beD y hy]
      exact b7M (hsub₁ hy)
  have mD : ∀ x ∈ L.space, ∀ y ∈ L.space, x ≠ y → f x = f y →
      Nonempty (arZ e f L.space R x y) := by
    rw [hLs]
    exact acqr a hS₀ hS₁
      (K₀.adC hK₀) (K₁.adC hK₁)
      hsub₀ hsub₁ hf₀.continuousOn hf₁.continuousOn bZb hf₁i hdis
      (hLs ▸ hf.continuousOn) a4Y beD ba4 a5v kr2 kr3 hCR abp
  have hclosed : IsClosed (aac f L.space) := by
    rw [gd7]
    exact (hC₀.union (hC₁.image a.continuous)).isClosed
  obtain ⟨old⟩ := e2T he.compatible L hL hf wD
    hclosed gvC mD (by
      intro x hx y hy z hz hxy hxz hfxy gd8
      exact rzA hdis bQT bK5
        (hLs.subset hx) (hLs.subset hy) (hLs.subset hz) hxy hxz hfxy gd8)
  exact ⟨{
    shift := a, first := K₀, second := K₁, source := L, map := f,
    rzO := hK₀, rzP := hK₁, a9B := hL,
    neX := rzT, neY := rzU,
    gZd := kr2, gec := kr3,
    disjoint := hdis, ayU := hLs, e2i := a4Y, i2A := beD,
    dX5 := hf, mTw := wD, rzQ := bQT, acqn := bK5,
    kr1 := gd7, rzR := neZ, rzS := gvC,
    crossings := mD, decomposition := old }⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acpd
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K₀ K₁ : SimplicialComplex ℝ P2) (hK₀ : K₀.faces.Finite) (hK₁ : K₁.faces.Finite)
    (f₀ f₁ : P2 → X) (hf₀ : e5 e f₀ K₀.space)
    (hf₁ : e5 e f₁ K₁.space)
    (bZb : InjOn f₀ K₀.space) (hf₁i : InjOn f₁ K₁.space)
    (hR₀ : MapsTo f₀ K₀.space R) (hR₁ : MapsTo f₁ K₁.space R)
    (Q₀ Q₁ : Set P2) (hQ₀ : Q₀ ⊆ K₀.space) (hQ₁ : Q₁ ⊆ K₁.space)
    (kfE : ∀ x ∈ K₀.space, f₀ x ∈ frontier R ↔ x ∈ Q₀)
    (iUm : ∀ x ∈ K₁.space, f₁ x ∈ frontier R ↔ x ∈ Q₁)
    (fq : ∀ x ∈ K₀.space, f₀ x ∈ f₁ '' K₁.space → f₀ x ∈ frontier R →
      ∃ C : aes e (f₀ '' K₀.space) (f₁ '' K₁.space) (f₀ x) true,
        (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔
          0 ≤ (C.coordinates z).1.2) ∧
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔
          (C.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ K₀.space, f₀ x ∈ f₁ '' K₁.space → f₀ x ∈ interior R →
      Nonempty (aes e (f₀ '' K₀.space) (f₁ '' K₁.space) (f₀ x) false)) :
    ∃ (a : P2 ≃ᴬ[ℝ] P2) (L : SimplicialComplex ℝ P2) (f : P2 → X),
      Disjoint K₀.space (a '' K₁.space) ∧ L.faces.Finite ∧
      L.space = K₀.space ∪ a '' K₁.space ∧ e5 e f L.space ∧
      EqOn f f₀ K₀.space ∧ (∀ x ∈ K₁.space, f (a x) = f₁ x) ∧
      MapsTo f L.space R ∧
      (∀ x ∈ L.space, f x ∈ frontier R ↔ x ∈ Q₀ ∪ a '' Q₁) ∧
      aac f L.space = (K₀.space ∩ f₀ ⁻¹' (f₁ '' K₁.space)) ∪
        a '' (K₁.space ∩ f₁ ⁻¹' (f₀ '' K₀.space)) ∧
      Nonempty (aH5 e f L.space (Q₀ ∪ a '' Q₁) R) := by
  classical
  have hS₀ := K₀.adC hK₀
  have hS₁ := K₁.adC hK₁
  obtain ⟨a,L,f,hdis,hL,hLs,hf,a4Y,beD⟩ :=
    rzy he K₀ K₁ hK₀ hK₁ f₀ f₁ hf₀ hf₁
  obtain ⟨hi₀,hi₁,aEM⟩ := rzz a hdis bZb hf₁i a4Y beD rfl rfl
  have hin : MapsTo f L.space R := by
    intro x hx
    rcases hLs.subset hx with hx | ⟨y,hy,rfl⟩
    · rw [a4Y hx]
      exact hR₀ hx
    · rw [beD y hy]
      exact hR₁ hy
  have kZ : ∀ x ∈ L.space, f x ∈ frontier R ↔ x ∈ Q₀ ∪ a '' Q₁ := by
    intro x hx
    rcases hLs.subset hx with hx | ⟨y,hy,rfl⟩
    · rw [a4Y hx,kfE x hx]
      constructor
      · exact Or.inl
      · rintro (h | ⟨z,hz,hzx⟩)
        · exact h
        · exact (disjoint_left.mp hdis hx ⟨z,hQ₁ hz,hzx⟩).elim
    · rw [beD y hy,iUm y hy]
      constructor
      · exact fun h => Or.inr ⟨y,h,rfl⟩
      · rintro (h | ⟨z,hz,hzy⟩)
        · exact (disjoint_left.mp hdis (hQ₀ h) ⟨y,hy,rfl⟩).elim
        · exact a.injective hzy ▸ hz
  have gd7 : aac f L.space =
      (K₀.space ∩ f₀ ⁻¹' (f₁ '' K₁.space)) ∪
        a '' (K₁.space ∩ f₁ ⁻¹' (f₀ '' K₀.space)) := by
    rw [hLs]
    exact aEM
  have hclosed : IsClosed (aac f L.space) := by
    rw [gd7]
    have hC := hf₀.continuousOn.preimage_isClosed_of_isClosed hS₀.isClosed
      (hS₁.image_of_continuousOn hf₁.continuousOn).isClosed
    have hD := hf₁.continuousOn.preimage_isClosed_of_isClosed hS₁.isClosed
      (hS₀.image_of_continuousOn hf₀.continuousOn).isClosed
    exact hC.union (a.toHomeomorph.isClosedMap _ hD)
  have mD := acpr a hS₀ hS₁ bZb hf₁i hdis
    (hLs ▸ hf.continuousOn) a4Y beD hR₀ fq hinterior
  refine ⟨a,L,f,hdis,hL,hLs,hf,a4Y,beD,hin,kZ,gd7,?_⟩
  apply krY he L hL (Q₀ ∪ a '' Q₁) hf hin hclosed kZ
  · exact hLs.symm ▸ mD
  · intro x hx y hy z hz hxy hxz hfxy gd8
    exact rzA hdis hi₀ hi₁ (hLs.subset hx) (hLs.subset hy)
      (hLs.subset hz) hxy hxz hfxy gd8
end PoincareMT.aY.dO.Annuli
end
