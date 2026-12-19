/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part293
import PoincareCore.Part294
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.nF
open iG PoincareMT.Proofs.nF.aUz
private abbrev E := EuclideanSpace ℝ (Fin 3)
private theorem oTb (v : E) :
    ‖v‖ ^ 2 = ‖(avt v).1‖ ^ 2 +
      (avt v).2 ^ 2 := by
  simp [fhh, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]
  ring
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vhs (N : d9 g)
    (q : aZ) (s : ℝ) {x : E}
    (hx : x ∈ bTg N q s) (hxnorm : ‖x‖ ≤ 1) (v : E) :
    (N.scale / 2) * ‖v‖ ≤
      g.cV (aqY N q s x)
        (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x v) := by
  let a := (awU s x).1
  let z := bfN q (awU s x)
  let w : n6 :=
    (mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) q).symm a
      (avt v).1, (avt v).2)
  have ha : a = (avt x).1 := by
    simp [a, awU]
  have ha1 : ‖a‖ ≤ 1 := by
    rw [ha]
    have hnorm := oTb x
    nlinarith [norm_nonneg (avt x).1, norm_nonneg x,
      sq_nonneg (avt x).2]
  have xg : (1 / 2 : ℝ) ≤ bkL a := by
    have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    unfold bkL
    apply (le_div_iff₀ (by positivity : 0 < (‖a‖ ^ 2 + 4) ^ 2)).mpr
    nlinarith [sq_nonneg (‖a‖ ^ 2), sq_nonneg (1 - ‖a‖ ^ 2)]
  have zF : a1I z w w =
      2 * bkL a * ‖(avt v).1‖ ^ 2 +
        (avt v).2 ^ 2 := by
    dsimp only [a1I, ada, z, w,
      bfN]
    rw [jCG, real_inner_self_eq_norm_sq]
    ring
  have baf : ‖v‖ ^ 2 ≤ a1I z w w := by
    rw [zF]
    have hl := mul_le_mul_of_nonneg_right xg
      (sq_nonneg ‖(avt v).1‖)
    have hn := oTb v
    nlinarith only [hl, hn]
  have yT : ‖v‖ ≤ Real.sqrt (a1I z w w) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt ((sq_nonneg ‖v‖).trans baf)]
    exact baf
  rw [d8k N q s hx]
  exact (mul_le_mul_of_nonneg_left yT (div_nonneg N.iO.le (by norm_num))).trans
    (N.fOE z hx.2 w).1
theorem vht (N : d9 g)
    (q : aZ) (s : ℝ) {x : E}
    (hx : x ∈ bTg N q s) (hxnorm : ‖x‖ ≤ 1) :
    N.scale ^ 3 / 48 ≤ g.zR (aqY N q s) x := by
  classical
  have hi := (fhc N q s hx).bijective.1
  obtain ⟨A, hA, hdet⟩ := g.dlk hi
  have hinv (v : E) : ‖A.symm v‖ ≤ (2 / N.scale) * ‖v‖ := by
    have h := vhs N q s hx hxnorm (A.symm v)
    rw [← hA, A.apply_symm_apply] at h
    calc
      ‖A.symm v‖ ≤ (2 * ‖v‖) / N.scale :=
        (le_div_iff₀ N.iO).mpr (by linarith)
      _ = (2 / N.scale) * ‖v‖ := by ring
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hentry (i j : Fin 3) :
      |LinearMap.toMatrix b.toBasis b.toBasis
        A.symm.toContinuousLinearMap.toLinearMap i j| ≤ 2 / N.scale := by
    rw [LinearMap.toMatrix_apply]
    change |(A.symm (b j)) i| ≤ 2 / N.scale
    calc
      |(A.symm (b j)) i| ≤ ‖A.symm (b j)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A.symm (b j)) i
      _ ≤ (2 / N.scale) * ‖b j‖ := hinv _
      _ = 2 / N.scale := by simp [b, EuclideanSpace.basisFun_apply]
  have loL : |A.symm.toContinuousLinearMap.det| ≤ 48 / N.scale ^ 3 := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hentry
    rw [LinearMap.det_toMatrix] at h
    norm_num only [Fintype.card_fin, Nat.factorial, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] at h
    calc
      |A.symm.toContinuousLinearMap.det| ≤ 6 * (2 / N.scale) ^ 3 := h
      _ = 48 / N.scale ^ 3 := by ring
  have ad7 : g.zR (aqY N q s) x *
      |A.symm.toContinuousLinearMap.det| = 1 := by
    have h := congrArg (fun t : ℝ => |t|) A.toLinearEquiv.det_mul_det_symm
    change |A.toContinuousLinearMap.det * A.symm.toContinuousLinearMap.det| = |1| at h
    simpa only [abs_mul, abs_one, hdet] using h
  have hnonneg : 0 ≤ g.zR (aqY N q s) x := by
    rw [← hdet]
    exact abs_nonneg _
  have h := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (pow_pos N.iO 3)).mp loL) hnonneg
  rw [← mul_assoc, ad7, one_mul] at h
  linarith
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Matrix
namespace PoincareMT.lN.Uniqueness
private theorem xeB (u v : cZ) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring
theorem lRm
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (u v : cZ) :
    g.inner x u v =
      aEZ g ‖x‖ * inner ℝ u v +
        (ai8 g ‖x‖ - aEZ g ‖x‖) *
          (inner ℝ x u * inner ℝ x v) / ‖x‖ ^ 2 := by
  obtain ⟨A, hA⟩ := fmm x
  let u' := aav A⁻¹ u
  let v' := aav A⁻¹ v
  let p : cZ := ‖x‖ • EuclideanSpace.single 2 1
  have hu : aav A u' = u := jRN A u
  have hv : aav A v' = v := jRN A v
  have hg : g.inner x u v = g.inner p u' v' := by
    have h := nY A p u' v'
    rw [cJG] at h
    change g.inner (aav A p) (aav A u')
      (aav A v') = g.inner p u' v' at h
    rw [hA, hu, hv] at h
    exact h
  have hrad (a a' : cZ) (ha : aav A a' = a) :
      inner ℝ x a = ‖x‖ * a' 2 := by
    calc
      _ = inner ℝ (aav A p) (aav A a') := by rw [hA, ha]
      _ = inner ℝ p a' := fl4 A p a'
      _ = _ := by simp [p, inner_smul_left, EuclideanSpace.inner_single_left]
  have huu := hrad u u' hu
  have hvv := hrad v v' hv
  have huv := fl4 A⁻¹ u v
  change inner ℝ u' v' = inner ℝ u v at huv
  rw [xeB] at huv
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hprod : u' 2 * v' 2 = inner ℝ x u * inner ℝ x v / ‖x‖ ^ 2 := by
    rw [huu, hvv]
    field_simp [hnorm]
  rw [hg, eUk g nY]
  change aEZ g ‖x‖ * _ + ai8 g ‖x‖ * _ = _
  rw [← huv]
  rw [mul_div_assoc, ← hprod]
  ring
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.Uniqueness
theorem pBh
    {g₀ : k5} (G : ao0 g₀)
    {T : ℝ} (hT : 0 < T) (aFN : T < G.lifetime) (p : cZ) :
    ContinuousOn (fun z : ℝ × cZ =>
      ((G.flow.metric z.1).edist p z.2).toReal) (Icc 0 T ×ˢ univ) := by
  obtain ⟨K, hK, hbound⟩ := G.bf1 T hT.le aFN
  let F := Poincare.Geometry.bY.ad8.asr G.flow
    (K := Icc 0 T) (fun t ht => ⟨ht.1, ht.2.trans_lt aFN⟩)
    (ordConnected_Icc : (Icc (0 : ℝ) T).OrdConnected)
    (show (Icc (0 : ℝ) T).Nontrivial from
      ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩)
  have hcap (R : ℝ) (hR : 0 < R) :
      ContinuousOn (fun z : ℝ × cZ =>
        M04.bmF (G.flow.metric z.1) p R z.2) (Icc 0 T ×ˢ univ) := by
    exact M04.liM F hK hR p
      (U := univ) (fun _ _ _ _ => mem_univ _) (fun t ht x _ =>
        (le_abs_self _).trans (hbound t ht x))
  intro z hz
  let d := ((G.flow.metric z.1).edist p z.2).toReal
  let R := d + 1
  have hR : 0 < R := by dsimp [R, d]; positivity
  have aYy : z.2 ∈ (G.flow.metric z.1).ball p R := by
    change (G.flow.metric z.1).edist p z.2 < ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal ((G.flow.metric z.1).edist_ne_top p z.2)]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by dsimp [R, d]; linarith)
  have hvalue := M04.gwD aYy
  have hlim := hcap R hR z hz
  have iJ : ∀ᶠ w in 𝓝[Icc 0 T ×ˢ (univ : Set cZ)] z,
      M04.bmF (G.flow.metric w.1) p R w.2 < R :=
    hlim (gt_mem_nhds (by
      change M04.bmF (G.flow.metric z.1) p R z.2 < R
      rw [hvalue]
      dsimp [R, d]
      linarith))
  have hagree : (fun w : ℝ × cZ =>
      ((G.flow.metric w.1).edist p w.2).toReal) =ᶠ[
      𝓝[Icc 0 T ×ˢ (univ : Set cZ)] z]
      (fun w => M04.bmF (G.flow.metric w.1) p R w.2) := by
    filter_upwards [iJ] with w hw
    have hwball : w.2 ∈ (G.flow.metric w.1).ball p R := by
      by_contra hn
      have heq := M04.ibX hR.le (le_of_not_gt hn)
      exact (ne_of_lt hw) heq
    exact (M04.gwD hwball).symm
  change Tendsto _ _ (𝓝 (((G.flow.metric z.1).edist p z.2).toReal))
  rw [← hvalue]
  exact hlim.congr' hagree.symm
theorem pyx
    {g₀ : k5} (G : ao0 g₀)
    {T : ℝ} (hT : 0 < T) (aFN : T < G.lifetime) (p : cZ) :
    ContinuousOn (Function.uncurry (bAZ G p)) (Icc 0 T ×ˢ univ) := by
  exact continuousOn_const.add ((pBh G hT aFN p).pow 2)
end PoincareMT.lN.Uniqueness
end
section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem s8F
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices)
    (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akN i)
    (wD : ∀ s, (T.caps p).akN i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akN i ∉ (T.bands a.1 a.2).faces.carrier)
    (hind : LinearIndependent ℝ
      (![chartAt Plane (T.chart R : S) ((T.caps p).akO false) - z,
        chartAt Plane (T.chart R : S) ((T.caps p).akO true) - z] : Fin 2 → Plane)) :
    avo g T.refinement.coordinates T.refinement.basis
      ((T.caps p).akN i) = 2 * Real.pi := by
  obtain ⟨c, hc0, hc1, hc2⟩ := n3o _ _ _ hind
  have lC (j : Bool) : (T.chart (T.region p (i, j)) : S) = (T.chart R : S) := by
    rw [wD (i, j) (((T.caps p).cPc i (i, j)).mpr rfl)]
  have hp : c 0 = chartAt Plane (T.chart R : S) ((T.caps p).akN i) := by
    rw [hc0, ← hq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  have hpoint : (chartAt Plane (T.chart R : S)).symm (c 0) = (T.caps p).akN i :=
    (congrArg (chartAt Plane (T.chart R : S)).symm hc0).trans hq
  have hc : ∃ s, (T.caps p).akN i ∈ ((T.caps p).face s).carrier :=
    ⟨(i, true), ((T.caps p).cPc i (i, true)).mpr rfl⟩
  have hnh := T.jln p R hc wD sW
    (T.refined.cYP R ⟨z, hz, hq⟩)
  rw [T.jlo g p R (mem_interior_iff_mem_nhds.mpr hnh)]
  let μ : S → ℝ := fun q => ∑ t : (T.refined.mesh R).Triangle,
    afF g (chartAt Plane (T.chart R : S)).symm
      (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)
  let α : S → ℝ := fun q => g.agT q (L (c 1 - c 0)) (L (c 2 - c 0))
  have lP : μ ((T.caps p).akN i) =
      ∑ j : Bool, g.agT ((T.caps p).akN i)
        ((T.caps p).cyS i) ((T.caps p).crB i j) := by
    rcases T.s8G g p R i hz hq wD sW c hc0 hc1 hc2 with
      ⟨hs, hm⟩ | ⟨hs, hm⟩
    · have hcap := T.n3p p R c
        (hc0.symm ▸ hz) (hpoint.symm ▸ hc)
        (fun s hs => wD s (hpoint ▸ hs)) (fun a => hpoint.symm ▸ sW a) hs
      obtain ⟨h1, h2⟩ := (T.caps p).s8H
        i (T.chart R : S) lC c hp hc1 hc2 hcap
      have ha := (T.caps p).s73 g i (T.chart R : S)
        lC c hp hc1 hc2 h1 h2
      exact (congrArg μ hpoint).symm.trans (hm.trans ((congrArg α hpoint).trans ha.symm))
    · have hcap := T.n3q p R c
        (hc0.symm ▸ hz) (hpoint.symm ▸ hc)
        (fun s hs => wD s (hpoint ▸ hs)) (fun a => hpoint.symm ▸ sW a) hs
      obtain ⟨h1, h2⟩ := (T.caps p).s8I
        i (T.chart R : S) lC c hp hc1 hc2 hcap
      have ha := (T.caps p).s74 g i (T.chart R : S)
        lC c hp hc1 hc2 h1 h2
      exact (congrArg μ hpoint).symm.trans (hm.trans
        ((congrArg (fun q => 2 * Real.pi - α q) hpoint).trans ha.symm))
  change _ + μ ((T.caps p).akN i) = _
  rw [lP]
  have heq (s : Bool × Bool) : T.refinement.mesh (.inl (p, s)) =
      (vE.single (afS (T.caps p).iO)
        (afS (T.caps p).iO).ind).ac7
          (T.refinement.subdivision (.inl (p, s))).a9W :=
    (T.refinement.subdivision (.inl (p, s))).bxF
  simp_rw [heq]
  rw [Fintype.sum_prod_type]
  exact (T.caps p).kQC g i
    (fun s => (T.refinement.subdivision (.inl (p, s))).a9W)
theorem s8J
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices)
    (R : T.decomposition.regions) (i : Bool) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : (chartAt Plane (T.chart R : S)).symm z = (T.caps p).akO i)
    (wD : ∀ s, (T.caps p).akO i ∈ ((T.caps p).face s).carrier →
      T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (T.caps p).akO i ∉ (T.bands a.1 a.2).faces.carrier)
    (hind : LinearIndependent ℝ
      (![chartAt Plane (T.chart R : S) ((T.caps p).akN false) - z,
        chartAt Plane (T.chart R : S) ((T.caps p).akN true) - z] : Fin 2 → Plane)) :
    avo g T.refinement.coordinates T.refinement.basis
      ((T.caps p).akO i) = 2 * Real.pi := by
  obtain ⟨c, hc0, hc1, hc2⟩ := n3o _ _ _ hind
  have lC (j : Bool) : (T.chart (T.region p (j, i)) : S) = (T.chart R : S) := by
    rw [wD (j, i) (((T.caps p).cPd i (j, i)).mpr rfl)]
  have hp : c 0 = chartAt Plane (T.chart R : S) ((T.caps p).akO i) := by
    rw [hc0, ← hq, (chartAt Plane (T.chart R : S)).right_inv (T.refined.source R hz)]
  have hpoint : (chartAt Plane (T.chart R : S)).symm (c 0) = (T.caps p).akO i :=
    (congrArg (chartAt Plane (T.chart R : S)).symm hc0).trans hq
  have hc : ∃ s, (T.caps p).akO i ∈ ((T.caps p).face s).carrier :=
    ⟨(true, i), ((T.caps p).cPd i (true, i)).mpr rfl⟩
  have hnh := T.jln p R hc wD sW
    (T.refined.cYP R ⟨z, hz, hq⟩)
  rw [T.jlo g p R (mem_interior_iff_mem_nhds.mpr hnh)]
  let μ : S → ℝ := fun q => ∑ t : (T.refined.mesh R).Triangle,
    afF g (chartAt Plane (T.chart R : S)).symm
      (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)
  let α : S → ℝ := fun q => g.agT q (L (c 1 - c 0)) (L (c 2 - c 0))
  have lP : μ ((T.caps p).akO i) =
      ∑ j : Bool, g.agT ((T.caps p).akO i)
        ((T.caps p).cyT i) ((T.caps p).crC i j) := by
    rcases T.s8K g p R i hz hq wD sW c hc0 hc1 hc2 with
      ⟨hs, hm⟩ | ⟨hs, hm⟩
    · have hcap := T.n3p p R c
        (hc0.symm ▸ hz) (hpoint.symm ▸ hc)
        (fun s hs => wD s (hpoint ▸ hs)) (fun a => hpoint.symm ▸ sW a) hs
      obtain ⟨h1, h2⟩ := (T.caps p).s8L
        i (T.chart R : S) lC c hp hc1 hc2 hcap
      have ha := (T.caps p).s75 g i (T.chart R : S)
        lC c hp hc1 hc2 h1 h2
      exact (congrArg μ hpoint).symm.trans (hm.trans ((congrArg α hpoint).trans ha.symm))
    · have hcap := T.n3q p R c
        (hc0.symm ▸ hz) (hpoint.symm ▸ hc)
        (fun s hs => wD s (hpoint ▸ hs)) (fun a => hpoint.symm ▸ sW a) hs
      obtain ⟨h1, h2⟩ := (T.caps p).s8M
        i (T.chart R : S) lC c hp hc1 hc2 hcap
      have ha := (T.caps p).s76 g i (T.chart R : S)
        lC c hp hc1 hc2 h1 h2
      exact (congrArg μ hpoint).symm.trans (hm.trans
        ((congrArg (fun q => 2 * Real.pi - α q) hpoint).trans ha.symm))
  change _ + μ ((T.caps p).akO i) = _
  rw [lP]
  have heq (s : Bool × Bool) : T.refinement.mesh (.inl (p, s)) =
      (vE.single (afS (T.caps p).iO)
        (afS (T.caps p).iO).ind).ac7
          (T.refinement.subdivision (.inl (p, s))).a9W :=
    (T.refinement.subdivision (.inl (p, s))).bxF
  simp_rw [heq]
  rw [Fintype.sum_prod_type]
  exact (T.caps p).kQD g i
    (fun s => (T.refinement.subdivision (.inl (p, s))).a9W)
end PoincareMT.Topology.Surface.awe
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
set_option maxHeartbeats 800000 in
theorem s8D (g : RiemannianMetric 2 S)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hcap : ∀ p s, q.1 ∉ ((T.caps p).face s).carrier) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  by_cases sW : ∃ (p : T.decomposition.aoB) (i : Fin (T.graphs p).count),
      q.1 ∈ (T.bands p i).faces.carrier
  · obtain ⟨p, i, hi⟩ := sW
    exact T.s8x g p i q hi hcap
  · exact T.s8E g q hcap
      (fun p i hi => sW ⟨p, i, hi⟩)
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qxy
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves) :
    ∃ a b : Real, a < data.ends.adT ∧ data.ends.adM < b ∧
      ∀ D ∈ data.ends.caps, ∀ q ∈ D.chart '' closedBall (0 : E2) 1,
        inner Real (M.v : E3) (g q) ≤ a ∨ b ≤ inner Real (M.v : E3) (g q) := by
  have hg' := M.tree.bhS hg
  obtain ⟨a, δa, hδa, _, qxz, mvr, _⟩ :=
    data.ends.qxA hg' (norm_eq_of_mem_sphere M.v)
  obtain ⟨b, δb, hδb, _, qxB, mvu, _⟩ :=
    data.ends.qxC hg' (norm_eq_of_mem_sphere M.v)
  refine ⟨a, b, by linarith, by linarith, ?_⟩
  intro D hD q hq
  rcases data.ends.ezN D hD with nW | apz
  · left
    have hc := mvr ⟨⟨D, hD⟩, nW⟩
    have hh := (data.ends.lower D hD nW).fq1 hq
    dsimp only at hc
    linarith
  · right
    have hc := mvu ⟨⟨D, hD⟩, apz⟩
    have hh := (data.ends.upper D hD apz).reflected.fq1 hq
    change inner Real (M.v : E3) (arS D.avY (g q)) ≤ -D.center at hh
    rw [aWU] at hh
    dsimp only at hc
    linarith
theorem qxD
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves) :
    ∃ R : Real, 0 < R ∧
      ∀ c : Real, c = data.ends.adT ∨ c = data.ends.adM →
      ∀ D ∈ data.ends.caps, ∀ q ∈ D.chart '' closedBall (0 : E2) 1,
        R < |inner Real (M.v : E3) (g q) - c| := by
  obtain ⟨a, b, qxz, qxB, bgX⟩ := qxy data hg
  let R := min (data.ends.adT - a) (b - data.ends.adM) / 2
  have hR : 0 < R := half_pos (lt_min (by linarith) (by linarith))
  have hRl : R < data.ends.adT - a := by
    dsimp [R]
    linarith [min_le_left (data.ends.adT - a) (b - data.ends.adM)]
  have hRu : R < b - data.ends.adM := by
    dsimp [R]
    linarith [min_le_right (data.ends.adT - a) (b - data.ends.adM)]
  refine ⟨R, hR, ?_⟩
  intro c hc D hD q hq
  have cGh := bgX D hD q hq
  rcases hc with rfl | rfl <;> rcases cGh with cGh | cGh
  all_goals linarith [data.ends.bwz,
    le_abs_self (inner Real (M.v : E3) (g q) - data.ends.adT),
    neg_le_abs (inner Real (M.v : E3) (g q) - data.ends.adT),
    le_abs_self (inner Real (M.v : E3) (g q) - data.ends.adM),
    neg_le_abs (inner Real (M.v : E3) (g q) - data.ends.adM)]
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
