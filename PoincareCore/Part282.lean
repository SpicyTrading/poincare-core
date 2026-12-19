/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import PoincareCore.Part277
import PoincareCore.Part278
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vxx (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (akt : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (hbij : Function.Bijective (E.differential Z s akt)) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    ∃ P : Set (G.Horizontal x × ℝ), IsOpen P ∧ (Z, s) ∈ P ∧
      ∃ O : Set G.Point, IsOpen O ∧ E.gamma Z s ∈ O ∧
        ∃ inv : G.Point → G.Horizontal x × ℝ,
          ContMDiffOn (gI n) 𝓘(ℝ, G.Horizontal x × ℝ) ∞ inv O ∧
          (∀ q ∈ O, inv q ∈ P ∩ E.domain ∧ 0 < (inv q).2) ∧
          (∀ q ∈ O, E.gamma (inv q).1 (inv q).2 = q) ∧
          ∀ z ∈ P ∩ E.domain, inv (E.gamma z.1 z.2) = z := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) G.Horizontal x
  obtain ⟨b, N, lift, hN, hpN, hlift, hrec, htime, U, hU, hUc, hZU,
    a, c, ha, has, hsc, ajU, fPR, iJ⟩ :=
    vxy E akt hpos
  let C := Icc a c
  let β := fun z : G.Horizontal x × ℝ => lift (E.gamma z.1 z.2)
  have hsC : s ∈ C := ⟨has.le, hsc⟩
  have hβ : ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
      (gI n) ∞ β (U ×ˢ C) :=
    hlift.comp (E.dCi.mono ajU) fPR
  have eQA (z : G.Horizontal x × ℝ) (hz : z ∈ U ×ˢ C) :
      (G.jN.cylinder b).tol9 (β z) = E.gamma z.1 z.2 :=
    hrec _ (fPR z hz)
  have hqb := oXO E b hU β eQA hZU hsC akt hbij hβ
  have hv : ContMDiff (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → EuclideanSpace ℝ (Fin n)) :=
    contMDiff_subtype_val
  have hq : ContDiffOn ℝ ∞ (fun z => (β z).2.val) (U ×ˢ C) := by
    have h := hv.comp_contMDiffOn (fun z hz => (hβ z hz).snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  obtain ⟨P, hP, hzP, g, hgf, hgt, hgs⟩ := oXP
    hU hUc (convex_Icc a c) (uniqueDiffOn_Icc (has.trans_le hsc)) hq hZU hsC hqb
  have ih7 : C ∈ 𝓝[{r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain}] s := by
    have hp : Continuous (fun r : ℝ => (Z, r)) := continuous_const.prodMk continuous_id
    have hpa := (hp.continuousWithinAt (x := s)).tendsto_nhdsWithin
      (show MapsTo (fun r : ℝ => (Z, r)) {r | 0 ≤ r ∧ T - r ^ 2 ∈ I.domain}
        (b1B G T x) from fun _ hr => hr)
    exact mem_of_superset (hpa iJ) (fun _ hr => hr.2)
  obtain ⟨B, hB, hzB, hBsub⟩ := mem_nhdsWithin.mp iJ
  obtain ⟨Q, hQ, hpQ, fPS⟩ := oXQ G T E akt hpos ih7
  let χ : G.Point → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q => ((lift q).2.val, ct8 G T q)
  have hχ : ContMDiffOn (gI n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ χ
      (N ∩ Q) := by
    have h : ContMDiffOn (gI n) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞ χ (N ∩ Q) :=
      ((hv.comp_contMDiffOn (fun q hq => (hlift q hq).snd)).mono inter_subset_left).prodMk
        ((oXR G T).mono (fun q hq => (fPS q hq.2).1))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  let V := (P ∩ B) ∩ (U ×ˢ (univ : Set ℝ))
  have hV : IsOpen V := (hP.inter hB).inter (hU.prod isOpen_univ)
  have hzV : (Z, s) ∈ V := ⟨⟨hzP, hzB⟩, hZU, mem_univ _⟩
  let O := (N ∩ Q) ∩ χ ⁻¹' (g '' V)
  have hO : IsOpen O := hχ.continuousOn.isOpen_inter_preimage (hN.inter hQ) (g.isOpenMap V hV)
  have fPT : χ (E.gamma Z s) = g (Z, s) := by
    rw [← hgf ⟨hzP, hZU, hsC⟩]
    exact Prod.ext rfl (jEP G T E akt)
  have hpO : E.gamma Z s ∈ O := by
    refine ⟨⟨hpN, hpQ⟩, ?_⟩
    change χ (E.gamma Z s) ∈ g '' V
    rw [fPT]
    exact ⟨(Z, s), hzV, rfl⟩
  let inv := fun q => g.symm (χ q)
  have hinv (q : G.Point) (hq : q ∈ O) : inv q ∈ V ∧ inv q ∈ U ×ˢ C := by
    obtain ⟨z, hzV, hzχ⟩ := hq.2
    have hze : inv q = z := by dsimp only [inv]; rw [← hzχ, g.symm_apply_apply]
    have ht : z.2 = ct8 G T q := by
      have he := congrArg Prod.snd hzχ
      simpa only [hgt z, χ] using he
    rw [hze]
    exact ⟨hzV, hzV.2.1, ht ▸ (fPS q hq.1.2).2⟩
  have himage (q : G.Point) (hq : q ∈ O) : χ q ∈ g '' (P ∩ (U ×ˢ C)) :=
    ⟨inv q, ⟨(hinv q hq).1.1.1, (hinv q hq).2⟩, g.apply_symm_apply _⟩
  refine ⟨V, hV, hzV, O, hO, hpO, inv,
    hgs.contMDiffOn.comp (hχ.mono inter_subset_left) himage,
    fun q hq => ⟨⟨(hinv q hq).1, ajU (hinv q hq).2⟩,
      ha.trans_le (hinv q hq).2.2.1⟩, ?_, ?_⟩
  · intro q hq
    have heq : ((β (inv q)).2.val, (inv q).2) = χ q :=
      (hgf ⟨(hinv q hq).1.1.1, (hinv q hq).2⟩).trans (g.apply_symm_apply _)
    have hs : (inv q).2 = ct8 G T q := congrArg Prod.snd heq
    have hβq : β (inv q) = lift q := by
      apply Prod.ext
      · apply Subtype.ext
        have cbh := htime _ (fPR _ (hinv q hq).2)
        have he : G.e9.rW (E.gamma (inv q).1 (inv q).2) =
            G.e9.rW q :=
          (E.clock (inv q).1 (inv q).2 (ajU (hinv q hq).2)).trans
            ((congrArg (fun r : ℝ => T - r ^ 2) hs).trans
              (jEQ G T (fPS q hq.1.2).1.le).2.1)
        exact cbh.trans (he.trans (htime q hq.1.1).symm)
      · exact Subtype.ext (congrArg Prod.fst heq)
    exact (eQA _ (hinv q hq).2).symm.trans
      ((congrArg (G.jN.cylinder b).tol9 hβq).trans (hrec q hq.1.1))
  · intro z hz
    have vxz : z ∈ U ×ˢ C := hBsub ⟨hz.1.1.2, E.cII hz.2⟩
    have heq : χ (E.gamma z.1 z.2) = g z := by
      rw [← hgf ⟨hz.1.1.1, vxz⟩]
      exact Prod.ext rfl (jEP G T E hz.2)
    dsimp only [inv]
    rw [heq, g.symm_apply_apply]
end PoincareMT.k6
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem qxp
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (d : Qa E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real} (hpb : h p < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, h (d x) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = p)
    (seed : S2)
    (xO : d '' closedBall 0 1 = closure (connectedComponentIn (h ⁻¹' Iio b) seed))
    (l7 : ∀ q, h q = b → mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (zF : ∀ x ∈ e.source, h (e x) = h p + ‖x‖ ^ 2) :
    ∃ R : Real, 0 < R ∧ h p + R ^ 2 < b ∧
      closedBall (0 : E2) R ⊆ e.source ∧
      ∀ r ∈ Ioc (0 : Real) R,
        ∃ δ : Real, 0 < δ ∧ ∃ F : Qa (S1 × Real) S2,
          F.source = univ ×ˢ Ioo (h p + r ^ 2 - δ) (b + δ) ∧
          ContMDiffOn IP (𝓡 2) ∞ F F.source ∧
          ContMDiffOn (𝓡 2) IP ∞ F.symm F.target ∧
          (∀ q t, t ∈ Ioo (h p + r ^ 2 - δ) (b + δ) → h (F (q, t)) = t) ∧
          range (fun q : S1 => F (q, h p + r ^ 2)) = e '' sphere (0 : E2) r ∧
          F '' (univ ×ˢ Icc (h p + r ^ 2) b) =
            (d '' closedBall 0 1) \ (e '' ball (0 : E2) r) ∧
          d '' closedBall 0 1 =
            e '' closedBall (0 : E2) r ∪ F '' (univ ×ˢ Icc (h p + r ^ 2) b) := by
  obtain ⟨k, hk, iJ, habove⟩ :=
    zIy hh seed b l7
  have acP (x : S2) (hx : x ∈ d '' closedBall 0 1) : k =ᶠ[𝓝 x] h :=
    iJ.filter_mono (nhds_le_nhdsSet (xO ▸ hx))
  have heq (x : S2) (hx : x ∈ d '' closedBall 0 1) : k x = h x :=
    (acP x hx).eq_of_nhds
  have hkp : k p = h p := heq p hp
  have mvq : ∀ᶠ x in 𝓝 (0 : E2), x ∈ e.source ∧ k (e x) = h (e x) := by
    have hcomp := (e.continuousAt he0).eventually (show k =ᶠ[𝓝 (e 0)] h by rw [hep]; exact acP p hp)
    have hs : ∀ᶠ x in 𝓝 (0 : E2), x ∈ e.source := e.open_source.mem_nhds he0
    exact hs.and hcomp
  obtain ⟨ε, hε, b4e⟩ := Metric.mem_nhds_iff.mp mvq
  let e' := e.restrOpen (ball (0 : E2) ε) isOpen_ball
  have he'0 : 0 ∈ e'.source := ⟨he0, mem_ball_self hε⟩
  have zOB (x : E2) (hx : x ∈ e'.source) : k (e' x) = k p + ‖x‖ ^ 2 := by
    change k (e x) = k p + ‖x‖ ^ 2
    rw [(b4e hx.2).2, hkp, zF x hx.1]
  obtain ⟨R, hR, hRb, hRs, acg⟩ := qxq hk d hds hp
    (by rwa [hkp])
    (fun x hx => (heq _ (mem_image_of_mem d (sphere_subset_closedBall hx))).trans (fq x hx))
    (fun x hx hc => hunique x hx (by rw [← (acP x hx).mfderiv_eq]; exact hc))
    (fun x hx => habove x (by rwa [← xO])) e' he'0 hep zOB
  rw [hkp] at hRb acg
  refine ⟨R, hR, hRb, fun x hx => (hRs hx).1, ?_⟩
  intro r hr
  obtain ⟨δ, hδ, F, hFs, hF, hFi, ju, hcenter, sW, hcover⟩ := acg r hr
  let c := h p + r ^ 2
  have hcb : c < b := by
    have hs := (sq_le_sq₀ hr.1.le hR.le).mpr hr.2
    dsimp [c]
    linarith
  have hsource (q : S1) (t : Real) (ht : t ∈ Icc c b) : (q, t) ∈ F.source := by
    rw [hFs]
    exact ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
  have hmem (q : S1) (t : Real) (ht : t ∈ Icc c b) : F (q, t) ∈ d '' closedBall 0 1 := by
    have hm : F (q, t) ∈ F '' (univ ×ˢ Icc (h p + r ^ 2) b) :=
      mem_image_of_mem F ⟨mem_univ _, ht⟩
    rw [sW] at hm
    exact hm.1
  have aar (q : S1) (t : Real) (ht : t ∈ Icc c b) : h (F (q, t)) = t :=
    (heq _ (hmem q t ht)).symm.trans
      (ju q t ((hFs ▸ hsource q t ht).2))
  have c3Y (q : S1) (t : Real) (ht : (q, t) ∈ F.source) : k (F (q, t)) = t :=
    ju q t (hFs ▸ ht).2
  obtain ⟨εc, hεc, _, hhc⟩ := Saddle.af4.j7W F k h
    (fun q => hsource q c ⟨le_rfl, hcb.le⟩) c3Y
    (fun q => acP _ (hmem q c ⟨le_rfl, hcb.le⟩))
  obtain ⟨εb, hεb, _, hhb⟩ := Saddle.af4.j7W F k h
    (fun q => hsource q b ⟨hcb.le, le_rfl⟩) c3Y
    (fun q => acP _ (hmem q b ⟨hcb.le, le_rfl⟩))
  let δ' := min δ (min εc εb)
  have hδ' : 0 < δ' := lt_min hδ (lt_min hεc hεb)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'c : δ' ≤ εc := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'b : δ' ≤ εb := (min_le_right _ _).trans (min_le_right _ _)
  let W : Set (S1 × Real) := univ ×ˢ Ioo (c - δ') (b + δ')
  have hWs : W ⊆ F.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    rw [hFs]
    exact ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
  let F' := F.restrOpen W (isOpen_univ.prod isOpen_Ioo)
  refine ⟨δ', hδ', F', inter_eq_right.mpr hWs,
    hF.mono inter_subset_left, hFi.mono inter_subset_left, ?_, hcenter, sW, hcover⟩
  intro q t ht
  change h (F (q, t)) = t
  by_cases htc : t < c
  · exact hhc q t ⟨by linarith [ht.1], by linarith⟩
  by_cases hbt : b < t
  · exact hhb q t ⟨by linarith, by linarith [ht.2]⟩
  exact aar q t ⟨le_of_not_gt htc, le_of_not_gt hbt⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.e26
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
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
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y x' y' : E} (C : arZ e f S R x y) (C' : arZ e f S R x' y')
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
    have hrange : range (fun z : sheet j => (u j z : E)) = (P j).space := by
      ext a
      constructor
      · rintro ⟨z, rfl⟩
        exact (u j z).property
      · intro ha
        obtain ⟨z, hz⟩ := (u j).surjective ⟨a, ha⟩
        exact ⟨z, congrArg Subtype.val hz⟩
    rw [← hrange]
    exact isPreconnected_range (continuous_subtype_val.comp (u j).continuous)
  have hPD (j : Bool) : (P j).space ⊆ S :=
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
  have hab : (a : E) ≠ b := by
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
  have eYu (j : Bool) : branch j ⊆ S := by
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
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
theorem bnC.abaN
    (P : bnC L retained d)
    {T : Set (P.model.sample → ℝ × V3)} (hT : T ⊆ P.model.boundary.space)
    (hBT : ∀ b, (P.aia b).space ⊆ T)
    (c : Ann ≃ₜ T) (hc : c.f8)
    (lW : ∀ (b : Bool) (x : Ann),
      depth 8 (x : ℝ × ℝ) = (if b then 1 else -1) ↔
        (c x : P.model.sample → ℝ × V3) ∈ (P.aia b).space) :
    ∃ k : (V1 × V2) → d.stage.Carrier,
      e5 d.stage.charts k source ∧
      Topology.IsEmbedding (fun x : source ↦ k x) ∧
      MapsTo k source (d.stage.projection ⁻¹' aNW L retained) ∧
      (∀ (b : Bool) (u : Q2), k (endpoint b, u) = d.stage.aRB d.ayU b u) ∧
      ∀ x : source,
        k x ∈ frontier (d.stage.projection ⁻¹' aNW L retained) ↔
          (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
  classical
  let N := P.model
  have hTK : T ⊆ N.complex.space :=
    hT.trans (SimplicialComplex.zV N.boundary_le)
  let radial : C(T, Q2) :=
    ⟨fun x ↦ P.radial ⟨x, hTK x.property⟩,
      P.radial.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have ads (b : Bool) (u : Q2) :
      radial ⟨P.parametrization b u, hBT b (P.parametrization b u).property⟩ = u :=
    P.mTz b u
  obtain ⟨H, hH, hHv⟩ := aa93 c hc
    (fun b ↦ (P.aia b).space) hBT P.parametrization P.gUG lW
    radial ads
  obtain ⟨F, hF, hFv⟩ := hH
  have hFT : MapsTo F source T := by
    intro x hx
    rw [← hFv ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hFK : MapsTo F source N.complex.space := fun x hx ↦ hTK (hFT hx)
  let j : (V1 × V2) → d.stage.Carrier := fun x ↦ N.inverse (F x)
  have hj : e5 d.stage.charts j source := by
    obtain ⟨K, hK, hKs, hKa⟩ := hF
    have kgN : fF F K.space := ⟨K, hK, rfl, hKa⟩
    exact hKs ▸ N.bbs.afH K hK kgN
      (fun x hx ↦ hFK (hKs.subset hx))
  have hinv : InjOn (fun z ↦ (N.inverse z : d.stage.Carrier)) N.complex.space := by
    intro x hx y hy hxy
    have heq : N.homeomorph.symm ⟨x, hx⟩ = N.homeomorph.symm ⟨y, hy⟩ :=
      Subtype.ext ((N.aU4 ⟨x, hx⟩).symm.trans
        (hxy.trans (N.aU4 ⟨y, hy⟩)))
    exact congrArg Subtype.val (N.homeomorph.symm.injective heq)
  let : CompactSpace source := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : V1) 1).prod (isCompact_sphere (0 : V2) 1))
  have bQV : Topology.IsEmbedding (fun x : source ↦ j x) := by
    apply (hj.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
    intro x y hxy
    apply H.injective
    apply Subtype.ext
    exact (hFv x).trans ((hinv (hFK x.property) (hFK y.property) hxy).trans (hFv y).symm)
  have hjB : MapsTo j source (frontier N.region) := by
    intro x hx
    have hmem := PoincareMT.aY.bUK N.homeomorph N.graph N.inverse
      N.bnB N.aU4 N.compact.isClosed.frontier_subset ⟨F x, hFK hx⟩
    apply hmem.mpr
    rw [← N.bM0]
    exact hT (hFT hx)
  have blP (b : Bool) (u : Q2) : j (endpoint b, u) = d.stage.aRB d.ayU b u := by
    let x : source := ⟨(endpoint b, u), sphere_subset_closedBall (aOb b), u.property⟩
    let v := d.stage.aRB d.ayU b u
    have hvN : v ∈ N.region := N.ayI
      (d.stage.fvw d.ayU b (mem_range_self u))
    have hFx : F x = N.graph v :=
      (hFv x).symm.trans ((hHv b u).trans (P.mTA b u))
    have heq : N.homeomorph.symm ⟨F x, hFK x.property⟩ = ⟨v, hvN⟩ := by
      apply N.homeomorph.injective
      rw [N.homeomorph.apply_symm_apply]
      exact Subtype.ext (hFx.trans (N.bnB ⟨v, hvN⟩).symm)
    exact (N.aU4 ⟨F x, hFK x.property⟩).trans (congrArg Subtype.val heq)
  exact d.stage.abab d.ayU N.compact N.domain
    N.fvz hj bQV hjB blP (fun b u ↦
      (d.brS ⟨(endpoint b, u), sphere_subset_closedBall (aOb b),
        u.property⟩).mpr (aOb b))
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace dO.azb
local notation "V2" => (Fin 2 → ℝ)
variable {L d : ℝ} {A : Set V2}
noncomputable def fwm (B : azb L d A) :
    m9 L d ≃ₜ ↥(closure B.outer.inside \ B.inner.inside) :=
  B.chart.trans (Homeomorph.setCongr B.carrier)
theorem q9S (B : azb L d A) : B.fwm.f8 := by
  obtain ⟨f, hf, hcf⟩ := B.bwT
  exact ⟨f, hf, hcf⟩
theorem gaA (B : azb L d A) :
    B.outer.boundary ℝ ⊆ A ∧ B.inner.boundary ℝ ⊆ A := by
  have h := kkT B.outer B.inner B.aN9
    B.aOa B.aGu B.aGv B.nested
  exact ⟨h.1.trans B.carrier.symm.subset, h.2.trans B.carrier.symm.subset⟩
end dO.azb
namespace PoincareMT.aY.dO.bY4
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
  {D : aT0 old i} {L d : ℝ}
theorem eDI (G : bY4 D L d) (j : Fin 2) :
    (G.collar j).outer.boundary ℝ ⊆ ball 0 1 ∧
      (G.collar j).inner.boundary ℝ ⊆ ball 0 1 :=
  ⟨(G.collar j).gaA.1.trans (G.dhe j),
    (G.collar j).gaA.2.trans (G.dhe j)⟩
theorem abkn (G : bY4 D L d) :
    closure (G.collar 1).outer.inside ⊆ (G.collar 0).inner.inside ∨
      closure (G.collar 0).outer.inside ⊆ (G.collar 1).inner.inside ∨
      Disjoint (closure (G.collar 0).outer.inside) (closure (G.collar 1).outer.inside) := by
  apply _root_.dO.abkH
    (G.collar 0).outer (G.collar 0).inner (G.collar 1).outer (G.collar 1).inner
    (G.collar 0).aN9 (G.collar 0).aOa
    (G.collar 0).aGu (G.collar 0).aGv
    (G.collar 1).aN9 (G.collar 1).aOa
    (G.collar 1).aGu (G.collar 1).aGv
    (G.collar 0).nested (G.collar 1).nested
  rw [← (G.collar 0).carrier, ← (G.collar 1).carrier]
  exact G.abkp
end PoincareMT.aY.dO.bY4
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.SimplicialComplex
theorem fvK
    {E : Type*} [Qc E] [Qd ℝ E]
    (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
    (hLK : L ≤ K) {s : Finset E} (hs : s ∈ K.faces)
    (hc : s.centroid ℝ id ∈ L.space) : s ∈ L.faces := by
  have hcv : s.centroid ℝ id ∈ K.aaB.vertices :=
    (K.cEE _).mpr ⟨s, hs, rfl⟩
  have hcs : s.centroid ℝ id ∈ L.aaB.space :=
    L.azA.aaN.symm ▸ hc
  obtain ⟨t, ht, hct⟩ := mem_space_iff.mp hcs
  have hctv := (K.aaB.vertex_mem_convexHull_iff hcv
    (L.c44 hLK ht)).mp hct
  exact (K.kkQ hLK ⟨s, hs⟩).mp
    (L.aaB.ala ht hctv)
end Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
def aGw (swap : Bool) (j : Fin 2) : Fin 2 := if swap then j.rev else j
theorem q6l (swap : Bool) (j : Fin 2) :
    aGw swap j.rev = (aGw swap j).rev := by
  cases swap <;> rfl
open Classical in
theorem anD.mU8
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (J : ax3 (D.sample → ℝ × V3))
    (hJ : J.disk = (D.complex.m6 s).space)
    (aEF : ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id)
    (swap : Bool)
    (hzero : ∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
      C.chart (D.inverse z) (aGw swap j).castSucc = 0)) :
    ∃ eta : Fin 2 → Bool, ∀ j : Fin 2,
      if eta j then
        C.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc < 0 ∧
          0 < C.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc
      else
        0 < C.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc ∧
          C.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc < 0 := by
  classical
  have hex (j : Fin 2) : ∃ b : Bool,
      if b then
        C.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc < 0 ∧
          0 < C.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc
      else
        0 < C.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc ∧
          C.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc < 0 := by
    let k := aGw swap j.rev
    let N := (D.complex.jZ v).ayT
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) k.castSucc = 0}
    have hNK : N ≤ D.complex.jZ v := (D.complex.jZ v).ciX _
    have hND : N ≤ D.complex := fun _ ht => (hNK ht).1
    let : Fintype N.faces := ((D.complex.jZ v).bUR _
      (SimplicialComplex.bnr D.aJU v)).fintype
    have f9B (b : Bool) : J.endpoint j.rev b ∈ N.space := by
      have haI := J.dZa j.rev b (right_mem_segment ℝ _ _)
      apply (aer k).symm.subset
      exact ⟨D.e26 hs hvs (hJ.subset haI.1),
        interior_subset (lP (D.inverse _).property), (hzero j.rev _ haI.1).mp haI.2⟩
    obtain ⟨t, ht, hst, htc, hat⟩ := aEF j.rev false
    obtain ⟨u, hu, hsu, huc, hau⟩ := aEF j.rev true
    have htN : t ∈ N.faces := D.complex.fvK N hND ht
      (hat ▸ f9B false)
    have huN : u ∈ N.faces := D.complex.fvK N hND hu
      (hau ▸ f9B true)
    have hsN : s ∈ N.faces := N.down_closed htN hst (D.axis.nonempty_of_mem_faces hs)
    have htu : t ≠ u := by
      intro he
      exact J.mU9 j.rev (hat.trans ((congrArg (fun t => t.centroid ℝ id) he).trans hau.symm))
    let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj k.rev.castSucc).prod
      (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
    let ell : (D.sample → ℝ × V3) → P2 := fun z => r (C.chart (D.inverse z))
    have hell : N.n9 ell :=
      (show N.n9 (fun z => C.chart (D.inverse z)) from
        fun t ht => n8 t (hNK ht)).postcomp r
    have hNz (z : D.sample → ℝ × V3) (hz : z ∈ N.space) :
        C.chart (D.inverse z) k.castSucc = 0 := ((aer k).subset hz).2.2
    have edI : InjOn (fun z => C.chart (D.inverse z)) (D.complex.jZ v).space := by
      intro z hz w hw he
      have hzw := C.chart.injOn (hC hz) (hC hw) he
      have hzK := SimplicialComplex.zV
        (show D.complex.jZ v ≤ D.complex from fun _ ht => ht.1) hz
      have hwK := SimplicialComplex.zV
        (show D.complex.jZ v ≤ D.complex from fun _ ht => ht.1) hw
      exact (D.aTX z hzK).symm.trans ((congrArg D.graph hzw).trans (D.aTX w hwK))
    have ccn : InjOn ell N.space := by
      intro z hz w hw he
      apply edI (SimplicialComplex.zV hNK hz)
        (SimplicialComplex.zV hNK hw)
      have he0 := congrArg Prod.fst he
      have he1 := congrArg Prod.snd he
      change C.chart (D.inverse z) k.rev.castSucc = C.chart (D.inverse w) k.rev.castSucc at he0
      change C.chart (D.inverse z) 2 = C.chart (D.inverse w) 2 at he1
      have hk : k = 0 ∨ k = 1 := by omega
      have hez := (hNz z hz).trans (hNz w hw).symm
      rcases hk with hk | hk
      · ext l
        fin_cases l
        · simpa [hk] using hez
        · simpa [hk] using he0
        · exact he1
      · ext l
        fin_cases l
        · simpa [hk] using he0
        · simpa [hk] using hez
        · exact he1
    have hsign := hell.cWc ccn hsN htN huN
      (by simpa using hcard) (by simpa using htc) (by simpa using huc) hst hsu htu
      (LinearMap.fst ℝ ℝ ℝ).toAffineMap
      (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
      (by
        intro z hzs
        have cje := SimplicialComplex.zV hNK (N.subset_space hsN hzs)
        have hzA := (mJ z cje).mp (D.axis.subset_space hs hzs)
        change C.chart (D.inverse z) k.rev.castSucc = 0
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with hk | hk
        · simpa [hk] using hzA.2.2
        · simpa [hk] using hzA.2.1)
    change (C.chart (D.inverse (t.centroid ℝ id)) k.rev.castSucc < 0 ∧
        0 < C.chart (D.inverse (u.centroid ℝ id)) k.rev.castSucc) ∨
      (0 < C.chart (D.inverse (t.centroid ℝ id)) k.rev.castSucc ∧
        C.chart (D.inverse (u.centroid ℝ id)) k.rev.castSucc < 0) at hsign
    have hk : k.rev = aGw swap j := by simp [k, q6l]
    rw [hk, ← hat, ← hau] at hsign
    exact hsign.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  exact Classical.axiomOfChoice hex
end PoincareMT.aY.dO
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
private theorem qWi
    {a b c d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    {W Z : Set (ℝ × ℝ)} (hW : c8 ℝ W {(0, b), (a, 0)})
    (hZ : c8 ℝ Z {(0, d), (c, 0)})
    (bNl : W \ {(0, b), (a, 0)} ⊆ base \ frontier base)
    (ci0 : Z \ {(0, d), (c, 0)} ⊆ base \ frontier base)
    (hdis : Disjoint W Z) (hac : a < c) : b < d := by
  obtain ⟨C, D, V, _, _, _, hC, hD, hCD, hinter, hCB, _, _, _⟩ :=
    qWc hc hd hZ ci0
  have cUa : W ⊆ base := by
    intro x hx
    by_cases j6 : x ∈ ({(0, b), (a, 0)} : Set (ℝ × ℝ))
    · exact bNf.1 ((eCp ha hb)
        ((f7B ha.1 hb.1).1 j6))
    · exact (bNl ⟨hx, j6⟩).1
  have hxW : (a, (0 : ℝ)) ∈ W := hW.1 (by simp)
  have hxC : (a, (0 : ℝ)) ∈ C := hC.1 (Or.inl (Or.inr
    ⟨uIcc_of_le hc.1.le ▸ (show a ∈ Icc (0 : ℝ) c from ⟨ha.1.le, hac.le⟩), rfl⟩))
  have hWC : W ⊆ C := by
    rcases dO.bUP hW.isConnected.isPreconnected
        hC.isCompact.isClosed hD.isCompact.isClosed (cUa.trans hCD.symm.subset)
        hinter hdis with hWC | hWD
    · exact hWC
    · exact False.elim (disjoint_left.mp hdis hxW (hinter.subset ⟨hxC, hWD hxW⟩))
  have hyW : ((0 : ℝ), b) ∈ W := hW.1 (by simp)
  have auv : ((0 : ℝ), b) ∈ frontier base :=
    eCp ha hb ((f7B ha.1 hb.1).1 (by simp))
  have hyU := hCB.subset ⟨hWC hyW, auv⟩
  have hbd : b ≤ d := by
    rcases hyU with hleft | acR
    · exact (uIcc_of_le hd.1.le ▸ hleft.2).2
    · exact False.elim (hb.1.ne' acR.2)
  have hne : b ≠ d := by
    intro he
    exact disjoint_left.mp hdis hyW (he.symm ▸ hZ.1 (by simp))
  exact lt_of_le_of_ne hbd hne
theorem qWg
    {a b c d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    {W Z : Set (ℝ × ℝ)} (hW : c8 ℝ W {(0, b), (a, 0)})
    (hZ : c8 ℝ Z {(0, d), (c, 0)})
    (bNl : W \ {(0, b), (a, 0)} ⊆ base \ frontier base)
    (ci0 : Z \ {(0, d), (c, 0)} ⊆ base \ frontier base)
    (hdis : Disjoint W Z) : a ≠ c ∧ b ≠ d ∧ (a < c ↔ b < d) := by
  have hac : a ≠ c := by
    intro he
    exact disjoint_left.mp hdis (hW.1 (by simp)) (show (a, (0 : ℝ)) ∈ Z from
      he.symm ▸ hZ.1 (by simp))
  have hbd : b ≠ d := by
    intro he
    exact disjoint_left.mp hdis (hW.1 (by simp)) (show ((0 : ℝ), b) ∈ Z from
      he.symm ▸ hZ.1 (by simp))
  refine ⟨hac, hbd, ?_, ?_⟩
  · exact qWi ha hb hc hd hW hZ bNl ci0 hdis
  · intro dYp
    rcases lt_or_gt_of_ne hac with hac | hca
    · exact hac
    · exact False.elim (lt_asymm dYp
        (qWi hc hd ha hb hZ hW ci0 bNl
          hdis.symm hca))
end PoincareMT.aY.bc0
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaP1
    {E ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] {S Q : Set E}
    (hS : c8 (ℝ × ℝ) S Q)
    (D : ι → Set E) (p q : ι → E)
    (hD : ∀ i, c8 ℝ (D i) {p i, q i})
    (hpq : ∀ i, p i ≠ q i) (hsub : ∀ i, D i ⊆ S)
    (lW : ∀ i, ({p i, q i} : Set E) = D i ∩ Q)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (s : Finset ι) :
    ∃ κ : Type, Finite κ ∧ ∃ B R : κ → Set E,
      Nat.card κ = s.card + 1 ∧
      (∀ k, c8 (ℝ × ℝ) (B k) (R k)) ∧
      (∀ k, R k = B k ∩ (Q ∪ ⋃ i ∈ s, D i)) ∧
      (⋃ k, B k) = S ∧
      Pairwise (fun k l => B k ∩ B l ⊆ ⋃ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => S, fun _ => Q, by simp, fun _ => hS, ?_, ?_, ?_⟩
    · intro _
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
      exact (inter_eq_right.mpr hS.1).symm
    · exact iUnion_const S
    · intro k l hkl
      exact False.elim (hkl (Subsingleton.elim _ _))
  | @insert i s his ih =>
    obtain ⟨κ, hκ, B, R, hcard, hB, hR, hcover, hinter⟩ := ih
    let : Finite κ := hκ
    have hWT : Disjoint (D i) (⋃ j ∈ s, D j) := by
      apply disjoint_left.mpr
      intro x hxi hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      have hij : i ≠ j := fun he => his (he.symm ▸ hj)
      exact disjoint_left.mp (hdis hij) hxi hxj
    obtain ⟨B', R', hB', hR', asK, bSM⟩ :=
      aaP2 B R hB hR hcover hinter
        (hD i) (hpq i) (hsub i) (lW i) hWT
    have ahw : (⋃ j ∈ insert i s, D j) = (⋃ j ∈ s, D j) ∪ D i := by
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact union_comm _ _
    refine ⟨Option κ, inferInstance, B', R', ?_, hB', ?_, asK, ?_⟩
    · rw [Finite.card_option, hcard, Finset.card_insert_of_notMem his]
    · intro k
      simpa only [ahw] using hR' k
    · simpa only [ahw] using bSM
theorem aaP3
    {E ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] {S Q : Set E}
    (hS : c8 (ℝ × ℝ) S Q)
    (D : ι → Set E) (p q : ι → E)
    (hD : ∀ i, c8 ℝ (D i) {p i, q i})
    (hpq : ∀ i, p i ≠ q i) (hsub : ∀ i, D i ⊆ S)
    (lW : ∀ i, ({p i, q i} : Set E) = D i ∩ Q)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ κ : Type, Finite κ ∧ ∃ B R : κ → Set E,
      Nat.card κ = Nat.card ι + 1 ∧
      (∀ k, c8 (ℝ × ℝ) (B k) (R k)) ∧
      (∀ k, R k = B k ∩ (Q ∪ ⋃ i, D i)) ∧
      (⋃ k, B k) = S ∧
      Pairwise (fun k l => B k ∩ B l ⊆ ⋃ i, D i) := by
  classical
  let := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, iUnion_true, Finset.card_univ, Nat.card_eq_fintype_card] using
    aaP1 hS D p q hD hpq hsub lW hdis Finset.univ
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem aauM
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : Qa V3 C3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source,
            x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (C : G.lJ.pZ.ConnectedComponent)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    (hLC : L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)))
    (cLL : L.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (i : κ) {m : ℕ} (R : Polygon V3 (m + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    {d : Set V3} (hd : c8 P2 d (R.boundary ℝ))
    (hdS : d ⊆ sphere (0 : V3) 1)
    (aNN : (sS i).map '' R.boundary ℝ = Q.symm '' L.boundary ℝ)
    {O : Set X} (hO : IsOpen O) (hrO : Q.symm '' L.boundary ℝ ⊆ O) :
    ∃ (l : ℕ) (sigma : C3 → V3),
      fF sigma (oN ×ˢ Icc (0 : ℝ) (l + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (l + 3))
        (Q.target ∩ Q.symm ⁻¹' O) ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3))) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (x : C3).1 ∈ alP 0) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ ⋃ j, S j ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ S i ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ => sigma ((0, 0), t)) '' Icc (0 : ℝ) (l + 3) = L.boundary ℝ ∧
      (∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = l + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = l + 3))) ∧
      ∀ j, j ≠ i → Disjoint
        (Q.symm '' (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)))) (S j) := by
  classical
  have hTQ : convexHull ℝ (A '' (s : Set E)) ⊆ Q.target := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
    change A u ∈ Q.target
    rw [← hA hu]
    exact Q.map_source (hmap hu)
  have hLQ : L.boundary ℝ ⊆ Q.target :=
    cLL.trans (intrinsicInterior_subset.trans hTQ)
  have hne (v : G.vertices) : (G.lJ.pZ.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    by_cases hv : (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))
    · rw [hinterior v hv]
      norm_num
    · rw [ayC v hv]
      norm_num
  obtain ⟨Ug, hUg, hCUg, qPx⟩ := G.qOb hG hdim hne C
  have hLG : L.boundary ℝ ⊆ G.space := fun x hx =>
    (qPx.symm.subset (hLC.subset hx)).1
  have hLS : Q.symm '' L.boundary ℝ ⊆ S i := by
    rw [← aNN]
    rintro _ ⟨x, hx, rfl⟩
    rw [(sS i).map_eq ⟨x, hdS (hd.1 hx)⟩]
    exact ((sS i).parametrization ⟨x, hdS (hd.1 hx)⟩).property
  obtain ⟨Ui, hUi, hiUi, aavL, aavM⟩ := eZ1 S sS hdis i
  obtain ⟨J, hJ, hLJ, hJQ⟩ :=
    SimplicialComplex.a3s L.bJ6
      Q.open_target hLQ
  obtain ⟨M, hM, hMs, f6n, bYH, _⟩ :=
    f6k S sS hdis Q hQ J hJ hJQ
  obtain ⟨T, fT, hT, hTs, f50⟩ := aavN K g hgi hs hs3 Q A hmap hA
  let V := (Ug ∩ interior J.space) ∩ (Q.target ∩ Q.symm ⁻¹' (O ∩ Ui))
  have hV : IsOpen V := (hUg.inter isOpen_interior).inter
    (Q.symm.isOpen_inter_preimage (hO.inter hUi))
  have hLV : L.boundary ℝ ⊆ V := by
    intro x hx
    exact ⟨⟨hCUg (hLC.subset hx), hLJ hx⟩, hLQ hx,
      hrO ⟨x, hx, rfl⟩, hiUi (hLS ⟨x, hx, rfl⟩)⟩
  have bb2 (x : V3) (hx : x ∈ V) : Q.symm x ∈ ⋃ j, S j ↔ Q.symm x ∈ S i := by
    constructor
    · exact fun hxS => aavL.subset ⟨hx.2.2.2, hxS⟩
    · exact fun hxS => (subset_iUnion S i) hxS
  have aavO (x : V3) (hx : x ∈ V) : Q.symm x ∈ S i ↔ x ∈ M.space :=
    (bb2 x hx).symm.trans (bYH x (interior_subset hx.1.2))
  have r7 (x : V3) (hxQ : x ∈ Q.target) :
      x ∈ G.space ↔ x ∈ T.space ∧ Q.symm x ∈ ⋃ j, S j := by
    constructor
    · intro hxG
      exact ⟨hTs.symm.subset (hGT hxG).1,
        (ccT.subset ⟨x, hxG, rfl⟩).1⟩
    · rintro ⟨hxT, hxS⟩
      have aavP : Q.symm x ∈ g '' convexHull ℝ (s : Set E) := by
        obtain ⟨u, hu, hux⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset
          (hTs.subset hxT)
        refine ⟨u, hu, ?_⟩
        have hAu : Q (g u) = x := (hA hu).trans hux
        exact (Q.left_inv (hmap hu)).symm.trans (congrArg Q.symm hAu)
      obtain ⟨y, hyG, hyx⟩ := ccT.symm.subset ⟨hxS, aavP⟩
      exact (Q.symm.injOn (hGT hyG).2 hxQ hyx) ▸ hyG
  have mEh (x : V3) (hx : x ∈ V) : x ∈ L.boundary ℝ ↔ x ∈ T.space ∧ x ∈ M.space := by
    rw [← bYH x (interior_subset hx.1.2), ← r7 x hx.2.1]
    constructor
    · exact fun hxL => hLG hxL
    · exact fun hxG => hLC.symm.subset (qPx.subset ⟨hxG, hx.1.1⟩)
  have abp : ∀ w ∈ L.boundary ℝ, ∀ U : Set V3, IsOpen U → w ∈ U →
      ∃ B : Qa V3 C3,
        w ∈ B.source ∧ B.source ⊆ U ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, x ∈ T.space ↔ (B x).1.1 = 0 := by
    intro w hw U hU hwU
    obtain ⟨B, hwB, hBU, hBw, hB, hBi, hBS, hBT⟩ :=
      bbo w ⟨hLG hw, cLL hw⟩ (U ∩ interior J.space)
        (hU.inter isOpen_interior) ⟨hwU, hLJ hw⟩
    refine ⟨B, hwB, hBU.trans inter_subset_left, hBw, hB, hBi, ?_, ?_⟩
    · intro x hx
      exact (bYH x (interior_subset (hBU hx).2)).symm.trans (hBS x hx)
    · simpa only [hTs] using hBT
  obtain ⟨l, sigma, aUT, gRx, hInt, dgf, a4l, aIK, a5l, bYF⟩ :=
    (sS i).qNt Q hQ T M hT fT f50 L hL hLi R hR hRi
      hd hdS aNN hV hLV (fun _ hx => hx.2.1) aavO mEh abp
  refine ⟨l, sigma, aUT, fun x hx => ⟨(gRx hx).2.1, (gRx hx).2.2.1⟩,
    hInt, (by simpa only [hTs] using dgf), ?_, a4l, aIK, a5l, bYF, ?_⟩
  · intro x
    exact (bb2 (sigma x) (gRx x.property)).trans (a4l x)
  · intro j hji
    apply (aavM j hji).mono_left
    rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact (gRx hz).2.2.2
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQz
    {E X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe E] [Qb X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    {S : Set X}
    (kO : Disjoint S (g '' K.vertices))
    (arx : ∀ s, a4S (Q s) S g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4) :
    ∃ G : SimplicialComplex ℝ E, G.faces.Finite ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      G.space ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∧
      g '' G.space = S ∩ (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ∧
      (∀ a ∈ G.faces, ∃ s : K.acf 3, s.1 ⊆ t ∧
        convexHull ℝ (a : Set E) ⊆ convexHull ℝ (s.1 : Set E)) ∧
      ∀ p : G.vertices, (G.lJ.pZ.neighborSet p).ncard = 2 := by
  classical
  let F := {s : K.acf 3 // s.1 ⊆ t}
  let := K.bwK hK 3
  have c4U (s : F) : convexHull ℝ (s.1.1 : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
    apply (K.indep ht).bGV
    exact Finset.ssubset_iff_subset_ne.mpr ⟨s.2, fun heq => by
      have h := congrArg Finset.card heq
      rw [s.1.2.2, ht4] at h
      omega⟩
  have hcover : intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
      ⋃ s : F, convexHull ℝ (s.1.1 : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨v, hv, hxv⟩ := ((K.indep ht).bYE
        (K.nonempty_of_mem_faces ht) x).mp hx
      have hc : (t.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, ht4]
      have n8 : t.erase v ∈ K.faces := K.down_closed ht (Finset.erase_subset _ _)
        (Finset.card_pos.mp (by omega))
      exact mem_iUnion.mpr ⟨⟨⟨t.erase v, n8, hc⟩, Finset.erase_subset _ _⟩, hxv⟩
    · exact iUnion_subset c4U
  choose γ hγ d r hdis aar hsub awT using fun s : F =>
    (arx s.1).qWx K g hgi s.1.2.1
      (Q s.1) (A s.1) (hmap s.1) (hA s.1)
  let : ∀ s, Finite (γ s) := hγ
  let D : (Σ s, γ s) → Set E := fun z => d z.1 z.2
  let R : (Σ s, γ s) → Set E := fun z => r z.1 z.2
  obtain ⟨G, hG, hGs, hdim, q7⟩ := Set.mKn D R
    (fun z => (awT z.1 z.2).1)
  have aBz (z : Σ s, γ s) : D z ⊆ convexHull ℝ (z.1.1.1 : Set E) :=
    fun _ hx => hsub z.1 (mem_iUnion.mpr ⟨z.2, hx⟩)
  have hGF : G.space ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
    rw [hGs]
    exact iUnion_subset (fun z => (aBz z).trans (c4U z.1))
  refine ⟨G, hG, hdim, hGF, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyF := hGF hy
      obtain ⟨z, hz⟩ := mem_iUnion.mp (hGs.subset hy)
      exact ⟨((aar z.1).subset
        ⟨y, mem_iUnion.mpr ⟨z.2, hz⟩, rfl⟩).1, mem_image_of_mem g hyF⟩
    · rintro ⟨hxS, y, hy, hyx⟩
      obtain ⟨s, hys⟩ := mem_iUnion.mp (hcover.subset hy)
      obtain ⟨z, hz, hzx⟩ := (aar s).symm.subset ⟨hxS, y, hys, hyx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact ⟨z, hGs.symm.subset (mem_iUnion.mpr ⟨⟨s, i⟩, hi⟩), hzx⟩
  · intro a ha
    obtain ⟨z, hz⟩ := q7 a ha
    exact ⟨z.1.1, z.1.2, hz.trans (aBz z)⟩
  · obtain ⟨hi, he⟩ := aaQA K g hgi kO ht ht4 γ d r
      hdis aar hsub (fun s i => (awT s i).2.1)
    exact mKo D R (fun z => (awT z.1 z.2).1)
      hi he G hG hdim hGs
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
theorem ab32
    {ι : Type*} {e : ι → Qa X0 V3}
    (phi : C(H0, H0)) {R : Set X0} (hI : alo e R)
    {u v : ℝ} {a b : C0}
    (he : j3 e (R ∩ aau phi ⁻¹'
      AddCircle.nV p u v))
    (cW : frontier (R ∩ aau phi ⁻¹'
        AddCircle.nV p u v) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p u v) ∩
        frontier R) ∪
        ((R ∩ aau phi ⁻¹' {a}) ∪
          (R ∩ aau phi ⁻¹' {b})))
    (aqt : ∀ theta ∈ ({a, b} : Set C0),
      ∀ x ∈ R ∩ aau phi ⁻¹' {theta},
        (connectedComponentIn (R ∩ aau phi ⁻¹' {theta}) x ∩
          frontier R).Nonempty) :
    alo e (R ∩ aau phi ⁻¹'
      AddCircle.nV p u v) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let F : Bool → Set X0 := fun side =>
    R ∩ aau phi ⁻¹' {if side then b else a}
  let M (i : Σ side : Bool, F side) := connectedComponentIn (F i.1) i.2
  have a3u (i : Σ side : Bool, F side) : M i ⊆ frontier
      (R ∩ aau phi ⁻¹' AddCircle.nV p u v) := by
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
theorem ab33
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    (phi : C(H0, H0)) {R : Set X0} (hI : alo e R) {a b : ℝ}
    (aJO : ∀ side : Bool,
      let N := R ∩ aau phi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    (aqt : ∀ theta ∈ ({a, b} : Set ℝ),
      ∀ x ∈ R ∩ aau phi ⁻¹' {(theta : C0)},
        (connectedComponentIn (R ∩ aau phi ⁻¹' {(theta : C0)}) x ∩
          frontier R).Nonempty) :
    ∀ side : Bool, alo e (R ∩ aau phi ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)) := by
  intro side
  apply ab32 phi hI
    (aJO side).1 (aJO side).2
  intro theta lX
  rcases lX with rfl | rfl
  · exact aqt a (Or.inl rfl)
  · exact aqt b (Or.inr rfl)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry
open AbstractSimplicialComplex
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "V3" => (Fin 3 → ℝ)
theorem abYn
    {ι : Type*} (e : ι → Qa X E3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E3) :
    ∃ label : ∀ i, LocallyConstant (e i).source buv,
      ∀ i j (x : X) (hi : x ∈ (e i).source) (hj : x ∈ (e j).source),
        (label j ⟨x, hj⟩).val =
          a8o e he i j ⟨x, hi, hj⟩ * (label i ⟨x, hi⟩).val := by
  let h := (Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))
  let : T2Space X := h.isEmbedding.t2Space
  let : LocallyCompactSpace X := h.isOpenEmbedding.locallyCompactSpace
  obtain ⟨O⟩ := abYk
  exact iZZ O bTC e he
theorem abYo
    {ι : Type*} (e : ι → Qa X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3) :
    ∃ label : ∀ i, LocallyConstant (e i).source buv,
      ∀ i j (x : X) (hi : x ∈ (e i).source) (hj : x ∈ (e j).source),
        (label j ⟨x, hj⟩).val =
          a8o e he i j ⟨x, hi, hj⟩ * (label i ⟨x, hi⟩).val := by
  let a : V3 ≃ᴬ[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousAffineEquiv
  let q (i : ι) := (e i).transHomeomorph a.toHomeomorph
  have hq := gcZ e he a
  obtain ⟨label, agN⟩ := abYn q hq
  refine ⟨label, ?_⟩
  intro i j x hi hj
  have h := agN i j x hi hj
  rw [iZ0 e he a i j ⟨x, hi, hj⟩] at h
  exact h
open PreAbstractSimplicialComplex.afK
theorem abYp
    {E ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe E]
    (e : ι → Qa X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K) (hA : A.faces.Finite)
    (g : E → X) (N : Set X) (hg : ContinuousOn g A.space)
    (hgi : InjOn g K.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ D : Qa X V3,
      (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N ↔ 0 ≤ ell (D y))) :
    ∃ (number : E → ℕ) (sign : Finset E → ZMod 2), InjOn number A.vertices ∧
      ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
        ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
          (sign t + aqM number t s) +
            (sign u + aqM number u s) = 1 := by
  let charts := {D : Qa X V3 |
    ∀ i, (e i).symm.trans D ∈ jz V3}
  let q : charts → Qa X V3 := Subtype.val
  have hq : ∀ H D, (q H).symm.trans (q D) ∈ jz V3 :=
    fun H D => e1u e hcover lV H D H.property D.property
  obtain ⟨label, agN⟩ := abYo q hq
  let f (H : charts) : C({z : A.space | g z ∈ H.val.source}, H.val.source) :=
    ⟨fun z => ⟨g z.val, z.property⟩,
      (hg.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun z => z.val.property)).subtype_mk _⟩
  let labels (H : charts) := LocallyConstant.comap (f H) (label H)
  obtain ⟨number, sign, hsign⟩ :=
    fvq e K A hAK hA g N hgi cW ac6
      hq labels (fun H D z hH hD => agN H D (g z) hH hD)
  exact dO.gUq A number sign hsign
theorem abYq
    {E ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe E]
    (e : ι → Qa X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (g : E → X) (N : Set X) (hg : e5 e g K.space)
    (hgi : InjOn g K.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ D : Qa X V3,
      (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N ↔ 0 ≤ ell (D y)))
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space)
    (C : A.lJ.pZ.ConnectedComponent)
    (x : (A.abX C).space)
    [IsCyclic (FundamentalGroup (A.abX C).space x)] :
    Nonempty (oG e (g '' (A.abX C).space)) := by
  classical
  let h := (Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))
  let : T2Space X := h.isEmbedding.t2Space
  let J := A.abX C
  have hJ : J.faces.Finite := hK.subset ((A.aqj C).trans hAK)
  let : Fintype J.vertices := (J.asy hJ).fintype
  have hJK : J ≤ K := (A.aqj C).trans hAK
  have hJs : J.space ⊆ K.space := SimplicialComplex.zV hJK
  obtain ⟨number, sign, aBt, hcancel⟩ :=
    abYp e hcover lV K J hJK hJ g N
      (hg.continuousOn.mono hJs) hgi
      (fun _ hz => cW (SimplicialComplex.zV (A.aqj C) hz))
      ac6
  have dgF : ∀ s ∈ J.faces, ∃ t ∈ J.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := A.ehs C hpure s hs
    exact ⟨t, ht, htc, hst⟩
  have m80 : ∀ p ∈ J.vertices, IsConnected (J.link p).space := by
    intro p hp
    rw [← J.aYo, A.cVQ C hp]
    exact abz p (A.aqj C hp)
  have iZ1 : ∀ s ∈ J.faces, s.card = 2 →
      {t : Finset E | t ∈ J.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hsc
    rw [A.cEA C hs 3]
    exact k9 s (A.aqj C hs) hsc
  have hcount := J.ro5 hJ dgF
    (A.bD4 C).isConnected (by intro p hp; convert! m80 p hp)
    iZ1 number aBt sign (by convert! hcancel) x
  rw [SimplicialComplex.dut] at hcount
  apply iXp K A hK hAK hg hgi
    hpure k9 abz C
  change Nat.card J.vertices + Nat.card (Triangle J.lJ.toPreAbstractSimplicialComplex) =
    Nat.card (Edge J.lJ.toPreAbstractSimplicialComplex) + 2
  omega
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
  {P : d0l T} {p : (T.marked 2).vertices}
open Classical in
theorem kpE.iW0 (F : kpE P p) :
    ∃ H : (T.apH {(p : T.index → ℝ × V3)} ×ˢ I :
        Set ((T.index → ℝ × V3) × ℝ)) ≃ₜ T.ad3 {(p : T.index → ℝ × V3)},
      H.f8 ∧
      (∀ (x : T.index → ℝ × V3) (hx : x ∈ T.apH {(p : T.index → ℝ × V3)}),
        (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : T.index → ℝ × V3) = x) ∧
      (∀ (x : (T.index → ℝ × V3) × ℝ)
        (hx : x ∈ (T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I),
        (H ⟨x, ⟨(T.duV p).1 hx.1, hx.2⟩⟩ : T.index → ℝ × V3) = F.map x) ∧
      ∀ x : (T.apH {(p : T.index → ℝ × V3)} ×ˢ I :
          Set ((T.index → ℝ × V3) × ℝ)),
        (H x : T.index → ℝ × V3) ∈ (T.marked 1).space ↔
          (x : (T.index → ℝ × V3) × ℝ).1 ∈ (T.marked 1).space := by
  classical
  let E := T.index → ℝ × V3
  let B := T.apH {(p : E)}
  let N := T.ad3 {(p : E)}
  let Q := T.ak6 {(p : E)}
  let q := Q ∩ (T.marked 2).space
  let h := T.height p
  let Np := N ∩ {x | 0 ≤ h x}
  let Nm := N ∩ {x | h x ≤ 0}
  let Sp := (Q ∩ {x | 0 ≤ h x}) ∪ B
  let Sm := (Q ∩ {x | h x ≤ 0}) ∪ B
  have hB : c8 (ℝ × ℝ) B q := T.duV p
  have hQN : Q ⊆ N := by
    have hq : Q = (((T.aiQ p).link p).space ∩ (T.marked 0).space) ∪
        ((T.aiQ p).space ∩ (T.marked 1).space) := by
      dsimp only [Q, aoJ.ak6]
      rw [Finset.centroid_singleton]
      rfl
    rw [hq]
    rintro x (hx | hx)
    · have ace : (T.aiQ p).link p ≤ T.aiQ p := fun _ hs => hs.1
      exact ⟨SimplicialComplex.zV ace hx.1, hx.2⟩
    · exact ⟨hx.1, T.m9h hx.2⟩
  have hbase : B = N ∩ (T.marked 2).space := rfl
  have dhD (x : E) (hx : x ∈ N) : x ∈ B ↔ h x = 0 := by
    have he := T.cpQ p (Finset.mem_singleton_self _) hx
    rw [hbase]
    exact (and_iff_right hx).trans he.symm
  have kS (x : E × ℝ) (hx : x ∈ q ×ˢ I) : F.map x ∈ B ↔ x.2 = 0 := by
    rw [dhD _ (hQN (F.inside hx))]
    constructor
    · intro he
      exact le_antisymm ((F.negative x hx).mp he.le) ((F.positive x hx).mp he.ge)
    · intro ht
      exact le_antisymm ((F.negative x hx).mpr ht.le) ((F.positive x hx).mpr ht.ge)
  obtain ⟨a5s, aKQ⟩ := T.fwZ p
    (T.weight (T.aS5 p)) (T.fyh (T.aS5 p))
  change c8 C3 Np Sp at a5s
  change (Sp \ B).Nonempty at aKQ
  have fvC := T.fwZ p
    (-T.weight (T.aS5 p)) (neg_ne_zero.mpr (T.fyh (T.aS5 p)))
  have iW5 : c8 C3 Nm Sm ∧ (Sm \ B).Nonempty := by
    simpa only [Nm, Sm, h, B, N, Q, aoJ.height,
      neg_mul, neg_nonneg] using fvC
  obtain ⟨iW6, dfj⟩ := iW5
  have aeB : q ×ˢ I+ ⊆ q ×ˢ I := fun _ hx =>
    ⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩
  obtain ⟨K, hK, hKs, _⟩ := F.afd
  let a : (E × ℝ) →ᵃ[ℝ] ℝ :=
    -(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap.toAffineMap
  obtain ⟨L, hL, hLs⟩ := K.bKa hK {a}
  have bQL : L.space = q ×ˢ I+ := by
    rw [hLs, hKs]
    ext x
    simp only [Finset.mem_singleton, forall_eq, mem_inter_iff, mem_prod, mem_Icc]
    change (((x.1 ∈ q ∧ -1 ≤ x.2 ∧ x.2 ≤ 1) ∧ -x.2 ≤ 0) ↔
      (x.1 ∈ q ∧ 0 ≤ x.2 ∧ x.2 ≤ 1))
    constructor
    · exact fun hx => ⟨hx.1.1, neg_nonpos.mp hx.2, hx.1.2.2⟩
    · exact fun hx => ⟨⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩,
        neg_nonpos.mpr hx.2.1⟩
  have hFp : fF F.map (q ×ˢ I+) := by
    rw [← bQL]
    exact F.afd.restrict L hL (bQL.subset.trans aeB)
  let r : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hr : fF r (q ×ˢ I+) :=
    ⟨L, hL, bQL, L.wY r⟩
  have aLk : MapsTo r (q ×ˢ I+) (q ×ˢ I) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change -x.2 ∈ I
    constructor <;> linarith [hx.2.1, hx.2.2]
  let Fm := F.map ∘ r
  have hFm : fF Fm (q ×ˢ I+) := F.afd.comp hr aLk
  have him : InjOn Fm (q ×ˢ I+) := by
    intro x hx y hy he
    have he' := F.injective (aLk hx) (aLk hy) he
    change (x.1, -x.2) = (y.1, -y.2) at he'
    have fO := congrArg (fun z : E × ℝ => z.1) he'
    have kJ := congrArg (fun z : E × ℝ => z.2) he'
    exact Prod.ext fO (neg_injective kJ)
  have iW7 : MapsTo F.map (q ×ˢ I+) Sp := by
    intro x hx
    exact Or.inl ⟨F.inside (aeB hx), (F.positive x (aeB hx)).mpr hx.2.1⟩
  have dSu : MapsTo Fm (q ×ˢ I+) Sm := by
    intro x hx
    exact Or.inl ⟨F.inside (aLk hx),
      (F.negative (r x) (aLk hx)).mpr (neg_nonpos.mpr hx.2.1)⟩
  have iW8 (x : E) (hx : x ∈ q) : Fm (x, 0) = x := by
    change F.map (x, -(0 : ℝ)) = x
    rw [neg_zero]
    exact F.central x hx
  have iW9 (x : E × ℝ) (hx : x ∈ q ×ˢ I+) : Fm x ∈ B ↔ x.2 = 0 := by
    change F.map (r x) ∈ B ↔ x.2 = 0
    rw [kS _ (aLk hx)]
    change -x.2 = 0 ↔ x.2 = 0
    exact neg_eq_zero
  obtain ⟨HP, hHP, fw0, iXa, _, _⟩ := a5s.fuq hB
    subset_union_right aKQ F.map hFp (F.injective.mono aeB) iW7 F.central
    (fun x hx => kS x (aeB hx))
  obtain ⟨HM, hHM, iXb, iXc, _, _⟩ := iW6.fuq hB
    subset_union_right dfj Fm hFm him dSu iW8 iW9
  have nZ : Nm ∩ Np = B := by
    ext x
    constructor
    · intro hx
      exact (dhD x hx.1.1).mpr (le_antisymm hx.1.2 hx.2.2)
    · intro hx
      have hxN := (hbase.subset hx).1
      have hz := (dhD x hxN).mp hx
      exact ⟨⟨hxN, hz.le⟩, hxN, hz.ge⟩
  have hcover : Nm ∪ Np = N := by
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      exact (le_total (h x) 0).elim (fun hz => Or.inl ⟨hx, hz⟩)
        (fun hz => Or.inr ⟨hx, hz⟩)
  obtain ⟨H, hH, cWw, cV0⟩ :=
    hB.m1n HM HP hHM hHP iXb fw0 nZ hcover
  have hcenter (x : E) (hx : x ∈ B) :
      (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x :=
    (cWw                   (x, 0) ⟨hx, le_rfl, zero_le_one⟩).trans (fw0 x hx)
  have kH (x : E × ℝ) (hx : x ∈ q ×ˢ I) :
      (H ⟨x, ⟨hB.1 hx.1, hx.2⟩⟩ : E) = F.map x := by
    by_cases ht : 0 ≤ x.2
    · exact (cWw x ⟨hB.1 hx.1, ht, hx.2.2⟩).trans
        (iXa x ⟨hx.1, ht, hx.2.2⟩)
    · have ht' : x.2 ≤ 0 := (lt_of_not_ge ht).le
      have hy : (x.1, -x.2) ∈ q ×ˢ I+ :=
        ⟨hx.1, neg_nonneg.mpr ht', by linarith [hx.2.1]⟩
      have hval := (cV0 x ⟨hB.1 hx.1, hx.2.1, ht'⟩).trans
        (iXc (x.1, -x.2) hy)
      have hvalue : Fm (x.1, -x.2) = F.map x := by
        change F.map (x.1, - -x.2) = F.map x
        simp only [neg_neg, Prod.mk.eta]
      exact hval.trans hvalue
  refine ⟨H, hH, hcenter, kH, ?_⟩
  intro x
  constructor
  · intro hxF
    obtain ⟨y, hy, hyx⟩ := F.fwY ⟨(H x).property.1, hxF⟩
    have he : H ⟨y, ⟨hB.1 hy.1, hy.2⟩⟩ = H x :=
      Subtype.ext ((kH y hy).trans hyx)
    have hey : y = (x : E × ℝ) := congrArg Subtype.val (H.injective he)
    have hyF : y.1 ∈ (T.marked 1).space := (F.proper y hy).mp (hyx.symm ▸ hxF)
    exact congrArg Prod.fst hey ▸ hyF
  · intro hxF
    have hxq : (x : E × ℝ).1 ∈ q := by
      rw [show q = T.ak6 {(p : E)} ∩ (T.marked 2).space from rfl,
        T.cWy]
      exact Or.inr ⟨x.property.1, hxF⟩
    rw [kH (x : E × ℝ) ⟨hxq, x.property.2⟩]
    exact (F.proper x ⟨hxq, x.property.2⟩).mpr hxF
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU.bbC
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ P2} {j : P2 → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : wZ.m9 8 1} {W : Set s.Carrier} {ε : ℝ}
  (N : bbC step D.endpoint R wS a b W ε)
  (aq5 : D.K.space = wZ.m9 8 1)
include aq5
set_option maxHeartbeats 800000 in
theorem acyk
    (hW : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    (B : SimplicialComplex ℝ V3)
    (q7 : B.faces = (fun face ↦ face.image (N.motion.map 1)) '' N.arP.faces)
    (p : V3) (hpB : p ∈ B.space) (hpJ : p ∈ interior N.support.space)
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
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  let region : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap)
  let coord := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let param := coord ∘ N.parameter
  have u7 : K.n9 param :=
    N.bYV.postcomp coord.toContinuousLinearMap.toContinuousAffineMap
  have dYK : InjOn param K.space :=
    coord.injective.comp_injOn (N.c49.mono N.bKl.subset)
  have f8n (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior N.support.space)
      (hxR : 0 < region x) : param x ∈ interior (param '' K.space) := by
    have h := coord.toHomeomorph.image_interior (N.parameter '' K.space)
    change coord '' interior (N.parameter '' K.space) =
      interior (coord '' (N.parameter '' K.space)) at h
    have hm := mem_image_of_mem coord (N.nf6 hx hxJ hxR)
    change coord (N.parameter x) ∈ coord '' interior (N.parameter '' K.space) at hm
    rw [h] at hm
    simpa only [param, image_image, Function.comp_def] using hm
  have bt7 (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior N.support.space)
      (hxR : 0 < region x) (hx0 : ell x = 0) :
      x ∈ closure (K.space ∩ {y | 0 < ell y}) :=
    (N.rBM aq5 hW (N.bKl.subset hx) hxJ hxR hx0).1
  have hcases := q02 N.support K B hK param
    u7 dYK ell region f8n N.motion hHK
    (N.height 1) N.nf5 q7 bt7
    p hpB hpJ hpR hpzero
  rcases hcases with ⟨v, hvK, _hv0, rfl⟩ | ⟨edge, heK, he2, as4, ca4, hp⟩ | hfree
  · have hvB : N.motion.map 1 v ∈ B.vertices := by
      have hBi : B = hHK.afc (N.motion.map 1).injective.injOn := by
        ext1
        exact q7.trans (hHK.aq0 _).symm
      rw [hBi, hHK.aTS]
      exact mem_image_of_mem (N.motion.map 1) hvK
    exact N.acyi aq5 hW B q7
      (N.motion.map 1 v) hvB hpJ hpR hpzero O hO hpO
  · obtain ⟨T, hpT, hTs, aGz, aw1, hTK, ju⟩ :=
      N.acym aq5 hW B q7
        edge heK he2 as4 ca4 p hp hpJ hpR O hO hpO
    obtain ⟨T', hT's, f8u, f8v, f8w, f8x⟩ :=
      fuT B.space (fun x => (N.coordinates x).2) T aw1 hTK ju
    exact ⟨T', hT's.symm ▸ hpT, hT's.subset.trans hTs, f8u p aGz,
      f8v, f8w, f8x⟩
  · obtain ⟨T, hpT, hTs, aGz, aw1, _hTinv, hTK, ju⟩ := hfree O hO hpO
    obtain ⟨T', hT's, f8u, f8v, f8w, f8x⟩ :=
      fuT B.space ell T aw1 hTK (fun x hx => (ju x hx).symm)
    exact ⟨T', hT's.symm ▸ hpT, hT's.subset.trans hTs, f8u p aGz,
      f8v, f8w, f8x⟩
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem dvF.acxr
    {s t : Stage e S f r C} {step : Step s t} {R : Set M}
    {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    (F : Bool → Set M) (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    {D : aLz step K₀ A₀ j R (F false ∪ F true)}
    (repairs : dvF D)
    {Y : Type*} [Qb Y] (b : Bool) (u : C(Y, A₀.space))
    (gamma : C(Y, F b))
    (kN : ∀ y, (gamma y : M) = t.projection (j (u y))) :
    ∃ (gamma' : C(Y, F b)) (_eta : gamma.Homotopy gamma'),
      ∀ y, (gamma' y : M) = t.projection (repairs.composite 1 (D.endpoint (u y))) := by
  obtain ⟨G, hG, _, hzero, aKF, hfinal⟩ := repairs.nfY
  have hAK : A₀.space ⊆ D.K.space :=
    D.bh4.symm.subset.trans
      (SimplicialComplex.zV D.iQ1)
  have m9S : Continuous (fun y : Y => j (u y)) := by
    have hh := ((D.states 0).bnz.continuousOn.mono hAK).domRestrict.comp u.continuous
    change Continuous ((A₀.space.domRestrict j) ∘ u)
    simpa only [D.khp] using hh
  obtain ⟨gamma', eta, hvalue, _⟩ :=
    PoincareMT.aY.acw3 t.projection R F
      hF hopen hdis G hG hzero (fun a => (aKF a).2) b
      ⟨fun y => j (u y), m9S⟩ gamma kN
  refine ⟨gamma', eta, ?_⟩
  intro y
  exact (hvalue y).trans (congrArg t.projection (congrFun hfinal (u y)).symm)
theorem dvF.acxs
    {s t : Stage e S f r C} {step : Step s t} {R : Set M}
    {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    (F : Bool → Set M) (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    {D : aLz step K₀ A₀ j R (F false ∪ F true)}
    (repairs : dvF D)
    {Y Z : Type*} [Qb Y] [Qb Z]
    (b : Bool) (u : C(Y, A₀.space)) (gamma : C(Y, F b))
    (kN : ∀ y, (gamma y : M) = t.projection (j (u y)))
    (projection : C(F b, Z)) (anv : ¬ (projection.comp gamma).Nullhomotopic) :
    ∃ (gamma' : C(Y, F b)) (_eta : gamma.Homotopy gamma'),
      (∀ y, (gamma' y : M) = t.projection (repairs.composite 1 (D.endpoint (u y)))) ∧
      ¬ (projection.comp gamma').Nullhomotopic := by
  obtain ⟨gamma', eta, hvalue⟩ :=
    repairs.acxr F hF hopen hdis b u gamma kN
  refine ⟨gamma', eta, hvalue, ?_⟩
  rintro ⟨z, hz⟩
  apply anv
  exact ⟨z, (ContinuousMap.Homotopic.comp (.refl projection) ⟨eta⟩).trans hz⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.cjy
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : D.K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjy step D.K D.endpoint R a b W ε)
theorem iUh
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.fixed.space) (hvJ : v ∈ interior N.support.space)
    (aom : (N.coordinates v).2 = 0) :
    v ∈ closure (N.arP.space ∩ {z | 0 < (N.coordinates z).2}) ∧
      v ∈ closure (N.arP.space ∩ {z | (N.coordinates z).2 < 0}) := by
  obtain ⟨H, a6S, bkv, _, aer, hflat⟩ :=
    N.iT0 hW hv hvJ aom
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have a58 := N.arP.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have bKh : aDF.space = shift '' N.arP.space :=
    a58.akX shift.injective.injOn
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  have ajv := eCH aDF height
    (N.coordinates.symm ((0, 0), 1))
    (by change (N.coordinates (N.coordinates.symm ((0, 0), 1))).2 = 1
        rw [N.coordinates.apply_symm_apply])
    H a6S bkv hflat (fun z hz ↦ by rw [bKh]; exact aer z hz)
  have pull (test : ℝ → Prop)
      (hcl : (0 : V3) ∈ closure (aDF.space ∩ {x | test (height x)})) :
      v ∈ closure (N.arP.space ∩ {x | test ((N.coordinates x).2)}) := by
    apply _root_.mem_closure_iff.mpr
    intro O hO hvO
    obtain ⟨z, hzO, hzK, hzt⟩ := _root_.mem_closure_iff.mp hcl (shift '' O)
      (shift.toHomeomorph.isOpenMap _ hO) ⟨v, hvO, hshift⟩
    obtain ⟨x, xQ, rfl⟩ := hzO
    have hxK : x ∈ N.arP.space :=
      shift.injective.mem_set_image.mp (bKh.subset hzK)
    have e2c : test ((N.coordinates x).2) := by
      rw [← ju x]
      exact hzt
    exact ⟨x, xQ, hxK, e2c⟩
  exact ⟨pull (fun x ↦ 0 < x) ajv.1, pull (fun x ↦ x < 0) ajv.2⟩
theorem mWA
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.aH3.vertices)
    (hvJ : v ∈ interior N.support.space) (aom : (N.coordinates v).2 = 0) :
    ((N.arP.link v).space ∩ {z | (N.coordinates z).2 = 0}).ncard = 2 ∧
      (∃ z ∈ (N.arP.link v).space, 0 < (N.coordinates z).2) ∧
      ∃ z ∈ (N.arP.link v).space, (N.coordinates z).2 < 0 := by
  have hvK : v ∈ N.arP.vertices := N.cw5 hv
  have hvP : v ∈ N.fixed.space :=
    N.dJp.subset (N.aH3.vertices_subset_space hv)
  obtain ⟨H, a6S, bkv, aNc, aer, hflat⟩ :=
    N.iT0 hW hvP hvJ aom
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have a58 := N.arP.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have cIJ : aDF.faces.Finite := a58.apx shift.injective.injOn
    (N.ci7.subset N.bQ7)
  have bKh : aDF.space = shift '' N.arP.space :=
    a58.akX shift.injective.injOn
  have dt1 : (0 : V3) ∈ aDF.vertices := by
    rw [a58.aTS shift.injective.injOn]
    exact ⟨v, hvK, hshift⟩
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  have aqU (z : V3) (hz : z ∈ H.source) :
      (z ∈ aDF.space ↔ (H z).1.1 = 0) ∧ (height z = 0 ↔ (H z).2 = 0) := by
    refine ⟨?_, hflat z hz⟩
    rw [bKh]
    exact aer z hz
  have cEx := iQL aDF cIJ dt1
    height.toLinearMap H a6S bkv aNc
      (fun z hz ↦ and_congr (aqU z hz).1 (aqU z hz).2)
  have awY := eCH aDF height
    (N.coordinates.symm ((0, 0), 1))
    (by change (N.coordinates (N.coordinates.symm ((0, 0), 1))).2 = 1
        rw [N.coordinates.apply_symm_apply])
    H a6S bkv (fun z hz ↦ (aqU z hz).2) (fun z hz ↦ (aqU z hz).1)
  have ajv := aDF.f8f
    cIJ dt1 height.toLinearMap awY.1 awY.2
  have ace : (aDF.link 0).space = shift '' (N.arP.link v).space := by
    have h := a58.blI shift.injective.injOn hvK
    change (aDF.link (shift v)).space = shift '' (N.arP.link v).space at h
    simpa only [hshift] using h
  have aUI : shift '' ((N.arP.link v).space ∩
      {z | (N.coordinates z).2 = 0}) =
      (aDF.link 0).space ∩ {z | height z = 0} := by
    rw [ace]
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨mem_image_of_mem shift hz, (ju z).trans hz0⟩
    · rintro ⟨⟨z, hz, rfl⟩, hz0⟩
      exact ⟨z, ⟨hz, (ju z).symm.trans hz0⟩, rfl⟩
  change ((aDF.link 0).space ∩ {z | height z = 0}).ncard = 2 at cEx
  rw [← aUI, shift.injective.injOn.ncard_image] at cEx
  obtain ⟨⟨u, hu, hupos⟩, v', hv', ceM⟩ := ajv
  obtain ⟨u', hu', rfl⟩ := ace.subset hu
  obtain ⟨v'', hv'', rfl⟩ := ace.subset hv'
  exact ⟨cEx, ⟨u', hu', by
    calc
      0 < height (shift u') := hupos
      _ = (N.coordinates u').2 := ju u'⟩,
    v'', hv'', by
      calc
        (N.coordinates v'').2 = height (shift v'') := (ju v'').symm
        _ < 0 := ceM⟩
end Geometry.aaU.cjy
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem acrw
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (mark : Bool → Set X)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hmark : ∀ b, mark b ⊆ frontier R)
    (xO : ∀ b y, y ∈ mark b → connectedComponentIn (frontier R) y = mark b)
    {f g : P2 → X} (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann)
    (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (hfl : ∀ x ∈ Ann, f x ∈ mark false ↔ depth 8 x = -1)
    (hfu : MapsTo f (Ann ∩ Last) (mark true))
    (p : X) (hp : ((f '' Ann) ∩ (g '' Ann)) ∩ mark false = {p})
    (fq : ∀ x ∈ frontier Ann, g x ∈ f '' Ann →
      ∃ C : aes e (f '' Ann) (g '' Ann) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) :
    ∃ (k : P2 → X) (q : X),
      e5 e k Ann ∧ InjOn k Ann ∧ MapsTo k Ann R ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ mark false ↔ depth 8 x = -1) ∧
      MapsTo k (Ann ∩ Last) (mark true) ∧
      ((k '' Ann) ∩ (g '' Ann)) ∩ mark false = {q} ∧
      (∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
        ∃ C : aes e (g '' Ann) (k '' Ann) (k x) true,
          (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
          ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0) ∧
      ∀ x ∈ Ann \ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) false) := by
  classical
  obtain ⟨K, hK, hKs⟩ := duB
  have hfK : e5 e f K.space := hKs.symm ▸ hf
  have hgK : e5 e g K.space := hKs.symm ▸ hg
  have rz4 : InjOn f K.space := hKs.symm ▸ hfi
  have fY4 : ∀ x ∈ K.space, g x ∈ frontier R → g x ∈ f '' K.space →
      ∃ C : aes e (f '' K.space) (g '' K.space) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2 := by
    rw [hKs]
    exact fun x hx hxR => fq x ((hgp x hx).mp hxR)
  obtain ⟨a, iPz, ha, haT, idU⟩ := acrx
    K K hK hK hKs hfK.continuousOn rz4 hgK.continuousOn
    (fun x hx => hfp x (hKs.subset hx)) (by
      intro b z
      cases b
      · exact (hfl _ (ab3 false z).property).mpr (bcZ false z)
      · exact hfu ⟨(ab3 true z).property, bcZ true z⟩) fY4
  have iW4 := hp.symm.subset (mem_singleton p)
  have nZ : ((f '' K.space) ∩ (g '' frontier Ann)).Nonempty := by
    obtain ⟨x, hx, hxp⟩ := iW4.1.2
    exact ⟨p, hKs.symm ▸ iW4.1.1, x,
      (hgp x hx).mp (hxp.symm ▸ hmark false iW4.2), hxp⟩
  obtain ⟨H, k, hk, hki, hkR, hkp, brK, _, _, hHT, hHR, auH, hkb, kr9, _⟩ :=
    acry hcover he K K hK hK hKs
      hfK hgK rz4 (hKs.symm ▸ hgi) R (hKs.symm ▸ hfR) (hKs.symm ▸ hgR)
      (by simpa only [hKs] using hfp) (fun x hx => hgp x (hKs.subset hx))
      (hKs.symm ▸ acrz)
      (by rw [hKs]; exact fq) nZ idU haT
  have rz5 (b : Bool) : H ⁻¹' mark b = mark b :=
    acrA H hHR (ha b).2
      (xO b (a b) (iPz b)) (auH (mem_range_self b))
  have acrB : e5 e k Ann := hKs ▸ hk
  have i2E : ∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann := by simpa only [hKs] using hkp
  have rz6 : EqOn k (H ∘ f) (Ann ∩ frontier Ann) := by simpa only [hKs] using brK
  have rz7 (b : Bool) : ∀ x ∈ Ann, k x ∈ mark b ↔ f x ∈ mark b :=
    acrC H (hmark b) (rz5 b) hfp i2E rz6
  have acrD : H ⁻¹' (g '' Ann) = g '' Ann := by simpa only [hKs] using hHT
  have acrE : ((k '' Ann) ∩ (g '' Ann)) ∩ mark false = {H p} := by
    rw [acrF H (hmark false) (rz5 false)
      acrD hfp i2E rz6, hp, image_singleton]
  have acrG : ∀ x ∈ frontier Ann, g x ∈ k '' Ann →
      ∃ C : aes e (k '' Ann) (g '' Ann) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2 := by
    rw [hKs] at hkb
    exact hkb
  refine ⟨k, H p, acrB, hKs ▸ hki, hKs ▸ hkR, i2E,
    (fun x hx => (rz7 false x hx).trans (hfl x hx)),
    (fun x hx => (rz7 true x hx.1).mpr (hfu hx)), acrE, ?_, ?_⟩
  · intro x hx hxg
    obtain ⟨y, hy, hyx⟩ := hxg
    have gZg := (hgp y hy).mp (hyx.symm ▸ (i2E x hx.1).mpr hx.2)
    obtain ⟨C, hC⟩ := acrG y gZg (hyx.symm ▸ mem_image_of_mem k hx.1)
    rw [← hyx]
    exact C.ftG hC (C.f60 hC)
  · intro x hx hxg
    obtain ⟨y, hy, hyx⟩ := hxg
    have aB5 : y ∈ interior Ann := by
      by_contra hn
      have gZg : y ∈ frontier Ann := ⟨subset_closure hy, hn⟩
      exact hx.2 ((i2E x hx.1).mp (hyx ▸ (hgp y hy).mpr gZg))
    rw [hKs] at kr9
    obtain ⟨C⟩ := kr9 y aB5 (hyx.symm ▸ mem_image_of_mem k hx.1)
    rw [← hyx]
    exact ⟨C.swap⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
theorem d0l.iWF (P : d0l T)
    (p : (T.marked 2).vertices)
    (ah0 : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) :
    Nonempty (rp5 P p) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let A := T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space
  let F := (T.aiQ p).space ∩ (T.marked 1).space
  let Q := F ∩ ((T.aiQ p).link p).space
  obtain ⟨a, ha, hA, hf, hzero, ajO⟩ := T.iWC p ah0
  have haA (i : Bool) : a i ∈ A := by
    apply hA.1
    cases i <;> simp
  have haQ (i : Bool) : a i ∈ Q := by
    apply (ajO.symm.subset ?_).1
    cases i <;> simp
  have bOz (i : Bool) : ∃ s : Finset (T.index → ℝ × V3),
      s ∈ (T.marked 2).faces ∧ s ∈ (T.marked 1).faces ∧
      (p : T.index → ℝ × V3) ∈ s ∧ s.card = 2 ∧ s.centroid ℝ id = a i :=
    (T.fwR p ah0 (a i)).mp
      ⟨haA i, (haQ i).2⟩
  choose s hsD hsF hps hsc hsa using bOz
  have bjQ (i : Bool) : 2 ≤ (s i).card := by rw [hsc i]
  have bEj (i : Bool) : a i ∈ T.apH (s i) := by
    rw [← hsa i]
    have hxD : (s i).centroid ℝ id ∈ (T.marked 2).space :=
      (T.marked 2).convexHull_subset_space (hsD i)
        ((s i).centroid_mem_convexHull ((T.marked 2).nonempty_of_mem_faces (hsD i)))
    exact ⟨⟨(T.ambient.m6 (s i)).vertices_subset_space
      (T.ambient.blJ (T.arG 2 (hsD i))),
      T.fyk hxD⟩, hxD⟩
  let fiber : Bool → ℝ → (T.index → ℝ × V3) := fun i t => P.map (s i) (a i, t)
  have hI := aa2 (show (-1 : ℝ) < 1 by norm_num)
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  have aiS (i : Bool) : fF (fiber i) I := by
    let f : ℝ →ᴬ[ℝ] (T.index → ℝ × V3) × ℝ :=
      (ContinuousAffineMap.const ℝ ℝ (a i)).prod (ContinuousAffineMap.id ℝ ℝ)
    have m1g : fF f I := ⟨K, hK, hKI, K.wY f⟩
    exact (P.afd (s i) (hsD i) (bjQ i)).comp m1g
      (fun _ ht => ⟨bEj i, ht⟩)
  have hfi (i : Bool) : InjOn (fiber i) I := by
    intro x hx y hy he
    exact congrArg Prod.snd
      (P.injective (s i) (hsD i) (bjQ i) ⟨bEj i, hx⟩ ⟨bEj i, hy⟩ he)
  have hfa (i : Bool) : fiber i 0 = a i :=
    P.central (s i) (hsD i) (bjQ i) (a i) (bEj i)
  have aNM (i : Bool) : fiber i '' I = T.ad3 (s i) ∩ (T.marked 1).space := by
    change (fun t => P.map (s i) (a i, t)) '' I = _
    rw [← hsa i]
    exact P.bM0 (s i) (hsD i) (hsc i) (hsF i)
  have hfQ (i : Bool) : fiber i '' I ⊆ Q := by
    intro x hx
    have hxR := (aNM i).subset hx
    have dtq := T.e3W p (hsD i) (hsc i) (hps i) hxR.1.1
    have hxN : x ∈ (T.aiQ p).space :=
      SimplicialComplex.zV
        (show (T.aiQ p).link p ≤ T.aiQ p from fun _ ht => ht.1) dtq
    exact ⟨⟨hxN, hxR.2⟩, dtq⟩
  have hdis : Disjoint (fiber false '' I) (fiber true '' I) := by
    apply disjoint_left.mpr
    rintro y ⟨t, ht, hty⟩ ⟨u, hu, huy⟩
    have hy0 : y ∈ T.ad3 (s false) :=
      (P.image_eq _ (hsD false) (bjQ false)).subset
        ⟨(a false, t), ⟨bEj false, ht⟩, hty⟩
    have hy1 : y ∈ T.ad3 (s true) :=
      (P.image_eq _ (hsD true) (bjQ true)).subset
        ⟨(a true, u), ⟨bEj true, hu⟩, huy⟩
    obtain ⟨x, hx, hxy⟩ :=
      (P.cEu _ (hsD false) (bjQ false) _ (hsD true) (bjQ true)).symm.subset
        ⟨hy0, hy1⟩
    have hx0 : x = (a false, t) :=
      P.injective _ (hsD false) (bjQ false) ⟨hx.1.1, hx.2⟩ ⟨bEj false, ht⟩
        (hxy.trans hty.symm)
    have hx1 : x = (a true, u) :=
      P.injective _ (hsD true) (bjQ true) ⟨hx.1.2, hx.2⟩ ⟨bEj true, hu⟩
        ((P.agrees _ (hsD false) (bjQ false) _ (hsD true) (bjQ true) x hx).symm.trans
          (hxy.trans huy.symm))
    exact ha (congrArg Prod.fst (hx0.symm.trans hx1))
  have hfpos (i : Bool) (t : ℝ) (ht : t ∈ I) :
      0 ≤ T.height p (fiber i t) ↔ 0 ≤ t :=
    P.positive _ (hsD i) (bjQ i) p (hps i) (a i, t) ⟨bEj i, ht⟩
  have hfneg (i : Bool) (t : ℝ) (ht : t ∈ I) :
      T.height p (fiber i t) ≤ 0 ↔ t ≤ 0 :=
    P.negative _ (hsD i) (bjQ i) p (hps i) (a i, t) ⟨bEj i, ht⟩
  obtain ⟨H, hH, hH0, hHF, hHQ, hHP, hHM⟩ :=
    afP.gWy a
      (T.iWA p ah0) hA ha (T.height p) hf hzero ajO
      fiber aiS hfi hfa hfQ hdis hfpos hfneg
  obtain ⟨g, hg, hgH⟩ := hH
  have bVa (x : T.index → ℝ × V3) (hx : x ∈ A) :
      x ∈ ((T.aiQ p).link p).space ↔ x ∈ ({a false, a true} : Set (T.index → ℝ × V3)) := by
    have hz := hzero.symm.subset hx
    constructor
    · exact fun hl => ajO.subset ⟨⟨hz.1, hl⟩, hz.2⟩
    · exact fun he => (ajO.symm.subset he).1.2
  refine ⟨{
    map := g
    afd := hg
    injective := ?_
    image_eq := ?_
    central := ?_
    rim := ?_
    positive := ?_
    negative := ?_
    dYB := ?_ }⟩
  · intro x hx y hy he
    have heH : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hgH ⟨x, hx⟩).trans (he.trans (hgH ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective heH)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hgH ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro hy
      refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hgH, H.apply_symm_apply]
  · intro x hx
    exact (hgH ⟨(x, 0), hx, by norm_num⟩).symm.trans (hH0 ⟨x, hx⟩)
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    have hmem : (H ⟨x, hx⟩ : T.index → ℝ × V3) ∈ ((T.aiQ p).link p).space ↔
        (H ⟨x, hx⟩ : T.index → ℝ × V3) ∈ Q :=
      (and_iff_right (H ⟨x, hx⟩).property).symm
    exact hmem.trans ((hHQ ⟨x, hx⟩).trans (or_congr (bVa x.1 hx.1).symm Iff.rfl))
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    exact hHP ⟨x, hx⟩
  · intro x hx
    rw [← hgH ⟨x, hx⟩]
    exact hHM ⟨x, hx⟩
  · intro t htD htF hpt htc v hv
    have j6 := (T.fwR p ah0
      (t.centroid ℝ id)).mpr ⟨t, htD, htF, hpt, htc, rfl⟩
    have he := (bVa _ j6.1).mp j6.2
    have aas (i : Bool) (hi : t.centroid ℝ id = a i) :
        g (t.centroid ℝ id, v) = P.map t (t.centroid ℝ id, v) := by
      have hts : t = s i := by
        have h : (⟨t, T.arG 2 htD⟩ : T.ambient.faces) =
            ⟨s i, T.arG 2 (hsD i)⟩ := T.ambient.aGt
          (show (t.centroid ℝ id) = (s i).centroid ℝ id from hi.trans (hsa i).symm)
        exact congrArg Subtype.val h
      rw [hi, ← hgH ⟨(a i, v), haA i, hv⟩]
      exact (hHF i ⟨v, hv⟩).trans (by change P.map (s i) _ = P.map t _; rw [hts])
    rcases he with he | he
    · exact aas false he
    · exact aas true he
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem acES {S : Set E} (hS : Convex ℝ S)
    (hne : (interior S).Nonempty) (hdim : 1 < Module.finrank ℝ E) (p : E) :
    IsConnected (S \ {p}) := by
  have hc : IsConnected (interior S \ {p}) := by
    simpa using (AffineSubspace.gRD
      (fun _ : Unit ↦ affineSpan ℝ ({p} : Set E))
      (fun _ ↦ by
        rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
        exact hdim) isOpen_interior hS.interior hne).isConnected
  apply hc.subset_closure (show interior S \ {p} ⊆ S \ {p} from
    fun _ hx ↦ ⟨interior_subset hx.1, hx.2⟩)
  intro x hx
  have an3 : x ∈ closure (interior S) := by
    rw [hS.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hx.1
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨y, hy, aB5⟩ := mem_closure_iff.mp an3
    (U \ {p}) (hU.sdiff isClosed_singleton) ⟨hxU, hx.2⟩
  exact ⟨y, hy.1, aB5, hy.2⟩
theorem acET [Qe E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    (hdim : 1 < Module.finrank ℝ E) {p : E} (hp : p ∈ K.vertices) :
    IsConnected (K.aaQ {p}).space := by
  have hpK : p ∈ K.space := K.vertices_subset_space hp
  have ab8 : (K.ags {p}).space ∈ 𝓝[K.space] p := by
    rw [← map_nhds_subtype_val (⟨p, hpK⟩ : K.space)]
    apply K.dto hK hp
    simp
  obtain ⟨U, hU, hpU, mGZ⟩ := mem_nhdsWithin.mp ab8
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  let S := Metric.ball p ε ∩ K.space
  have aVG : (interior S).Nonempty := by
    have a4g : p ∈ closure (interior K.space) := by
      rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure hpK
    obtain ⟨x, apn, aga⟩ := mem_closure_iff.mp a4g (Metric.ball p ε)
      Metric.isOpen_ball (Metric.mem_ball_self hε)
    refine ⟨x, ?_⟩
    simpa only [S, interior_inter, Metric.isOpen_ball.interior_eq, mem_inter_iff] using
      (And.intro apn aga)
  have hB : IsConnected (S \ {p}) :=
    acES ((convex_ball p ε).inter hcv) aVG hdim p
  have egr : S \ {p} ⊆ (K.ags {p}).space \ {p} := by
    intro x hx
    exact ⟨mGZ ⟨hball hx.1.1, hx.1.2⟩, hx.2⟩
  have iJ : insert p (S \ {p}) ∈ 𝓝[K.space] p := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hε),
      self_mem_nhdsWithin] with x apn hxK
    by_cases hxp : x = p
    · exact Or.inl hxp
    · exact Or.inr ⟨⟨apn, hxK⟩, hxp⟩
  rw [K.aYo]
  exact K.mGY hK hB egr iJ
theorem acEU [Qe E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    (hdim : Module.finrank ℝ E = 2) :
    (PreAbstractSimplicialComplex.afK.bNt
      K.toPreAbstractSimplicialComplex).Connected := by
  apply K.eCF hK
  · intro s hs
    obtain ⟨t, ht, hst, htc⟩ := K.fxg hK hcv hne hs
    exact ⟨t, ht, hst, by omega⟩
  · exact hcv.isConnected (hne.mono interior_subset)
  · intro p hp
    exact acET K hK hcv hne (by omega) hp
def atX (i : Fin 4) (r : ℝ) : ℝ × ℝ :=
  ![(r, 0), (1, r), (1 - r, 1), (0, 1 - r)] i
theorem i28 (i : Fin 4) : Function.Injective (atX i) := by
  intro r s h
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · have hh := congrArg Prod.fst h
    change 1 - r = 1 - s at hh
    linarith
  · have hh := congrArg Prod.snd h
    change 1 - r = 1 - s at hh
    linarith
theorem rDY (i : Fin 4) :
    fF (atX i) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  let a : ℝ →ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineMap.lineMap (atX i 0) (atX i 1)
  have ha : ∀ r, a r = atX i r := by
    intro r
    fin_cases i <;> ext <;> simp [a, atX, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply] <;> ring
  exact ⟨J, hJ, hJs, (J.wY a).congr (fun r _ ↦ ha r)⟩
theorem ktG (i : Fin 4) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    atX i r ∈ aqa.aMN 1 := by
  fin_cases i <;> simp [atX, aqa.aMN] <;>
    constructor <;> linarith [hr.1, hr.2]
theorem ktL (i : Fin 4) (r : ℝ) :
    ![(atX i r).2 = 0, (atX i r).1 = 1,
      (atX i r).2 = 1, (atX i r).1 = 0] i := by
  fin_cases i <;> simp [atX]
theorem acEV (i : Fin 4) :
    atX i '' Icc (0 : ℝ) 1 =
      {x ∈ aqa.aMN 1 | ![x.2 = 0, x.1 = 1, x.2 = 1, x.1 = 0] i} := by
  apply Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨ktG i hr, ktL i r⟩
  · rintro ⟨x, y⟩ ⟨hx, kH⟩
    change (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) at hx
    fin_cases i
    · change y = 0 at kH
      exact ⟨x, hx.1, by simp [atX, kH]⟩
    · change x = 1 at kH
      exact ⟨y, hx.2, by simp [atX, kH]⟩
    · change y = 1 at kH
      exact ⟨1 - x, ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩,
        by simp [atX, kH]⟩
    · change x = 0 at kH
      exact ⟨1 - y, ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩,
        by simp [atX, kH]⟩
theorem acBM (i : Fin 4) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    atX i r ∈ frontier (aqa.aMN 1) := by
  refine ⟨subset_closure (ktG i hr), ?_⟩
  rw [aqa.aMN, interior_prod_eq, interior_Icc]
  fin_cases i <;> simp [atX]
theorem acEW (i : Fin 4) (r s : ℝ) :
    axS (atX i s - atX i r)
      (((1 / 2 : ℝ), (1 / 2 : ℝ)) - atX i r) = (s - r) / 2 := by
  fin_cases i <;> simp [atX, axS] <;> ring
theorem acEX :
    (((1 / 2 : ℝ), (1 / 2 : ℝ))) ∈ interior (aqa.aMN 1) := by
  rw [aqa.aMN, interior_prod_eq, interior_Icc]
  norm_num
theorem acEY : Convex ℝ (aqa.aMN 1) :=
  (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
omit [FiniteDimensional ℝ E] in
theorem d0M.acEZ [Qe E]
    {K : SimplicialComplex ℝ E} {number : E → ℕ} {a1a : Finset E → ZMod 2}
    {L : SimplicialComplex ℝ (ℝ × ℝ)} {bgw : (ℝ × ℝ) → ℕ}
    {F : (ℝ × ℝ) → E}
    (O : d0M K number a1a L bgw F)
    (hL : L.faces.Finite) (hLs : L.space = aqa.aMN 1)
    (aBt : InjOn bgw L.vertices) :
    ∃ eps : ZMod 2,
      ∀ (t : {t : Finset (ℝ × ℝ) // t ∈ L.faces ∧ t.card = 3})
        (i : Fin 4) (r s : ℝ),
        {atX i r, atX i s} ∈ (L.aVZ L.space).faces →
        {atX i r, atX i s} ⊆ t.val → r < s →
        O.sign t + dO.aSr bgw t.val
          (atX i r) (atX i s) = eps := by
  classical
  have hcv : Convex ℝ L.space := hLs.symm ▸ acEY
  have hz : (((1 / 2 : ℝ), (1 / 2 : ℝ))) ∈ interior L.space :=
    hLs.symm ▸ acEX
  obtain ⟨p, tau, hp, kB, hcancel⟩ :=
    rDs L bgw aBt
  have hconn := acEU L hL hcv ⟨_, hz⟩ (by simp)
  obtain ⟨c, hc⟩ := acE0
    L.toPreAbstractSimplicialComplex bgw hconn O.sign tau
    (fun t u htu e hst hsu ↦ O.coherent t u htu e.val e.property.2 hst hsu)
    (fun t u htu e hst hsu ↦ hcancel t u htu e.val e.property.2 hst hsu)
  refine ⟨c, ?_⟩
  intro t i r s he het hrs
  have hab : atX i r ≠ atX i s :=
    fun h ↦ hrs.ne (i28 i h)
  obtain ⟨x, hx, hxt⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨het, by simp [hab, t.property.2]⟩
  have aF3 : x ≠ atX i r ∧ x ≠ atX i s := by simpa using hx
  have hxm : x ∈ t.val := hxt ▸ Finset.mem_insert_self _ _
  have hcenter : 0 < axS (atX i s - atX i r)
      (((1 / 2 : ℝ), (1 / 2 : ℝ)) - atX i r) := by
    rw [acEW]
    linarith
  have hprod := acDg L hcv _ hz
    (atX i r) (atX i s) x he t.property.1 t.property.2
    het hxm aF3.1 aF3.2 hcenter.ne'
  have hpos : 0 < axS (atX i s - atX i r)
      (x - atX i r) := (mul_pos_iff_of_pos_right hcenter).mp hprod
  have ha : atX i r ∈ Finset.univ.image (p t) := by
    rw [(hp t).2.1]
    exact het (by simp)
  have hb : atX i s ∈ Finset.univ.image (p t) := by
    rw [(hp t).2.1]
    exact het (by simp)
  have hpx : x ∈ Finset.univ.image (p t) := by rwa [(hp t).2.1]
  have hpar := nhz bgw (p t) (hp t).1
    (hp t).2.2.1 (fyX _ (hp t).2.2.2)
    (atX i r) (atX i s) x ha hb hpx hab aF3.1.symm aF3.2.symm
  rw [(hp t).2.1, sign_pos hpos] at hpar
  change 0 = _ + _ at hpar
  rw [← kB t] at hpar
  linear_combination (norm := ring_nf) hc t - hpar
  simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, neg_zero]
namespace aLA
open PreAbstractSimplicialComplex.afK
variable [Qe E]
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
theorem acE1
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (C : (aqa.aMN 1) ≃ₜ A.carrier)
    (f : (ℝ × ℝ) → ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)))
    (hf : fF f (aqa.aMN 1))
    (hval : ∀ x, f x.val = (C x).val)
    (hmark : ∀ (i : Fin 4) (x : aqa.aMN 1),
      (C x).val ∈ A.aIx i ↔
        ![x.val.2 = 0, x.val.1 = 1, x.val.2 = 1, x.val.1 = 0] i)
    (i : Fin 4) :
    fF (f ∘ atX i) (Icc (0 : ℝ) 1) ∧
      InjOn (f ∘ atX i) (Icc (0 : ℝ) 1) ∧
      (f ∘ atX i) '' Icc (0 : ℝ) 1 = A.aIx i ∧
      f (atX i 0) = A.bic (i - 1) ∧
      f (atX i 1) = A.bic i := by
  have hmap : MapsTo (atX i) (Icc (0 : ℝ) 1)
      (aqa.aMN 1) := fun _ hr ↦ ktG i hr
  have hfi : InjOn f (aqa.aMN 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (C.injective (Subtype.ext
      ((hval ⟨x, hx⟩).symm.trans (hxy.trans (hval ⟨y, hy⟩)))))
  have himage : (f ∘ atX i) '' Icc (0 : ℝ) 1 = A.aIx i := by
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      rw [Function.comp_apply, hval ⟨atX i r, hmap hr⟩]
      exact (hmark i _).mpr (ktL i r)
    · intro y hy
      have hyr : y ∈ A.rim := by
        rw [← A.geG]
        exact mem_iUnion.mpr ⟨i, hy⟩
      have hyA : y ∈ A.carrier := A.disk.1 hyr
      obtain ⟨x, hx⟩ := C.surjective ⟨y, hyA⟩
      have byb := (hmark i x).mp (by simpa only [hx] using hy)
      obtain ⟨r, hr, hrx⟩ := (acEV i).symm.subset ⟨x.property, byb⟩
      exact ⟨r, hr, by
        change f (atX i r) = y
        rw [hrx, hval x]
        exact congrArg Subtype.val hx⟩
  have ax8 : f (atX i 1) = A.bic i := by
    apply (A.c6b hbound i).subset
    rw [hval ⟨atX i 1, hmap (by norm_num : (1 : ℝ) ∈ Icc 0 1)⟩]
    constructor
    · exact (hmark i _).mpr (ktL i 1)
    · apply (hmark (i + 1) _).mpr
      fin_cases i <;> simp [atX]
  have hstart : f (atX i 0) = A.bic (i - 1) := by
    apply (A.c6b hbound (i - 1)).subset
    rw [hval ⟨atX i 0, hmap (by norm_num : (0 : ℝ) ∈ Icc 0 1)⟩]
    constructor
    · apply (hmark (i - 1) _).mpr
      fin_cases i <;> simp [atX]
    · simpa only [sub_add_cancel] using (hmark i _).mpr (ktL i 0)
  exact ⟨hf.comp (rDY i) hmap,
    fun r hr s hs h ↦ i28 i (hfi (hmap hr) (hmap hs) h),
    himage, hstart, ax8⟩
theorem acBT
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (C : (aqa.aMN 1) ≃ₜ A.carrier)
    (f : (ℝ × ℝ) → ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)))
    (hf : fF f (aqa.aMN 1))
    (hval : ∀ x, f x.val = (C x).val)
    (hmark : ∀ (i : Fin 4) (x : aqa.aMN 1),
      (C x).val ∈ A.aIx i ↔
        ![x.val.2 = 0, x.val.1 = 1, x.val.2 = 1, x.val.1 = 0] i)
    (i : Fin 4) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧
      f (atX i α) = A.a8v i ∧
      f (atX i β) = A.bdb i ∧
      (f ∘ atX i) '' Icc α β = A.bNM i ∧
      InjOn (A.af8 ∘ (f ∘ atX i)) (Icc α β) ∧
      ∀ r ∈ Icc (0 : ℝ) 1,
        (f (atX i r) ∈ A.bNM i \ {A.a8v i, A.bdb i} ↔
          r ∈ Ioo α β) := by
  let g := f ∘ atX i
  obtain ⟨hg, hgi, hgs, hg0, hg1⟩ :=
    A.acE1 hbound C f hf hval hmark i
  have hleft : c8 ℝ (A.aHd (i - 1)).right
      {g 0, A.a8v i} := by
    simpa only [g, Function.comp_apply, hg0, sub_add_cancel] using
      (A.aHd (i - 1)).dud
  have hright : c8 ℝ (A.aHd i).left {A.bdb i, g 1} := by
    simpa only [g, Function.comp_apply, hg1, pair_comm] using (A.aHd i).duc
  have hdis : Disjoint (A.aHd (i - 1)).right (A.aHd i).left :=
    (A.eEU (by fin_cases i <;> decide)).mono
      subset_union_right subset_union_left
  obtain ⟨α, β, hα, hαβ, hβ, hga, hgb, agG⟩ := acE2 hg hgi
    hleft (A.dKv i) hright
    (hgs.symm ▸ (subset_union_left.trans subset_union_left))
    (hgs.symm ▸ (subset_union_right.trans subset_union_left))
    (hgs.symm ▸ subset_union_right) hdis
  have hsub : Icc α β ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨hα.le.trans hx.1, hx.2.trans hβ.le⟩
  have hαu : α ∈ Icc (0 : ℝ) 1 := hsub ⟨le_rfl, hαβ.le⟩
  have hβu : β ∈ Icc (0 : ℝ) 1 := hsub ⟨hαβ.le, le_rfl⟩
  refine ⟨α, β, hα, hαβ, hβ, hga, hgb, agG.symm, ?_, ?_⟩
  · intro r hr s hs hrs
    exact hgi (hsub hr) (hsub hs) (A.e5A i
      (agG.symm ▸ mem_image_of_mem g hr) (agG.symm ▸ mem_image_of_mem g hs) hrs)
  · intro r hr
    change (g r ∈ A.bNM i \ {A.a8v i, A.bdb i} ↔ r ∈ Ioo α β)
    constructor
    · intro h
      obtain ⟨s, hs, hsr⟩ := agG.subset h.1
      have heq : s = r := hgi (hsub hs) hr hsr
      subst s
      refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
      · intro he
        exact h.2 (Or.inl (he ▸ hga))
      · intro he
        exact h.2 (Or.inr (he ▸ hgb))
    · intro h
      refine ⟨agG.symm ▸ mem_image_of_mem g ⟨h.1.le, h.2.le⟩, ?_⟩
      intro he
      rcases he with he | he
      · have heq := hgi hr hαu (he.trans hga.symm)
        exact h.1.ne' heq
      · have heq := hgi hr hβu (he.trans hgb.symm)
        exact h.2.ne heq
end aLA
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1000000
open Set Geometry PreAbstractSimplicialComplex.afK
open PoincareMT.aY.dO
open AbstractSimplicialComplex
namespace PoincareMT.aY
theorem acF6
    {E : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qe E]
    {K : SimplicialComplex ℝ E} [Fintype K.vertices]
    (eval : LinearMap.ker (ak5
      K.lJ.toPreAbstractSimplicialComplex) →ₗ[ZMod 2]
        (Fin 3 → ZMod 2))
    (T : LinearMap.ker eval →ₗ[ZMod 2] LinearMap.range (apR
      K.lJ.toPreAbstractSimplicialComplex))
    (hT : Function.Injective T) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5
      K.lJ.toPreAbstractSimplicialComplex)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR
        K.lJ.toPreAbstractSimplicialComplex)) + 3 := by
  let A := K.lJ.toPreAbstractSimplicialComplex
  have hdim := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) eval
  have aazr := LinearMap.finrank_le_finrank_of_injective hT
  have hrange := (LinearMap.range eval).finrank_le
  have hcodim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) ≤ 3 := by
    norm_num [Module.finrank_pi]
  omega
theorem arQ.acF5
    {X ι : Type*} [Qb X]
    {e : ι → Qa X (Fin 3 → ℝ)} {N F : Set X}
    (M : arQ e N F) (i : Fin M.count)
    (hzero : (M.complex.abX (M.pick i)).aiu = 0) :
    M.residual i = 2 := by
  have h := M.euler i
  rw [hzero] at h
  omega
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open afP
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
local notation "Y0" => ((Set.singleton c4n)ᶜ : Set X0)
theorem abM0
    (wall :
      (∀ e : Y0 → Qa Y0 V3, b2X e) ∧
      (∀ (U : TopologicalSpace.Opens X1) (charts : Set (Qa U V3)),
        b2X (fun c : charts => (c : Qa U V3))) ∧
      (∀ (U : TopologicalSpace.Opens X2) (charts : Set (Qa U V3)),
        b2X (fun c : charts => (c : Qa U V3))))
    (cWJ : gTu)
    (prime :
      (∀ charts : Set (Qa X0 V3),
        ccO (Fin 0) (Fin 3) L0
          (fun c : charts => (c : Qa X0 V3))) ∧
      (∀ charts : Set (Qa X1 V3),
        ccO (Fin 1) (Fin 2) L1
          (fun c : charts => (c : Qa X1 V3))) ∧
      (∀ charts : Set (Qa X2 V3),
        ccO (Fin 2) (Fin 1) L2
          (fun c : charts => (c : Qa X2 V3))))
    (rigidity :
      (∀ (charts : Set (Qa X0 V3))
        (d : (V0 × V3) → Qa X0 V3),
        cMU (Fin 0) (Fin 3) L0
          (fun c : charts => (c : Qa X0 V3)) d) ∧
      (∀ (charts : Set (Qa X1 V3))
        (d : (V1 × V2) → Qa X1 V3),
        cMU (Fin 1) (Fin 2) L1
          (fun c : charts => (c : Qa X1 V3)) d) ∧
      (∀ (charts : Set (Qa X2 V3))
        (d : (V2 × V1) → Qa X2 V3),
        cMU (Fin 2) (Fin 1) L2
          (fun c : charts => (c : Qa X2 V3)) d)) :
    bwH V3 ∅ ∧
      (∀ J : Finset (Fin 3), J.card = 1 → bwH V3 J) ∧
      (∀ J : Finset (Fin 3), J.card = 2 → bwH V3 J) := by
  exact abM1 wall qNZ cWJ prime
    abtJ rigidity
end PoincareMT.aY
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M74
noncomputable def b7u (f : ℝ → ℝ) (x : cZ) : cZ :=
  (f ‖x‖ / ‖x‖) • x
@[simp] theorem afwv (f : ℝ → ℝ) : b7u f 0 = 0 := by
  simp [b7u]
theorem qDi (f : ℝ → ℝ) {x : cZ} (hx : x ≠ 0)
    (hf : 0 < f ‖x‖) : ‖b7u f x‖ = f ‖x‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [b7u, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hf hn)]
  exact div_mul_cancel₀ _ (ne_of_gt hn)
theorem qDj (f g : ℝ → ℝ) {x : cZ} (hx : x ≠ 0)
    (hf : 0 < f ‖x‖) (hgf : g (f ‖x‖) = ‖x‖) :
    b7u g (b7u f x) = x := by
  change (g ‖b7u f x‖ / ‖b7u f x‖) • b7u f x = x
  rw [qDi f hx hf, hgf, b7u, smul_smul]
  have hscalar : (‖x‖ / f ‖x‖) * (f ‖x‖ / ‖x‖) = 1 := by
    field_simp [ne_of_gt hf, norm_ne_zero_iff.mpr hx]
  rw [hscalar, one_smul]
theorem z5a {f : ℝ → ℝ} {k ε : ℝ}
    (hlin : ∀ r ∈ Ioo (0 : ℝ) ε, f r = k * r) {x : cZ}
    (hx : ‖x‖ < ε) : b7u f x = k • x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [b7u, hlin _ ⟨norm_pos_iff.mpr hx0, hx⟩,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx0)]
theorem qDk {f : ℝ → ℝ} {x : cZ}
    (hx : x ≠ 0) (hf : ContDiffAt ℝ ∞ f ‖x‖) :
    ContDiffAt ℝ ∞ (b7u f) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : cZ => ‖y‖) x := contDiffAt_norm ℝ hx
  exact ((hf.comp x hn).div hn (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
theorem qDl {f : ℝ → ℝ} {k ε : ℝ} (hε : 0 < ε)
    (hlin : ∀ r ∈ Ioo (0 : ℝ) ε, f r = k * r) :
    ContDiffAt ℝ ∞ (b7u f) (0 : cZ) := by
  apply (show ContDiffAt ℝ ∞ (fun x : cZ => k • x) 0 from
    contDiffAt_id.const_smul k).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε : (0 : cZ) ∈ ball 0 ε)]
    with x hx
  exact z5a hlin (mem_ball_zero_iff.mp hx)
private theorem z5b (e : Qa ℝ ℝ) {R ε k : ℝ}
    (hsource : e.source = Ioo 0 R) (hεR : ε ≤ R) (hk : 0 < k)
    (hlin : ∀ r ∈ Ioo (0 : ℝ) ε, e r = k * r) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) (k * ε)) : e.symm r = k⁻¹ * r := by
  have hdiv : r / k ∈ Ioo (0 : ℝ) ε :=
    ⟨div_pos hr.1 hk, (div_lt_iff₀ hk).mpr (by nlinarith [hr.2])⟩
  have hsrc : r / k ∈ e.source := by rw [hsource]; exact ⟨hdiv.1, hdiv.2.trans_le hεR⟩
  have heq : e (r / k) = r := by
    rw [hlin _ hdiv]
    field_simp
  have h := e.left_inv hsrc
  rw [heq] at h
  simpa only [div_eq_inv_mul] using h
noncomputable def z5c (e : Qa ℝ ℝ) {R ε k : ℝ}
    (hsource : e.source = Ioo 0 R) (htarget : e.target = Ioi 0)
    (hf : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hε : 0 < ε) (hεR : ε ≤ R) (hk : 0 < k)
    (hlin : ∀ r ∈ Ioo (0 : ℝ) ε, e r = k * r) :
    Diffeomorph (𝓡 3) (𝓡 3)
      (⟨ball (0 : cZ) R, isOpen_ball⟩ : TopologicalSpace.Opens cZ)
      cZ ∞ := by
  let U : TopologicalSpace.Opens cZ := ⟨ball 0 R, isOpen_ball⟩
  have hR : 0 < R := hε.trans_le hεR
  have hsrc {x : cZ} (hx : x ≠ 0) (hxR : x ∈ ball 0 R) :
      ‖x‖ ∈ e.source := by
    rw [hsource]
    exact ⟨norm_pos_iff.mpr hx, mem_ball_zero_iff.mp hxR⟩
  have hpos {x : cZ} (hx : x ≠ 0) (hxR : x ∈ ball 0 R) :
      0 < e ‖x‖ := by
    have h := e.map_source (hsrc hx hxR)
    rwa [htarget] at h
  have hinv {y : cZ} (hy : y ≠ 0) : e.symm ‖y‖ ∈ Ioo (0 : ℝ) R := by
    have hyt : ‖y‖ ∈ e.target := by rw [htarget]; exact norm_pos_iff.mpr hy
    have h := e.map_target hyt
    rwa [hsource] at h
  have auc (y : cZ) : b7u e.symm y ∈ ball (0 : cZ) R := by
    by_cases hy : y = 0
    · simp [hy, hR]
    · rw [mem_ball_zero_iff, qDi e.symm hy (hinv hy).1]
      exact (hinv hy).2
  let F : cZ → U := fun y => ⟨b7u e.symm y, auc y⟩
  refine {
    toFun := fun x => b7u e x.1
    invFun := F
    left_inv := ?_
    right_inv := ?_
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro x
    apply Subtype.ext
    change b7u e.symm (b7u e x.1) = x.1
    by_cases hx : x.1 = 0
    · simp [hx]
    · exact qDj e e.symm hx (hpos hx x.2) (e.left_inv (hsrc hx x.2))
  · intro y
    change b7u e (b7u e.symm y) = y
    by_cases hy : y = 0
    · simp [hy]
    · have hyt : ‖y‖ ∈ e.target := by rw [htarget]; exact norm_pos_iff.mpr hy
      exact qDj e.symm e hy (hinv hy).1 (e.right_inv hyt)
  · intro x
    change ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x : U => b7u e x.1) x
    apply contMDiffAt_subtype_iff.mpr
    apply ContDiffAt.contMDiffAt
    by_cases hx : x.1 = 0
    · rw [hx]
      exact qDl hε hlin
    · exact qDk hx (hf.contDiffAt (e.open_source.mem_nhds (hsrc hx x.2)))
  · apply (ContMDiff.subtypeVal_comp_iff U F).mp
    intro y
    apply ContDiffAt.contMDiffAt
    by_cases hy : y = 0
    · subst y
      exact qDl (mul_pos hk hε)
        (fun r hr => z5b e hsource hεR hk hlin hr)
    · have hyt : ‖y‖ ∈ e.target := by rw [htarget]; exact norm_pos_iff.mpr hy
      exact qDk hy (hi.contDiffAt (e.open_target.mem_nhds hyt))
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
open M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Diffeomorph (𝓡 3) (𝓡 3) A.carrier aBi ∞)
noncomputable def z5d
    (D : aY1 (B.bpm d) (1 / 4))
    (Ψ : cZ → cZ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hleft : ∀ x ∈ ball 0 D.radius, Ψ (D.chart x) = x) :
    Diffeomorph (𝓡 3) (𝓡 3)
      (⟨B.closedBallᶜ, B.efy.isOpen_compl⟩ : TopologicalSpace.Opens A.carrier)
      (⟨ball (0 : cZ) (D.radial (1 / 2)), isOpen_ball⟩ :
        TopologicalSpace.Opens cZ) ∞ := by
  let U : TopologicalSpace.Opens A.carrier := ⟨B.closedBallᶜ, B.efy.isOpen_compl⟩
  let V : TopologicalSpace.Opens cZ := ⟨ball 0 (D.radial (1 / 2)), isOpen_ball⟩
  let e := B.aDb d
  have hrR : D.radial (1 / 2) < D.radius := D.cIm _ (by norm_num)
  have hright (x : cZ) : D.chart (Ψ x) = x := by
    obtain ⟨z, hz, rfl⟩ : x ∈ D.chart '' ball 0 D.radius := by
      rw [B.myy d D]
      trivial
    rw [hleft z hz]
  have hpre (y : U) : Ψ (e y.1) ∈ ball 0 (D.radial (1 / 2)) := by
    have hy : e y.1 ∈ D.chart '' ball 0 (D.radial (1 / 2)) := by
      rw [B.qDm d D]
      exact mem_image_of_mem _ y.2
    obtain ⟨z, hz, hzy⟩ := hy
    rw [← hzy, hleft z (ball_subset_ball hrR.le hz)]
    exact hz
  have hinv (x : V) : e.symm (D.chart x.1) ∈ B.closedBallᶜ := by
    have hx : D.chart x.1 ∈ e '' B.closedBallᶜ := by
      rw [← B.qDm d D]
      exact mem_image_of_mem _ x.2
    obtain ⟨y, hy, hyx⟩ := hx
    rw [← hyx, e.left_inv (B.gPt d hy)]
    exact hy
  let F : U → V := fun y => ⟨Ψ (e y.1), hpre y⟩
  let G : V → U := fun x => ⟨e.symm (D.chart x.1), hinv x⟩
  refine {
    toFun := F
    invFun := G
    left_inv := ?_
    right_inv := ?_
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro y
    apply Subtype.ext
    change e.symm (D.chart (Ψ (e y.1))) = y.1
    rw [hright, e.left_inv (B.gPt d y.2)]
  · intro x
    apply Subtype.ext
    change Ψ (e (e.symm (D.chart x.1))) = x.1
    rw [e.right_inv (by simp [e]), hleft _ (ball_subset_ball hrR.le x.2)]
  · apply (ContMDiff.subtypeVal_comp_iff V F).mp
    intro y
    have he : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y : U => e y.1) y :=
      ((B.qDn d).contMDiffAt
        (e.open_source.mem_nhds (B.gPt d y.2))).comp y
          contMDiff_subtype_val.contMDiffAt
    exact hΨ.contMDiff.contMDiffAt.comp y he
  · apply (ContMDiff.subtypeVal_comp_iff U G).mp
    intro x
    have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x : V => D.chart x.1) x :=
      contMDiffAt_subtype_iff.mpr
        (D.a4n.contDiffAt
          (isOpen_ball.mem_nhds (ball_subset_ball hrR.le x.2))).contMDiffAt
    exact (B.myz d).contMDiffAt.comp x hc
end PoincareMT.ahm
namespace PoincareMT.M74
noncomputable def z5e
    (K : Diffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞)
    (hK : ∀ x, ‖K x‖ = ‖x‖) (R : ℝ) :
    Diffeomorph (𝓡 3) (𝓡 3)
      (⟨ball (0 : cZ) R, isOpen_ball⟩ : TopologicalSpace.Opens cZ)
      (⟨ball (0 : cZ) R, isOpen_ball⟩ : TopologicalSpace.Opens cZ)
      ∞ := by
  let U : TopologicalSpace.Opens cZ := ⟨ball 0 R, isOpen_ball⟩
  have hi (x : cZ) : ‖K.symm x‖ = ‖x‖ := by
    have h := hK (K.symm x)
    rw [K.apply_symm_apply] at h
    exact h.symm
  let F : U → U := fun x => ⟨K x.1, by
    change K x.1 ∈ ball 0 R
    rw [mem_ball_zero_iff, hK]
    exact mem_ball_zero_iff.mp x.2⟩
  let G : U → U := fun x => ⟨K.symm x.1, by
    change K.symm x.1 ∈ ball 0 R
    rw [mem_ball_zero_iff, hi]
    exact mem_ball_zero_iff.mp x.2⟩
  refine {
    toFun := F
    invFun := G
    left_inv := fun x => Subtype.ext (K.symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext (K.apply_symm_apply x.1)
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · exact (ContMDiff.subtypeVal_comp_iff U F).mp (K.contMDiff.comp contMDiff_subtype_val)
  · exact (ContMDiff.subtypeVal_comp_iff U G).mp (K.symm.contMDiff.comp contMDiff_subtype_val)
end PoincareMT.M74
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M74
noncomputable def frZ (s : ℝ) : ℝ := (1 - 2 * s) / (2 - s)
theorem j90 {s : ℝ} (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    frZ s ∈ Ioo (1 / 4 : ℝ) 1 := by
  have hd : 0 < 2 - s := by linarith [hs.2]
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith [hs.2]),
    (div_lt_iff₀ hd).mpr (by linarith [hs.1])⟩
theorem z6X {s : ℝ} (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    ccJ (-frZ s) = s := by
  have heq : -frZ s = dHk s := by
    unfold frZ dHk
    ring
  rw [heq]
  exact qDL ⟨by linarith [hs.1], by linarith [hs.2]⟩
theorem z6Y :
    StrictAntiOn frZ (Ioo (-1 / 8 : ℝ) (1 / 8)) := by
  intro a ha b hb hab
  have hda : 0 < 2 - a := by linarith [ha.2]
  have hdb : 0 < 2 - b := by linarith [hb.2]
  exact (div_lt_div_iff₀ hdb hda).mpr (by nlinarith)
end PoincareMT.M74
namespace PoincareMT.ahm
open M74 M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Diffeomorph (𝓡 3) (𝓡 3) A.carrier aBi ∞)
noncomputable def bUF
    (D : aY1 (B.bpm d) (1 / 4)) (s : ℝ) : ℝ :=
  D.radial (frZ s)
theorem myN
    (D : aY1 (B.bpm d) (1 / 4)) :
    B.bUF d D 0 = D.radial (1 / 2) := by
  norm_num [bUF, frZ]
theorem frU
    (D : aY1 (B.bpm d) (1 / 4)) {s : ℝ}
    (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    B.bUF d D s ∈ Ioo (0 : ℝ) D.radius := by
  have ht := j90 hs
  exact ⟨D.bqT _ ⟨ht.1.le, ht.2⟩, D.cIm _ ⟨ht.1.le, ht.2⟩⟩
theorem mzc
    (D : aY1 (B.bpm d) (1 / 4)) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    D.chart (B.bUF d D s • (D.amf q).1) =
      B.brE d (q, s) := by
  have ht := j90 hs
  have h := D.cRC q (frZ s) ⟨ht.1.le, ht.2⟩
  rw [B.j9C d D] at h
  simpa only [bUF, bpm, Function.comp_apply,
    c4b, neg_one_mul,
    z6X hs] using h
theorem myU
    (D : aY1 (B.bpm d) (1 / 4))
    (Ψ : cZ → cZ)
    (hleft : ∀ x ∈ ball 0 D.radius, Ψ (D.chart x) = x) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    Ψ (B.brE d (q, s)) =
      B.bUF d D s • (D.amf q).1 := by
  rw [← B.mzc d D q hs]
  apply hleft
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (B.frU d D hs).1,
    mem_sphere_zero_iff_norm.mp (D.amf q).2, mul_one]
  exact (B.frU d D hs).2
theorem gPx
    (D : aY1 (B.bpm d) (1 / 4))
    (Ψ : cZ → cZ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hleft : ∀ x ∈ ball 0 D.radius, Ψ (D.chart x) = x) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    ContDiffAt ℝ ∞ (B.bUF d D) s := by
  have he : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => B.brE d (q, t)) s :=
    ((B.myK d).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, by linarith [hs.1], by linarith [hs.2]⟩)).comp s
          (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have hne : Ψ (B.brE d (q, s)) ≠ 0 := by
    rw [B.myU d D Ψ hleft q hs]
    apply norm_pos_iff.mp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (B.frU d D hs).1,
      mem_sphere_zero_iff_norm.mp (D.amf q).2, mul_one]
    exact (B.frU d D hs).1
  have hn : ContDiffAt ℝ ∞ (fun t => ‖Ψ (B.brE d (q, t))‖) s :=
    (contDiffAt_norm ℝ hne).comp s (hΨ.contDiffAt.comp s he.contDiffAt)
  apply hn.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  rw [B.myU d D Ψ hleft q ht, norm_smul, Real.norm_eq_abs,
    abs_of_pos (B.frU d D ht).1,
    mem_sphere_zero_iff_norm.mp (D.amf q).2, mul_one]
theorem j9K
    (D : aY1 (B.bpm d) (1 / 4)) :
    StrictAntiOn (B.bUF d D) (Ioo (-1 / 8 : ℝ) (1 / 8)) := by
  intro a ha b hb hab
  have hta := j90 ha
  have htb := j90 hb
  exact D.bjd ⟨htb.1.le, htb.2⟩ ⟨hta.1.le, hta.2⟩
    (z6Y ha hb hab)
private noncomputable def j91
    (D : aY1 (B.bpm d) (1 / 4)) (q : aZ)
    (r : ℝ) : ℝ :=
  ‖B.inverse ((B.aDb d).symm (D.chart (r • (D.amf q).1)))‖ - 1
private theorem iKn {s : ℝ}
    (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) (q : aZ) :
    (1 + s) • q.1 ∈ ball 0 2 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]),
    mem_sphere_zero_iff_norm.mp q.2, mul_one]
  linarith [hs.2]
private theorem mzd {s : ℝ}
    (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) (q : aZ) :
    (1 + s) • q.1 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]),
    mem_sphere_zero_iff_norm.mp q.2, mul_one]
  linarith [hs.1]
private theorem z6Z
    (D : aY1 (B.bpm d) (1 / 4)) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    B.j91 d D q (B.bUF d D s) = s := by
  unfold j91
  rw [B.mzc d D q hs, brE,
    (B.aDb d).left_inv
      ((B.eAV d (iKn hs q)).mpr
        (mzd hs q)), B.tA (iKn hs q)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]),
    mem_sphere_zero_iff_norm.mp q.2, mul_one]
  ring
private theorem z60
    (D : aY1 (B.bpm d) (1 / 4)) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    ContDiffAt ℝ ∞ (B.j91 d D q) (B.bUF d D s) := by
  let r := B.bUF d D s
  have hr := B.frU d D hs
  have hball : r • (D.amf q).1 ∈ ball (0 : cZ) D.radius := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
      mem_sphere_zero_iff_norm.mp (D.amf q).2, mul_one]
    exact hr.2
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun t : ℝ => D.chart (t • (D.amf q).1)) r :=
    (D.a4n.contDiffAt (isOpen_ball.mem_nhds hball)).contMDiffAt.comp r
      (contMDiff_id.smul contMDiff_const).contMDiffAt
  have heq : (B.aDb d).symm (D.chart (r • (D.amf q).1)) =
      B.map ((1 + s) • q.1) := by
    rw [B.mzc d D q hs, brE,
      (B.aDb d).left_inv
        ((B.eAV d (iKn hs q)).mpr
          (mzd hs q))]
  have hbi : ContMDiffAt (𝓡 3) (𝓡 3) ∞ B.inverse
      ((B.aDb d).symm (D.chart (r • (D.amf q).1))) := by
    rw [heq]
    exact B.yF.contMDiffAt
      (B.myr.mem_nhds (mem_image_of_mem _ (iKn hs q)))
  have hi := hbi.comp r ((B.myz d).contMDiffAt.comp r hc)
  have hne : B.inverse ((B.aDb d).symm
      (D.chart (r • (D.amf q).1))) ≠ 0 := by
    rw [heq, B.tA (iKn hs q)]
    exact mzd hs q
  exact ((contDiffAt_norm ℝ hne).comp r hi.contDiffAt).sub contDiffAt_const
theorem qDD
    (D : aY1 (B.bpm d) (1 / 4))
    (Ψ : cZ → cZ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hleft : ∀ x ∈ ball 0 D.radius, Ψ (D.chart x) = x) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    deriv (B.bUF d D) s < 0 := by
  have hρ := (B.gPx d D Ψ hΨ hleft q hs).differentiableAt
    (by simp)
  have hh := (B.z60 d D q hs).differentiableAt (by simp)
  have ae3 : B.j91 d D q ∘ B.bUF d D =ᶠ[𝓝 s] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact B.z6Z d D q ht
  have hcomp := deriv_comp s hh hρ
  rw [ae3.deriv_eq, deriv_id] at hcomp
  have hne : deriv (B.bUF d D) s ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hcomp
    exact one_ne_zero hcomp
  have atw := (B.j9K d D).antitoneOn.derivWithin_nonpos
    (x := s)
  rw [derivWithin_of_isOpen isOpen_Ioo hs] at atw
  exact lt_of_le_of_ne atw hne
end PoincareMT.ahm
end
