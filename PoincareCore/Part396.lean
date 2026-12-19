/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part392
import PoincareCore.Part393
local notation:max "Qa" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vJB
    (E : acB G T x) {Z : G.Horizontal x} {S : ℝ}
    (hS : 0 < S) (akt : (Z, S) ∈ E.domain) :
    ∃ U : Set (G.Horizontal x), IsOpen U ∧ Z ∈ U ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ S ∧
        ∀ W ∈ U, ∀ s ∈ Ioc 0 d,
          ∃ hs : (W, s) ∈ E.domain, Function.Bijective (E.differential W s hs) := by
  obtain ⟨b, ⟨t₀, x₀⟩, rfl⟩ := G.jN.covers x
  let base := (G.jN.cylinder b).tol9 (t₀, x₀)
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal base) :=
    (metric.toCore base).toNormedAddCommGroupOfTopology
      (metric.continuousAt base) (metric.isVonNBounded base)
  let : InnerProductSpace ℝ (G.Horizontal base) :=
    .ofCoreOfTopology (metric.toCore base) (metric.continuousAt base) (metric.isVonNBounded base)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal base) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) G.Horizontal base
  let U : Set (G.Horizontal base) := {A | (A, S) ∈ E.domain}
  have hU : IsOpen U := fiC E S
  have hZU : Z ∈ U := akt
  have ajU : U ×ˢ Icc 0 S ⊆ E.domain := fun z hz =>
    (E.bIZ z.1).out (E.bkW z.1) hz.1 hz.2
  obtain ⟨N, hN, hZN, hNU, d, hd, hdS, β, hβ, hrec, _, hzero⟩ :=
    o0A b t₀ x₀ hU hZU hS
      (fun z : G.Horizontal base × ℝ => E.gamma z.1 z.2)
      (E.dCi.mono ajU) (fun A _ => E.bfQ A)
  let f : ℝ × G.Horizontal base → Qa ℝ (Fin n) :=
    fun z => (β (z.2, z.1)).2.val
  have hf : ContDiffOn ℝ ∞ f (Icc 0 d ×ˢ N) := by
    have hval : ContMDiff (𝓡 n) (𝓡 n) ∞
        (Subtype.val : G.jN.wA b → Qa ℝ (Fin n)) :=
      contMDiff_subtype_val
    have hq := hval.comp_contMDiffOn (fun z hz => (hβ z hz).snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hq
    exact hq.contDiffOn.comp (contDiffOn_snd.prodMk contDiffOn_fst)
      (fun _ hz => ⟨hz.2, hz.1⟩)
  let j := (G.jN.metric b).abS t₀ x₀
  let L : G.Horizontal base →L[ℝ] Qa ℝ (Fin n) :=
    (2 : ℝ) • j.symm.toContinuousLinearMap
  have hL : Function.Injective L :=
    (smul_right_injective (EuclideanSpace ℝ (Fin n)) (by norm_num : (2 : ℝ) ≠ 0)).comp
      j.symm.injective
  have hfzero (A : G.Horizontal base) (hA : A ∈ N) : f (0, A) = x₀.val :=
    congrArg (fun z => z.2.val) (hzero A hA)
  have vJC (A : G.Horizontal base) (hA : A ∈ N) :
      derivWithin (fun s => f (s, A)) (Icc 0 d) 0 = L A := by
    exact vJk b t₀ x₀ E hS hd hdS
      (ajU ⟨hNU hA, hS.le, le_rfl⟩)
      (hβ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        (fun _ hs => ⟨hA, hs⟩))
      (fun s hs => hrec (A, s) ⟨hA, hs⟩) (hzero A hA)
  obtain ⟨V, hV, hZV, hVN, e, he, hed, adX⟩ :=
    vEf hN hZN hd f hf x₀.val hfzero L hL
      vJC
  refine ⟨V, hV, hZV, e, he, hed.trans hdS, ?_⟩
  intro W hW s hs
  have hsD : s ∈ Icc 0 d := ⟨hs.1.le, hs.2.trans hed⟩
  have hWN : W ∈ N := hVN hW
  have hWs : (W, s) ∈ E.domain := ajU ⟨hNU hWN, hs.1.le, hsD.2.trans hdS⟩
  refine ⟨hWs, ?_⟩
  have sO : ContMDiffOn (𝓘(ℝ, G.Horizontal base)) (gI n) ∞
      (fun A => β (A, s)) N :=
    hβ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ hA => ⟨hA, hsD⟩)
  have c8R := ((sO W hWN).contMDiffAt (hN.mem_nhds hWN)).mdifferentiableAt
    (by simp)
  have acP : (fun A => E.gamma A s) =ᶠ[𝓝 W]
      (fun A => (G.jN.cylinder b).tol9 (β (A, s))) := by
    filter_upwards [hN.mem_nhds hWN] with A hA
    exact (hrec (A, s) ⟨hA, hsD⟩).symm
  let jₛ := (G.jN.metric b).abS (β (W, s)).1 (β (W, s)).2
  have hident (v : G.Horizontal base) : HEq (E.differential W s hWs v)
      (jₛ (fderiv ℝ (fun A => f (s, A)) W v)) :=
    vJm E hWs b (fun A => β (A, s)) v c8R acP
  have hinj : Function.Injective (E.differential W s hWs) := by
    intro v w hvw
    apply adX W hW s hs
    apply jₛ.injective
    exact eq_of_heq ((hident v).symm.trans ((heq_of_eq hvw).trans (hident w)))
  let : FiniteDimensional ℝ (G.Horizontal (E.gamma W s)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) G.Horizontal (E.gamma W s)
  have hdim : Module.finrank ℝ (G.Horizontal base) =
      Module.finrank ℝ (G.Horizontal (E.gamma W s)) :=
    (VectorBundle.finrank_eq ℝ (Qa ℝ (Fin n)) G.Horizontal base).trans
      (VectorBundle.finrank_eq ℝ (Qa ℝ (Fin n)) G.Horizontal (E.gamma W s)).symm
  exact (LinearEquiv.ofInjectiveOfFinrankEq
    (E.differential W s hWs).toLinearMap hinj hdim).bijective
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable def jVm
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M] (q : M) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) M E ∞ where
  toPartialEquiv := extChartAt (𝓡 3) q
  open_source := isOpen_extChartAt_source q
  open_target := isOpen_extChartAt_target q
  contMDiffOn_toFun := by
    simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 3) (x := q) (n := ∞))
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm q
theorem pOk
    {H : uO.{u}} {F : kW.{u}}
    {C : l5.{u}} {origin scale : ℝ}
    {I : Set ℝ} {U : Set C.carrier}
    (e : abI H C origin scale I U) (hU : IsOpen U)
    (R : aG8 H F) (s : ℝ) (hs : s ∈ I)
    (ht : origin + s / scale ∈ H.interval) (q : C.carrier) (x : E)
    (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (hxu : (extChartAt (𝓡 3) q).symm x ∈ U) :
    RiemannianMetric.c7
        (M13.ado (F.metric (origin + s / scale)) scale e.iO)
          (cCx e hU R s hs ht ∘ (extChartAt (𝓡 3) q).symm) x =
      fYy e q s hs x := by
  let f := cCx e hU R s hs ht
  have hf := f.mdifferentiableAt (by simp)
    (show (extChartAt (𝓡 3) q).symm x ∈ f.source by
      rw [ddH]
      exact hxu)
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hx)).mdifferentiableAt (by simp)
  ext v w
  rw [l1Y e hU q s hs x hx hxu]
  change scale * (F.metric (origin + s / scale)).inner
      (f ((extChartAt (𝓡 3) q).symm x))
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ (extChartAt (𝓡 3) q).symm) x v)
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ (extChartAt (𝓡 3) q).symm) x w) = _
  rw [mfderiv_comp x hf hc]
  exact jU4 e hU R s hs ht hxu _ _
section xQ4
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : TopologicalSpace G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem dU0 (k : ℕ) :
    (V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k) ∈
      (V.flow (G.subsequence k)).interval :=
  ((V.flow (G.subsequence k)).aXf _).mp
    ⟨(G.embedding k).forward 0
      ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ G.limit.base⟩
noncomputable def bll
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i)) (k : ℕ) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier
      ((F (G.subsequence k)).slice
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).carrier ∞ :=
  cCx (G.embedding k) (G.exhaustion.ak0 k)
    (R (G.subsequence k)) 0
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
    (dU0 G k)
theorem pOF
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (q : G.limit.rS.carrier) (m : ℕ) {K : Set E}
    (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target) :
    TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (RiemannianMetric.c7 (M13.ado
          ((F (G.subsequence k)).metric
            ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
          (V.scale (G.subsequence k)) (V.aez (G.subsequence k)))
            (bll G F R k ∘ (extChartAt (𝓡 3) q).symm)))
      (iteratedFDeriv ℝ m ((G.limit.flow.metric 0).c7
        (extChartAt (𝓡 3) q).symm)) atTop K := by
  let c := extChartAt (𝓡 3) q
  have hconv := (ix5 P G q 0
    G.limit.zero_mem).aX1 m K hK hKc
  have himage : IsCompact (c.symm '' K) := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm q).mono hKc)
  obtain ⟨j, hj⟩ := G.aoZ himage
  apply hconv.congr
  filter_upwards [eventually_ge_atTop j] with k hk x hx
  have oD : c.symm '' K ⊆ G.exhaustion.space k :=
    hj.trans (G.exhaustion.avu hk)
  have h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  let W := c.target ∩ c.symm ⁻¹' G.exhaustion.space k
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) (G.exhaustion.ak0 k)
  have hxW : x ∈ W := ⟨hKc hx, oD (mem_image_of_mem c.symm hx)⟩
  have heq : (fun y => ContinuousLinearMap.a77
      (p := 2) (q := 2) (𝕜 := ℝ)
      (fun a b : Fin 3 => azQ (G.embedding k) q a b (0, y)))
      =ᶠ[𝓝 x] RiemannianMetric.c7 (M13.ado
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k)))
        (bll G F R k ∘ c.symm) := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact (l2g (G.embedding k)
      (G.exhaustion.ak0 k) q 0 h0 y hy.1 hy.2).trans
        (pOk (G.embedding k)
          (G.exhaustion.ak0 k) (R (G.subsequence k)) 0 h0
          (dU0 G k) q y hy.1 hy.2).symm
  exact (heq.iteratedFDeriv ℝ m).self_of_nhds
end xQ4
end PoincareMT.je
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private theorem i04
    {N A B F : Set X0} (cW : frontier N = (N ∩ F) ∪ (A ∪ B))
    (hAB : Disjoint A B) (hB : IsClosed B) (hF : IsClosed F) :
    IsOpen ((Subtype.val : frontier N → X0) ⁻¹' (A \ F)) := by
  have heq : (Subtype.val : frontier N → X0) ⁻¹' (A \ F) =
      (Subtype.val : frontier N → X0) ⁻¹' (F ∪ B)ᶜ := by
    ext x
    change (x.val ∈ A ∧ x.val ∉ F) ↔ x.val ∉ F ∪ B
    constructor
    · rintro ⟨ha, hf⟩ (hf' | hb)
      · exact hf hf'
      · exact disjoint_left.mp hAB ha hb
    · intro hx
      have hf : x.val ∉ F := fun hf => hx (Or.inl hf)
      have hb : x.val ∉ B := fun hb => hx (Or.inr hb)
      exact ⟨(cW.subset x.property).elim (fun h => (hf h.2).elim)
        (fun h => h.resolve_right hb), hf⟩
  rw [heq]
  exact (hF.union hB).isOpen_compl.preimage continuous_subtype_val
theorem ab5u {ι : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3) (phi : C(H0, H0))
    {R : Set X0} (hR : IsClosed R) {a b : ℝ}
    (hPL : j3 e (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    (hAB : Disjoint (R ∩ aau phi ⁻¹' {(a : C0)})
      (R ∩ aau phi ⁻¹' {(b : C0)})) :
    let q := aau phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    ∀ theta ∈ ({a, b} : Set ℝ),
      let S := R ∩ q ⁻¹' {(theta : C0)}
      let M := S \ frontier R
      ∃ hMN : M ⊆ N, ∀ x : M,
        (∀ gamma : FundamentalGroup M x,
          FundamentalGroup.map (ContinuousMap.inclusion hMN) x gamma = 1 →
            FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : M ⊆ S)) x gamma = 1) ∨
        ∃ (j : V2 → X0) (rim : C(Q, M)),
          e5 e j D ∧
          Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D N ∧
          (∀ z : Q, j z = (rim z : X0)) ∧
          (∀ z : D, j z ∈ frontier N ↔ (z : V2) ∈ Q) ∧
          (∀ z : D, j z ∉ frontier R) ∧
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            ((dO.acZ.map rim.continuous).map
              (ContinuousMap.inclusion (sdiff_subset : M ⊆ S)).continuous)) ≠ 1 := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  intro q N theta lX
  let S := R ∩ q ⁻¹' {(theta : C0)}
  let M := S \ frontier R
  have hclosed (t : C0) : IsClosed (R ∩ q ⁻¹' {t}) :=
    hR.inter (isClosed_singleton.preimage q.continuous)
  have hMF : M ⊆ frontier N := by
    intro x hx
    rw [cW]
    right
    rcases lX with rfl | rfl
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  have hMN : M ⊆ N := hMF.trans hPL.closed.frontier_subset
  have d0k : IsOpen ((Subtype.val : frontier N → X0) ⁻¹' M) := by
    rcases lX with rfl | rfl
    · exact i04 cW hAB (hclosed _) isClosed_frontier
    · rw [union_comm (R ∩ q ⁻¹' {(a : C0)})] at cW
      exact i04 cW hAB.symm (hclosed _) isClosed_frontier
  refine ⟨hMN, ?_⟩
  intro x
  obtain hker | ⟨j, rim, hj, hi, hjN, blP, kZ, anv⟩ :=
    acr.m87 e hPL hMN hMF d0k
      (ContinuousMap.inclusion (sdiff_subset : M ⊆ S)) x
  · exact Or.inl hker
  · refine Or.inr ⟨j, rim, hj, hi, hjN, blP, kZ, ?_, anv⟩
    intro z hz
    have avH := cW.symm.subset (Or.inl ⟨hjN z.property, hz⟩)
    have hzQ := (kZ z).mp avH
    exact (rim ⟨z, hzQ⟩).property.2 ((blP ⟨z, hzQ⟩) ▸ hz)
end PoincareMT.aY
end
