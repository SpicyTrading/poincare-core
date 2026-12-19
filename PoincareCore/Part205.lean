/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part199
import PoincareCore.Part200
import PoincareCore.Part197
local notation:max "Qa" => ContMDiffOn
local notation:max "Qb" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
local notation "IR2" => 𝓘(Real, Real × Real)
private theorem zL8
    {a b : Real} (hab : a ≤ b) {W : Set (Real × Real)} (hW : IsOpen W)
    (hI : Icc a b ×ˢ {(0 : Real)} ⊆ W) :
    ∃ η δ : Real, 0 < η ∧ 0 < δ ∧
      Ioo (a - η) (b + η) ×ˢ Ioo (-δ) δ ⊆ W := by
  obtain ⟨U, V, hU, hV, hIU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hW hI
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hIU ⟨le_rfl, hab⟩))
  obtain ⟨σ, hσ, hσU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hIU ⟨hab, le_rfl⟩))
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V rfl))
  let η := min ρ σ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηρ : η < ρ := by dsimp [η]; linarith [min_le_left ρ σ]
  have hησ : η < σ := by dsimp [η]; linarith [min_le_right ρ σ]
  refine ⟨η, δ, hη, hδ, ?_⟩
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  apply hUV
  constructor
  · by_cases hsa : s < a
    · apply hρU
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1]
    · by_cases hbs : b < s
      · apply hσU
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.2]
      · exact hIU ⟨le_of_not_gt hsa, le_of_not_gt hbs⟩
  · apply hδV
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using ht
theorem zL9
    {H h : S2 -> Real} (hH : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ H)
    (c : Real) (hreg : ∀ q, H q = c -> mfderiv (𝓡 2) 𝓘(Real, Real) H q ≠ 0)
    (p : S2) (hp : H p = c) (γ : Real -> S2)
    (hγ : ContMDiff 𝓘(Real, Real) (𝓡 2) ∞ γ) (cQW : Function.Injective γ)
    (fqS : ∀ t, Function.Injective (mfderiv 𝓘(Real, Real) (𝓡 2) γ t))
    (hγC : range γ ⊆ connectedComponentIn (H ⁻¹' {c}) p)
    {a b : Real} (hab : a ≤ b) (acP : ∀ s ∈ Icc a b, H =ᶠ[𝓝 (γ s)] h) :
    ∃ (η δ : Real) (e : Qb (Real × Real) S2),
      0 < η ∧ 0 < δ ∧ e.source = Ioo (a - η) (b + η) ×ˢ Ioo (-δ) δ ∧
      Qa IR2 (𝓡 2) ∞ e e.source ∧
      Qa (𝓡 2) IR2 ∞ e.symm e.target ∧
      (∀ s, e (s, 0) = γ s) ∧ ∀ z ∈ e.source, h (e z) = c + z.2 := by
  obtain ⟨ε, hε, F, hFs, hF, hFi, agO, ju⟩ :=
    zMa hH c hreg p hp γ hγ cQW fqS hγC
  let W : Set (Real × Real) := F.source ∩ F ⁻¹' interior {q : S2 | H q = h q}
  have hW : IsOpen W := hF.continuousOn.isOpen_inter_preimage F.open_source isOpen_interior
  have hIW : Icc a b ×ˢ {(0 : Real)} ⊆ W := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht0 : t = 0 := ht
    subst t
    constructor
    · rw [hFs]
      exact ⟨mem_univ _, by constructor <;> linarith⟩
    · change F (s, 0) ∈ interior {q : S2 | H q = h q}
      rw [agO]
      exact mem_interior_iff_mem_nhds.mpr (acP s hs)
  obtain ⟨η, δ, hη, hδ, afm⟩ := zL8 hab hW hIW
  let B : Set (Real × Real) := Ioo (a - η) (b + η) ×ˢ Ioo (-δ) δ
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  let e := F.restrOpen B hB
  have hes : e.source = B := by
    rw [F.restrOpen_source B hB]
    exact inter_eq_right.mpr (fun z hz => (afm hz).1)
  refine ⟨η, δ, e, hη, hδ, hes, hF.mono inter_subset_left,
    hFi.mono inter_subset_left, agO, ?_⟩
  intro z hz
  have hzB : z ∈ B := hes ▸ hz
  have hzW := afm hzB
  have heq : H (F z) = h (F z) :=
    interior_subset (s := {q : S2 | H q = h q}) hzW.2
  change h (F z) = c + z.2
  rw [← heq]
  exact ju z.1 z.2 ((hFs ▸ hzW.1).2)
theorem zMb
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p ->
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 -> q = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source) :
    let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
    ∀ q ∈ K, ∃ (γ : Real -> S2) (a b η δ : Real)
        (F : OpenPartialHomeomorph (Real × Real) S2),
      ContMDiff 𝓘(Real, Real) (𝓡 2) ∞ γ ∧ Topology.IsEmbedding γ ∧
      (∀ t, Function.Injective (mfderiv 𝓘(Real, Real) (𝓡 2) γ t)) ∧
      a < b ∧ γ '' Icc a b = connectedComponentIn K q ∧
      range (fun i : Fin 2 × Fin 2 => e (contact r i)) ∩ connectedComponentIn K q =
        {γ a, γ b} ∧ 0 < η ∧ 0 < δ ∧
      F.source = Ioo (a - η) (b + η) ×ˢ Ioo (-δ) δ ∧
      ContMDiffOn IR2 (𝓡 2) ∞ F F.source ∧
      ContMDiffOn (𝓡 2) IR2 ∞ F.symm F.target ∧
      (∀ s, F (s, 0) = γ s) ∧ ∀ z ∈ F.source, h (F z) = h p + z.2 := by
  let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
  obtain ⟨H, hH, hreg, acP, hKL, muK⟩ :=
    qvJ hh hunique e he0 hep he hei zF hr hrs
  obtain ⟨_, hlocal, axW⟩ :=
    qvK hh hunique e he0 hep he hei zF hr hrs H acP
  dsimp only
  intro q hq
  obtain ⟨γ, a, b, z, hγ, hγe, fqS, hab, hγI, hz, cUp⟩ := muK q hq
  have rP : range (fun i : Fin 2 × Fin 2 => e (contact r i)) ∩ connectedComponentIn K q =
      {γ a, γ b} := by
    apply Poincare.Topology.qvL
      hKL hz hγe hab hγI cUp hlocal
    intro x hx
    obtain ⟨δ, α, hδ, hα, hα0, _, hαL, hαK⟩ := axW x hx
    exact ⟨δ, hδ, α, hα, hα0, hαL, hαK⟩
  have hγC : range γ ⊆ connectedComponentIn (H ⁻¹' {h p}) q :=
    cUp ▸ sdiff_subset
  have zMc (s : Real) (hs : s ∈ Icc a b) : H =ᶠ[𝓝 (γ s)] h := by
    apply acP
    apply connectedComponentIn_subset K q
    rw [← hγI]
    exact mem_image_of_mem γ hs
  obtain ⟨η, δ, F, hη, hδ, hFs, hF, hFi, agO, ju⟩ :=
    zL9 hH (h p) hreg q (hKL hq) γ hγ hγe.injective
      fqS hγC hab.le zMc
  exact ⟨γ, a, b, η, δ, F, hγ, hγe, fqS, hab, hγI, rP, hη, hδ,
    hFs, hF, hFi, agO, ju⟩
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private theorem qyV
    {v : E3} (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    {y : E3} (hy : y ∈
      Poincare.Geometry.Euclidean.agE hv c s hs A ''
        ((fun p : S2 => aKu v p • (p : E3)) ''
          {p : S2 | 0 ≤ inner Real v (p : E3)})) :
    (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 := by
  rcases hy with ⟨z, ⟨p, _, rfl⟩, rfl⟩
  rw [Poincare.Geometry.Euclidean.dxg]
  exact mem_image_of_mem A (mem_closedBall_zero_iff.mpr
    (iIK v hv p))
theorem zSB
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (c : Real) {ε : Real} (hε : 0 < ε)
    (T : Qb (S1 × Real) S2)
    (hT : Qa Iprod (𝓡 2) ∞ T T.source)
    (hTi : Qa (𝓡 2) Iprod ∞ T.symm T.target)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 -> Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (a6w : ∀ p t, t ∈ Ioo (-ε) ε ->
      f (T (p, t)) = (c + t) • v + (γ p : E3))
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (a8f :
      ((fun x : Hemisphere.Plane v => c • v + (A x : E3)) '' closedBall 0 1) ∩
        range f = f '' range (fun p : S1 => T (p, 0))) :
    ∃ a : Real, 0 < a ∧ a < ε / 4 ∧ ∃ s : Real, ∃ hs : 0 < s,
      s < a / 8 ∧ ∃ ap9 apw : Qb E2 S2,
        closedBall 0 1 ⊆ ap9.source ∧ closedBall 0 1 ⊆ apw.source ∧
        Qa (𝓡 2) (𝓡 2) ∞ ap9 ap9.source ∧
        Qa (𝓡 2) (𝓡 2) ∞ ap9.symm ap9.target ∧
        Qa (𝓡 2) (𝓡 2) ∞ apw apw.source ∧
        Qa (𝓡 2) (𝓡 2) ∞ apw.symm apw.target ∧
        Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1) ∧
        ap9 '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, -a)) ∧
        apw '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, a)) ∧
        ap9 '' closedBall 0 1 ∪ T '' (univ ×ˢ Icc (-a) a) ∪
          apw '' closedBall 0 1 = univ ∧
        T '' (univ ×ˢ Icc (-a) a) =
          (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ ∧
        ∃ aWH aWI : Qb E2 S2,
          closedBall 0 1 ⊆ aWH.source ∧ closedBall 0 1 ⊆ aWI.source ∧
          Qa (𝓡 2) (𝓡 2) ∞ aWH aWH.source ∧
          Qa (𝓡 2) (𝓡 2) ∞ aWH.symm aWH.target ∧
          Qa (𝓡 2) (𝓡 2) ∞ aWI aWI.source ∧
          Qa (𝓡 2) (𝓡 2) ∞ aWI.symm aWI.target ∧
          aWH '' closedBall 0 1 = (ap9 '' ball 0 1)ᶜ ∧
          aWH '' ball 0 1 = (ap9 '' closedBall 0 1)ᶜ ∧
          aWI '' closedBall 0 1 = (apw '' ball 0 1)ᶜ ∧
          aWI '' ball 0 1 = (apw '' closedBall 0 1)ᶜ ∧
          ∃ aKt aKs : E2 -> E3,
            ContDiff Real ∞ aKt ∧ ContDiff Real ∞ aKs ∧
            Injective aKt ∧ Injective aKs ∧
            (∀ x, Injective (fderiv Real aKt x)) ∧
            (∀ x, Injective (fderiv Real aKs x)) ∧
            (∀ x, |inner Real v (aKt x) - (c - a)| < a / 2) ∧
            (∀ x, |inner Real v (aKs x) - (c + a)| < a / 2) ∧
            aKt '' closedBall (0 : E2) 1 =
              Poincare.Geometry.Euclidean.agE hv (c - a) s hs.ne' A ''
                ((fun p : S2 => aKu v p • (p : E3)) ''
                  {p : S2 | 0 ≤ inner Real v (p : E3)}) ∧
            aKs '' closedBall (0 : E2) 1 =
              Poincare.Geometry.Euclidean.agE hv (c + a) (-s)
                (neg_ne_zero.mpr hs.ne') A ''
                ((fun p : S2 => aKu v p • (p : E3)) ''
                  {p : S2 | 0 ≤ inner Real v (p : E3)}) ∧
            ∃ ayM ay8 : S2 -> E3,
              _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ayM ∧
              _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ay8 ∧
              Disjoint (range ayM) (range ay8) ∧
              (∀ x ∈ closedBall 0 1, ayM (aWH x) = aKt x) ∧
              (∀ x ∈ closedBall 0 1, ay8 (aWI x) = aKs x) ∧
              (∀ y ∈ ap9 '' closedBall 0 1, ayM y = f y) ∧
              (∀ y ∈ apw '' closedBall 0 1, ay8 y = f y) ∧
              range ayM = aKt '' closedBall 0 1 ∪ f '' (ap9 '' closedBall 0 1) ∧
              range ay8 = aKs '' closedBall 0 1 ∪ f '' (apw '' closedBall 0 1) ∧
              (∀ t ∈ Icc (-(2 * a)) (2 * a),
                ((fun x : Hemisphere.Plane v => (c + t) • v + (A x : E3)) ''
                  closedBall 0 1) ∩ range f = f '' range (fun q : S1 => T (q, t))) := by
  obtain ⟨δ, hδ, hδε, aum⟩ := zSC
    hf.contMDiff.continuous hf.isEmbedding.injective hv c hε T hsource
      γ a6w A fq a8f
  obtain ⟨U, hUs, hU, hUi, jGY⟩ := iIA
    T hT hTi hsource 0 1 one_ne_zero (r := δ) hδ (by simpa using hδε)
  have hUeq (p : S1) (t : Real) : U (p, t) = T (p, t) := by
    simpa using jGY p t
  obtain ⟨a, ha, haδ, ha1, d, hd, hdi, aMf, q, hmatch,
    ap9, apw, mwr, mws, heM, mwt, heP, mwu, qyW, mwv,
    qyX, mww, zSD, zSE, j8t, mwx, mwy⟩ :=
    zHd hδ U hU hUi hUs
  have haε : a < ε / 4 := by linarith
  have zSF : a < δ := by linarith
  have kF : 0 < a / 2 := by positivity
  obtain ⟨dG6, cK3, hIs, hOs, hI, hIi, hO, hOi, hIc, hIb, hOc, hOb,
    dfb, dfc, zSG, zSH, hTP, zSI, hTM, zSJ,
    qyY, qyZ, zSK, zSL, zSM, zSN⟩ :=
    zHF ha haδ ha1 U hU hUi hUs d hd hdi aMf q hmatch
  have zSO (p : S1) (t : Real) (ht : t ∈ Ioo (-(a / 2)) (a / 2)) :
      f (dfb (p, t)) = (c + a + t) • v + (γ p : E3) := by
    rw [qyY, hUeq, a6w p (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 2
    ring
  have zSP (p : S1) (t : Real) (ht : t ∈ Ioo (-(a / 2)) (a / 2)) :
      f (dfc (p, t)) = (c - a - t) • v + (γ p : E3) := by
    rw [qyZ, hUeq, a6w p (-a - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    congr 2
    ring
  have c30 :
      ((fun x : Hemisphere.Plane v => (c + a) • v + (A x : E3)) '' closedBall 0 1) ∩
        range f = f '' range (fun p : S1 => dfb (p, 0)) := by
    simpa only [qyY, hUeq, add_zero] using aum a ⟨by linarith, zSF.le⟩
  have zSQ :
      ((fun x : Hemisphere.Plane v => (c - a) • v + (A x : E3)) '' closedBall 0 1) ∩
        range f = f '' range (fun p : S1 => dfc (p, 0)) := by
    simpa only [qyZ, hUeq, sub_zero, sub_eq_add_neg, neg_zero, add_zero] using
      aum (-a) ⟨by linarith, by linarith⟩
  obtain ⟨δP, hδP, cLb⟩ :=
    qy0
      hf hv (c + a) kF kF dfb hTP zSI zSG γ hγ zSO
      A fq c30 dG6 hIs hI hIi zSK zSM
  obtain ⟨δM, hδM, b2Q⟩ :=
    zSR
      hf hv (c - a) kF kF dfc hTM zSJ zSH γ hγ zSP
      A fq zSQ cK3 hOs hO hOi zSL zSN
  let s := min (min δM δP) (a / 8) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsM : s < δM := by
    dsimp [s]
    linarith [min_le_left (min δM δP) (a / 8), min_le_left δM δP]
  have hsP : s < δP := by
    dsimp [s]
    linarith [min_le_left (min δM δP) (a / 8), min_le_right δM δP]
  have hsa : s < a / 8 := by
    dsimp [s]
    linarith [min_le_right (min δM δP) (a / 8)]
  obtain ⟨aWI, hdP, mwz, mwA, iJs, mwB, _, _, _,
    aKs, hgP, zSS, zST, _, _, mwC, _, _, qy1, ay8, hfP,
    zSU, zSV, qy2⟩ := cLb (-s) (by linarith) (by linarith)
  obtain ⟨aWH, hdM, mwD, mwE, mwF, mwG, _, _, _,
    aKt, hgM, zSW, zSX, _, _, mwH, _, _, qy3, ayM, hfM,
    zSY, zSZ, qy4⟩ := b2Q s hsM hs
  have zS0 : aWH '' closedBall 0 1 = (ap9 '' ball 0 1)ᶜ := by
    rw [mwF, hOc, mwv]
  have j8u : aWH '' ball 0 1 = (ap9 '' closedBall 0 1)ᶜ := by
    rw [mwG, hOb, qyW]
  have zS1 : aWI '' closedBall 0 1 = (apw '' ball 0 1)ᶜ := by
    rw [iJs, hIc, mww, compl_compl]
  have j8v : aWI '' ball 0 1 = (apw '' closedBall 0 1)ᶜ := by
    rw [mwB, hIb, qyX, compl_compl]
  have aSe (y : E3)
      (hy : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1)
      (hyt : |inner Real v y - c| ≤ 2 * a)
      (p : S2) (hpy : f p = y) :
      ∃ w : S1, p = U (w, inner Real v y - c) := by
    let t := inner Real v y - c
    have ht : t ∈ Icc (-δ) δ := by
      have h := abs_le.mp hyt
      exact ⟨by dsimp [t]; linarith [h.1], by dsimp [t]; linarith [h.2]⟩
    obtain ⟨z, hz, r8⟩ := hy
    have efi : y ∈
        (fun x : Hemisphere.Plane v => (c + t) • v + (A x : E3)) '' closedBall 0 1 := by
      refine ⟨z, hz, ?_⟩
      have heq := (Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply y
      change inner Real v y • v +
        ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) = y at heq
      rw [← r8] at heq
      rw [show c + t = inner Real v y by dsimp [t]; ring]
      exact heq
    obtain ⟨p', ⟨w, rfl⟩, hw⟩ := (aum t ht) ▸
      (show y ∈ ((fun x : Hemisphere.Plane v => (c + t) • v + (A x : E3)) ''
        closedBall 0 1) ∩ range f from ⟨efi, ⟨p, hpy⟩⟩)
    refine ⟨w, ?_⟩
    rw [hUeq]
    exact hf.isEmbedding.injective (hpy.trans hw.symm)
  have zS2 : Disjoint (aKt '' closedBall 0 1) (f '' (apw '' closedBall 0 1)) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨p, hp, hpx⟩
    have oT := abs_lt.mp (mwH x)
    have ht : |inner Real v (aKt x) - c| ≤ 2 * a := by
      apply abs_le.mpr
      constructor <;> linarith
    obtain ⟨w, hpw⟩ := aSe (aKt x)
      (qyV hv (c - a) s hs.ne' A
        (qy3 ▸ mem_image_of_mem aKt hx)) ht p hpx
    rw [qyX] at hp
    apply hp
    let t := inner Real v (aKt x) - c
    have ht2 : |t| ≤ 2 * a := ht
    have hpos : 0 < 1 + t := by
      have := (abs_le.mp ht2).1
      linarith
    refine ⟨(1 + t) • ((q.symm w : S1) : E2), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
        norm_eq_of_mem_sphere, mul_one]
      dsimp [t]
      linarith
    · rw [hmatch _ t ht2, q.apply_symm_apply]
      exact hpw.symm
  have zS3 : Disjoint (aKs '' closedBall 0 1) (f '' (ap9 '' closedBall 0 1)) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨p, hp, hpx⟩
    have oT := abs_lt.mp (mwC x)
    have ht : |inner Real v (aKs x) - c| ≤ 2 * a := by
      apply abs_le.mpr
      constructor <;> linarith
    obtain ⟨w, hpw⟩ := aSe (aKs x)
      (qyV hv (c + a) (-s) (neg_ne_zero.mpr hs.ne') A
        (qy1 ▸ mem_image_of_mem aKs hx)) ht p hpx
    rw [qyW] at hp
    obtain ⟨z, hz, hzp⟩ := hp
    let t := inner Real v (aKs x) - c
    have ht2 : |t| ≤ 2 * a := ht
    have hpos : 0 < 1 + t := by
      have := (abs_le.mp ht2).1
      linarith
    have hnorm : ‖(1 + t) • ((q.symm w : S1) : E2)‖ = 1 + t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_eq_of_mem_sphere, mul_one]
    have hzs : z ∈ d.source := aMf
      ((closedBall_subset_closedBall (by linarith)) hz)
    have hrs : (1 + t) • ((q.symm w : S1) : E2) ∈ d.source := aMf
      (mem_closedBall_zero_iff.mpr (by rw [hnorm]; linarith [(abs_le.mp ht2).2]))
    have dPW : z = (1 + t) • ((q.symm w : S1) : E2) := d.injOn hzs hrs (by
      rw [hmatch _ t ht2, q.apply_symm_apply]
      exact hzp.trans hpw)
    have bXe := mem_closedBall_zero_iff.mp hz
    rw [dPW, hnorm] at bXe
    dsimp [t] at bXe
    linarith
  have efj : Disjoint (aKt '' closedBall 0 1) (aKs '' closedBall 0 1) := by
    apply disjoint_left.mpr
    rintro y ⟨x, _, rfl⟩ ⟨z, _, hz⟩
    have hm := abs_lt.mp (mwH x)
    have hp := abs_lt.mp (mwC z)
    rw [hz] at hp
    linarith
  have zS4 : Disjoint (f '' (ap9 '' closedBall 0 1))
      (f '' (apw '' closedBall 0 1)) :=
    j8t.image hf.isEmbedding.injective.injOn (subset_univ _) (subset_univ _)
  have zS5 : Disjoint (range ayM) (range ay8) := by
    rw [qy4, qy2, j8u, j8v, compl_compl, compl_compl]
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨efj, zS2⟩,
        disjoint_union_right.mpr ⟨zS3.symm, zS4⟩⟩
  have qy5 : U '' (univ ×ˢ Icc (-a) a) = T '' (univ ×ˢ Icc (-a) a) := by
    apply image_congr
    rintro ⟨p, t⟩ _
    exact hUeq p t
  refine ⟨a, ha, haε, s, hs, hsa, ap9, apw, mwr, mws,
    heM, mwt, heP, mwu, j8t, ?_, ?_, ?_, ?_,
    aWH, aWI, mwE, mwA, hdM, mwD, hdP, mwz,
    zS0, j8u, zS1, j8v, aKt, aKs, hgM, hgP,
    zSW, zSS, zSX, zST, mwH, mwC, qy3, qy1,
    ayM, ay8, hfM, hfP, zS5, zSY, zSU, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hUeq] using zSD
  · simpa only [hUeq] using zSE
  · simpa only [qy5] using mwx
  · simpa only [qy5] using mwy
  · intro y hy
    exact zSZ y (by simpa only [j8u, mem_compl_iff, not_not] using hy)
  · intro y hy
    exact zSV y (by simpa only [j8v, mem_compl_iff, not_not] using hy)
  · simpa only [j8u, compl_compl] using qy4
  · simpa only [j8v, compl_compl] using qy2
  · intro t ht
    exact aum t ⟨by linarith [ht.1], by linarith [ht.2]⟩
end Poincare.Manifold.kG
end
end
