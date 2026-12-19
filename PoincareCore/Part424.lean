/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part420
import PoincareCore.Part421
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
private theorem lr8
    {s t X Z G R Q a b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : a ≤ 1 / 200) (hb : b ≤ 1 / 200)
    (hscalar : |s * Q - 1| ≤ 1 / 100) (bFM : |t * Q - 1| ≤ 1 / 100)
    (hZ : Z ^ 2 ≤ X)
    (hlo : (1 - a) * s * X ≤ G) (hhi : G ≤ (1 + a) * s * X)
    (hlo' : (1 - b) * t ≤ G) (bZX : G ≤ (1 + b) * t)
    (b59 : (49 / 100 : ℝ) * X - (1 / 2 : ℝ) * Z ^ 2 ≤ R)
    (b1x : R ≤ 1 / 100) :
    (0.9 : ℝ) ≤ |Z| ∧ |Z| ≤ (1.1 : ℝ) := by
  have hX : 0 ≤ X := (sq_nonneg Z).trans hZ
  have hsq := abs_le.mp hscalar
  have htq := abs_le.mp bFM
  have hQ : 0 < Q := by
    by_contra h
    have atw := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt h)
    linarith
  have hst : (0.95 : ℝ) * s ≤ t := by
    apply (mul_le_mul_iff_left₀ hQ).mp
    nlinarith
  have hts : t ≤ (1.05 : ℝ) * s := by
    apply (mul_le_mul_iff_left₀ hQ).mp
    nlinarith
  have nW : (0.995 : ℝ) * s * X ≤ G := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hs.le hX)]
  have tW : G ≤ (1.005 : ℝ) * s * X := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hs.le hX)]
  have bRW : (0.995 : ℝ) * t ≤ G := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  have b8Y : G ≤ (1.005 : ℝ) * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  have oWi : (0.9 : ℝ) ≤ X := by
    by_contra h
    have hp := mul_pos hs (sub_pos.mpr (lt_of_not_ge h))
    nlinarith
  have oWj : X ≤ (1.1 : ℝ) := by
    by_contra h
    have hp := mul_pos hs (sub_pos.mpr (lt_of_not_ge h))
    nlinarith
  constructor
  · by_contra h
    have habs : |Z| < (0.9 : ℝ) := lt_of_not_ge h
    have bZG : Z ^ 2 < (0.9 : ℝ) ^ 2 := by nlinarith [sq_abs Z, abs_nonneg Z]
    nlinarith
  · by_contra h
    have habs : (1.1 : ℝ) < |Z| := lt_of_not_ge h
    nlinarith [sq_abs Z, abs_nonneg Z]
theorem vrU :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ x ∈ N.carrier ∩ N'.carrier,
          let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
            N'.cO (N'.dD x) (0, 1)
          let u := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
          (0.9 : ℝ) ≤ |u.2| ∧ |u.2| ≤ (1.1 : ℝ) := by
  obtain ⟨ε₁, hε₁, cQ, hscalar⟩ :=
    lr9.{u} (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨ε₂, hε₂, _, asQ⟩ := eQi.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' x hx
  let D := N.connection
  let z := N.dD x
  let z' := N'.dD x
  let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO z' (0, 1)
  let u := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
  let X := ada 0 z u u
  have hz : z ∈ N.acG := N.aa3 x hx.1
  have hz' : z' ∈ N'.acG := N'.aa3 x hx.2
  have hmap : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u = w :=
    N.c1h hx.1 w
  have cmk : N.cO z = x := N.aif hx.1
  have fhO : N'.cO z' = x := N'.aif hx.2
  have hunit : ada 0 z' (0, 1) (0, 1) = 1 := by
    simp [ada]
  have hZ : u.2 ^ 2 ≤ X := by
    have dAn : 0 ≤ inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 u.1)
        (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 u.1) :=
      real_inner_self_nonneg
    dsimp [X, ada]
    nlinarith
  have d7 := N.bAA hz.2 u
  change (1 - N.epsilon) * N.scale ^ 2 * X ≤
      g.inner (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u) ∧
      g.inner (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u) ≤
      (1 + N.epsilon) * N.scale ^ 2 * X at d7
  rw [hmap, cmk] at d7
  have aMg := N'.bAA hz'.2 (0, 1)
  rw [hunit, mul_one, mul_one] at aMg
  change (1 - N'.epsilon) * N'.scale ^ 2 ≤ g.inner (N'.cO z') w w ∧
    g.inner (N'.cO z') w w ≤ (1 + N'.epsilon) * N'.scale ^ 2 at aMg
  rw [fhO] at aMg
  have cIy := asQ N D (hN.trans (min_le_right _ _)) z hz u
  rw [hmap, cmk] at cIy
  have d8L := asQ N' D (hN'.trans (min_le_right _ _)) z' hz' (0, 1)
  rw [hunit, fhO] at d8L
  have b59 : (49 / 100 : ℝ) * X - (1 / 2 : ℝ) * u.2 ^ 2 ≤ D.e4 x w w := by
    have h := (abs_le.mp cIy).1
    change -(1 / 100 * X) ≤ D.e4 x w w - 1 / 2 * (X - u.2 ^ 2) at h
    linarith
  have b1x : D.e4 x w w ≤ 1 / 100 := by
    have h := (abs_le.mp d8L).2
    change D.e4 x w w - 1 / 2 * (1 - (1 : ℝ) ^ 2) ≤ 1 / 100 * 1 at h
    norm_num at h
    exact h
  exact lr8 (sq_pos_of_pos N.iO)
    (sq_pos_of_pos N'.iO)
    ((hN.trans (min_le_left _ _)).trans cQ)
    ((hN'.trans (min_le_left _ _)).trans cQ)
    (hscalar N D (hN.trans (min_le_left _ _)) x (subset_closure hx.1))
    (hscalar N' D (hN'.trans (min_le_left _ _)) x (subset_closure hx.2))
    hZ d7.1 d7.2 aMg.1 aMg.2 b59 b1x
variable {M : Type u} [Qb M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vrV (N N' : d9 g) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hx : N'.cO (q, s) ∈ N.carrier) :
    HasDerivAt (fun t : ℝ => (N.dD (N'.cO (q, t))).2)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD
        (N'.cO (q, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (q, s) (0, 1))).2 s := by
  have hmap := (N'.acz.contMDiffAt
    (N'.aJf.mem_nhds
      (show (q, s) ∈ N'.acG from ⟨mem_univ _, hs⟩))).mdifferentiableAt (by simp)
  have hinv := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hpair := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) q s).prodMk
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s)
  have hcomp := hinv.hasMFDerivAt.comp s (hmap.hasMFDerivAt.comp s hpair)
  have hsnd := (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
    (N.dD (N'.cO (q, s)))).comp s hcomp
  exact hsnd.hasFDerivAt.hasDerivAt
theorem oWe :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        N'.cO (q, s) ∈ N.carrier →
          (0.9 : ℝ) ≤ |deriv
            (fun t : ℝ => (N.dD (N'.cO (q, t))).2) s| ∧
          |deriv (fun t : ℝ => (N.dD (N'.cO (q, t))).2) s| ≤
            (1.1 : ℝ) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := vrU.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' q s hs hx
  have hz : (q, s) ∈ N'.acG := ⟨mem_univ _, hs⟩
  have h := hbounds N N' hN hN' (N'.cO (q, s))
    ⟨hx, N'.acj hz⟩
  rw [N'.aib hz] at h
  rw [(N.vrV N' q hs hx).deriv]
  exact h
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric IsManifold
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
set_option maxHeartbeats 2000000 in
theorem adfi
    (hS : ca5)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (P : PoincareMT.ata
      M C2.puncture C2.carrier)
    (hcompact : IsCompact (C1.carrier ∪ C2.carrier)) :
    let L := C1.epsilon⁻¹
    let N := C1
    let Y := C1.carrier ∪ C2.carrier
    let K : ℝ → Set M := fun s => C1.carrier \ N.region s L
    let V : ℝ → Set M := fun s => interior (K s)
    let W : ℝ → Set M := fun s => Y \ K s
    let Q : ℝ → Set M := fun s => Y \ V s
    let Sigma : ℝ → Set M :=
      fun s => N.cO '' (univ ×ˢ ({s} : Set ℝ))
    let D2 := aAL C2.puncture
    ∃ v ∈ Ioo (-L) L,
      (Y \ C2.carrier) ⊆ V v ∧
      (∀ a b : ℝ, v < a → a < b → b < L →
        IsOpen (V b) ∧ IsOpen (W a) ∧
        closure (W a) = Q a ∧ interior (Q a) = W a ∧
        IsCompact (Q a) ∧ Q a ⊆ C2.carrier ∧
        frontier (W a) = Sigma a ∧ frontier (V b) = Sigma b ∧
        V b ∪ W a = Y ∧ V b ∩ W a = N.region a b ∧
        N.region a b = N.cO '' (univ ×ˢ Ioo a b) ∧
        N.cO '' (univ ×ˢ Icc a b) ⊆ C2.carrier) ∧
      let +nondep c := (v + L) / 2
      let +nondep h := (L - v) / 4
      let Omega : Set e8 := univ ×ˢ Ioo (-1 : ℝ) 1
      let kappa : e8 → M :=
        fun z => N.cO (z.1, c + h * z.2)
      0 < h ∧ v < c - h ∧ c + h < L ∧
      ∃ F : e8 → vG,
        MapsTo F Omega D2 ∧ EqOn (P.cover ∘ F) kappa Omega ∧
        IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F Omega ∧
        InjOn F Omega ∧
        Disjoint (F '' Omega) ((fun z => -F z) '' Omega) ∧
        D2 ∩ P.cover ⁻¹' (kappa '' Omega) =
          F '' Omega ∪ (fun z => -F z) '' Omega ∧
        let +nondep q0 := (N.dD N.bYY).1
        let +nondep pole := -F (q0, 0)
        let +nondep theta := aK0 pole
        let +nondep psi := fun z : e8 => theta (F z)
        bIR psi ∧
        ∃ (S : aY1 psi (1 / 4))
          (e : OpenPartialHomeomorph E3 vG),
          e.source = ball 0 (S.radial (7 / 8)) ∧
          e.target = (fun x : E3 => theta.symm (S.chart x)) ''
            ball 0 (S.radial (7 / 8)) ∧
          (e : E3 → vG) =
            (fun x => theta.symm (S.chart x)) ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
          Disjoint e.target ((fun x : vG => -x) '' e.target) ∧
          (∀ (q : aZ) (t : ℝ), t ∈ Icc (1 / 4) (7 / 8) →
            e (S.radial t • (S.amf q).val) = F (q, S.side * t) ∧
            e.symm (F (q, S.side * t)) =
              S.radial t • (S.amf q).val) ∧
          (∀ t ∈ Icc (1 / 4 : ℝ) (7 / 8),
            let D := e '' closedBall 0 (S.radial t)
            IsCompact D ∧ IsConnected D ∧
            interior D = e '' ball 0 (S.radial t) ∧
            frontier D = F '' (univ ×ˢ ({S.side * t} : Set ℝ)) ∧
            Disjoint D ((fun x : vG => -x) '' D)) ∧
          let s : ℝ → ℝ := fun t => c + h * (S.side * t)
          let D : ℝ → Set vG :=
            fun t => e '' closedBall 0 (S.radial t)
          let Qt : ℝ → Set vG :=
            fun t => D2 ∩ P.cover ⁻¹' Q (s t)
          let Wt : ℝ → Set vG :=
            fun t => D2 ∩ P.cover ⁻¹' W (s t)
          (∀ t ∈ Icc (1 / 2 : ℝ) (13 / 16),
            s t ∈ Ioo v L ∧ IsCompact (Qt t) ∧
            interior (Qt t) = Wt t ∧
            frontier (Qt t) = frontier (D t) ∪
              (fun x : vG => -x) '' frontier (D t) ∧
            (fun x : vG => -x) '' Qt t = Qt t) ∧
          ((S.side = -1 ∧
            ∀ t ∈ Icc (1 / 2 : ℝ) (13 / 16),
              Qt t = D t ∪ (fun x : vG => -x) '' D t ∧
              Wt t = interior (D t) ∪
                (fun x : vG => -x) '' interior (D t)) ∨
           (S.side = 1 ∧
            ∀ t ∈ Icc (1 / 2 : ℝ) (13 / 16),
              Qt t = (interior (D t) ∪
                (fun x : vG => -x) '' interior (D t))ᶜ ∧
              Wt t = (D t ∪ (fun x : vG => -x) '' D t)ᶜ)) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := C1.epsilon⁻¹
  let N := C1
  let Y := C1.carrier ∪ C2.carrier
  let K (s : ℝ) := C1.carrier \ N.region s L
  let V (s : ℝ) := interior (K s)
  let W (s : ℝ) := Y \ K s
  let Q (s : ℝ) := Y \ V s
  let Sigma (s : ℝ) := N.cO '' (univ ×ˢ ({s} : Set ℝ))
  let D2 := aAL C2.puncture
  obtain ⟨v, hv, adr, ahw⟩ :=
    rR7 C1 C2 hcompact
  refine ⟨v, hv, adr, ahw, ?_⟩
  let c := (v + L) / 2
  let h := (L - v) / 4
  let Omega : Set e8 := univ ×ˢ Ioo (-1 : ℝ) 1
  let kappa (z : e8) := N.cO (z.1, c + h * z.2)
  have hh : 0 < h := by dsimp [h, L]; linarith [hv.2]
  have fTJ : v < c - h := by dsimp [c, h]; linarith [hv.2]
  have gDP : c + h < L := by dsimp [c, h]; linarith [hv.2]
  have sW {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
      c + h * s ∈ Icc (c - h) (c + h) := by
    have hlo := mul_le_mul_of_nonneg_left hs.1 hh.le
    have hhi := mul_le_mul_of_nonneg_left hs.2 hh.le
    constructor <;> linarith
  have hdom (z : e8) (hz : z ∈ Omega) :
      (z.1, c + h * z.2) ∈ N.acG := by
    have hb := sW ⟨hz.2.1.le, hz.2.2.le⟩
    refine ⟨mem_univ _, ?_⟩
    exact ⟨hv.1.trans (fTJ.trans_le hb.1), hb.2.trans_lt gDP⟩
  have abC : N.cO '' (univ ×ˢ Icc (c - h) (c + h)) ⊆ C2.carrier :=
    (ahw (c - h) (c + h) fTJ (by linarith) gDP).2.2.2.2.2.2.2.2.2.2.2
  have hkU : MapsTo kappa Omega C2.carrier := by
    intro z hz
    exact abC ⟨(z.1, c + h * z.2),
      ⟨mem_univ _, sW ⟨hz.2.1.le, hz.2.2.le⟩⟩, rfl⟩
  let height : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toFun := fun s => c + h * s
      invFun := fun s => (s - c) / h
      left_inv := by intro s; field_simp [hh.ne']; ring
      right_inv := by intro s; field_simp [hh.ne']; ring
      contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
      contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const h).contMDiff }
  let A := (Diffeomorph.refl (𝓡 2) aZ ∞).prodCongr height
  have blh : N.aB4.source = N.acG := N.c6o
  let n : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 M ∞ :=
    { toPartialEquiv := N.aB4.toPartialEquiv
      open_source := N.aB4.open_source
      open_target := N.aB4.open_target
      contMDiffOn_toFun := N.ggn
      contMDiffOn_invFun := N.ggo }
  have i6p : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      N.cO N.acG :=
    fun z => ⟨n, blh.symm ▸ z.2, fun _ _ => rfl⟩
  have gNJ : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      kappa Omega := by
    intro z
    exact (A.isLocalDiffeomorph z.1).comp (𝓡 3) M (i6p ⟨A z.1, hdom z.1 z.2⟩)
  have bB0 : InjOn kappa Omega := by
    intro z hz w hw heq
    exact A.injective (N.aB4.injOn
      (blh.symm ▸ hdom z hz) (blh.symm ▸ hdom w hw) heq)
  let q0 := (N.dD N.bYY).1
  have hzero : (q0, 0) ∈ Omega := ⟨mem_univ _, by norm_num, by norm_num⟩
  obtain ⟨x0, hx0, np7⟩ := P.image_eq.symm.subset (hkU hzero)
  obtain ⟨F, _hbase, hFD, hFc, cDt, awv, _hnegD, _hnegc, _hnegloc, _hneginj,
    bt9, aHl⟩ :=
    ata.rRU P kappa
      (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by constructor <;> norm_num)
      gNJ bB0 hkU q0 x0 hx0 np7
  obtain ⟨aad, S, e, hes, het, hef, hed, b5z, i6l, acX, ahJ⟩ :=
    addq hS F cDt awv bt9 q0
  refine ⟨hh, fTJ, gDP, F, hFD, hFc, cDt, awv, bt9, aHl,
    aad, S, e, hes, het, hef, hed, b5z, i6l, acX, ahJ, ?_⟩
  let s (t : ℝ) := c + h * (S.side * t)
  let D (t : ℝ) := e '' closedBall 0 (S.radial t)
  let Qt (t : ℝ) := D2 ∩ P.cover ⁻¹' Q (s t)
  let Wt (t : ℝ) := D2 ∩ P.cover ⁻¹' W (s t)
  let bpJ : vG ≃ₜ vG :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  have bS9 (Z : Set vG) (x : vG) :
      x ∈ bpJ '' Z ↔ -x ∈ Z := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      change -y = x at hxy
      simpa only [← hxy, neg_neg] using hy
    · intro hx
      exact ⟨-x, hx, neg_neg x⟩
  have c6p {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
      t ∈ Ico (1 / 4 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have bj3 {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
      S.side * t ∈ Ioo (-1 : ℝ) 1 := by
    rcases mul_self_eq_one_iff.mp S.dBP with hs | hs
    · rw [hs, one_mul]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hs, neg_one_mul]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have dfw {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
      s t ∈ Ioo v L := by
    have hb := sW ⟨(bj3 ht).1.le, (bj3 ht).2.le⟩
    exact ⟨fTJ.trans_le hb.1, hb.2.trans_lt gDP⟩
  have sO {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
      D2 ∩ P.cover ⁻¹' Sigma (c + h * u) =
        F '' (univ ×ˢ ({u} : Set ℝ)) ∪
          bpJ '' (F '' (univ ×ˢ ({u} : Set ℝ))) := by
    ext x
    constructor
    · rintro ⟨hxD, z, hz, hzx⟩
      rcases z with ⟨q, r⟩
      have hr : r = c + h * u := hz.2
      subst r
      have hzO : (q, u) ∈ Omega := ⟨mem_univ _, hu⟩
      have hc : P.cover x = P.cover (F (q, u)) := hzx.symm.trans (hFc hzO).symm
      rcases (P.fibers x (F (q, u)) hxD (hFD hzO)).mp hc with hq | hq
      · exact Or.inl ⟨(q, u), ⟨mem_univ _, rfl⟩, hq.symm⟩
      · exact Or.inr ⟨F (q, u), ⟨(q, u), ⟨mem_univ _, rfl⟩, rfl⟩, hq.symm⟩
    · rintro (⟨⟨q, r⟩, ⟨_, hr⟩, rfl⟩ | ⟨y, ⟨⟨q, r⟩, ⟨_, hr⟩, rfl⟩, rfl⟩)
      · have hr' : r = u := hr
        subst r
        have hzO : (q, u) ∈ Omega := ⟨mem_univ _, hu⟩
        exact ⟨hFD hzO, (q, c + h * u), ⟨mem_univ _, rfl⟩, (hFc hzO).symm⟩
      · have hr' : r = u := hr
        subst r
        have hzO : (q, u) ∈ Omega := ⟨mem_univ _, hu⟩
        refine ⟨(dKR _ _).mpr (hFD hzO), ?_⟩
        change P.cover (-F (q, u)) ∈ Sigma (c + h * u)
        rw [ata.d07 P (hFD hzO)]
        exact ⟨(q, c + h * u), ⟨mem_univ _, rfl⟩, (hFc hzO).symm⟩
  have htop (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (13 / 16)) :
      s t ∈ Ioo v L ∧ IsCompact (Qt t) ∧
        interior (Qt t) = Wt t ∧
        frontier (Qt t) = frontier (D t) ∪ bpJ '' frontier (D t) ∧
        bpJ '' Qt t = Qt t := by
    have ht' : t ∈ Icc (1 / 4 : ℝ) (7 / 8) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs := dfw ht'
    obtain ⟨_, hWo, jCm, hQi, hQc, hQC2, hWf, _⟩ :=
      ahw (s t) ((s t + L) / 2) hs.1 (by linarith [hs.2]) (by linarith [hs.2])
    have hQf : frontier (Q (s t)) = Sigma (s t) := by
      rw [hQc.isClosed.frontier_eq, hQi]
      rw [hWo.frontier_eq, jCm] at hWf
      exact hWf
    obtain ⟨adfo, hiQt, rR8, hnQt⟩ :=
      ata.adfr P hQc hQC2
    refine ⟨hs, adfo, ?_, ?_, hnQt⟩
    · simpa only [hQi] using hiQt
    · rw [hQf] at rR8
      rw [rR8, sO (bj3 ht'), (ahJ t ht').2.2.2.1]
  have kxe (t u : ℝ) (ht : t ∈ Icc (1 / 4 : ℝ) (7 / 8))
      (hu : u ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
      F (q0, S.side * u) ∈ Qt t ↔ s t ≤ s u := by
    have huO : (q0, S.side * u) ∈ Omega := ⟨mem_univ _, bj3 hu⟩
    have hyN : N.cO (q0, s u) ∈ N.aB4.target :=
      N.acj (hdom _ huO)
    have ju : (N.dD (N.cO (q0, s u))).2 = s u := by
      rw [N.aon _ (hdom _ huO).2]
    have hs := dfw ht
    obtain ⟨_, _, _, hVi, _⟩ :=
      C1.bNQ ⟨hv.1.trans hs.1, hs.2⟩
    have gKd : N.cO (q0, s u) ∈ V (s t) ↔ s u < s t := by
      change N.cO (q0, s u) ∈
        interior (C1.carrier \ C1.region (s t) C1.epsilon⁻¹) ↔ s u < s t
      rw [hVi]
      constructor
      · rintro (hx | hx)
        · rw [C1.al8] at hx
          exact False.elim (hx.2 hyN)
        · have hlt : (N.dD (N.cO (q0, s u))).2 < s t :=
            hx.2.2
          rwa [ju] at hlt
      · intro hlt
        refine Or.inr ⟨hyN, ?_, ?_⟩
        · rw [ju]
          exact hv.1.trans (dfw hu).1
        · rwa [ju]
    constructor
    · intro hx
      have hnot : N.cO (q0, s u) ∉ V (s t) := by
        simpa only [show P.cover (F (q0, S.side * u)) =
          N.cO (q0, s u) from hFc huO] using hx.2.2
      exact le_of_not_gt (fun hlt => hnot (gKd.mpr hlt))
    · intro hle
      refine ⟨hFD huO, ?_⟩
      change P.cover (F (q0, S.side * u)) ∈ Y \ V (s t)
      rw [show P.cover (F (q0, S.side * u)) =
        N.cO (q0, s u) from hFc huO]
      exact ⟨Or.inl (C1.b8n hyN),
        fun hx => (not_lt_of_ge hle) (gKd.mp hx)⟩
  have hcases (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (13 / 16)) :
      (S.side = -1 →
        Qt t = D t ∪ bpJ '' D t ∧
          Wt t = interior (D t) ∪ bpJ '' interior (D t)) ∧
      (S.side = 1 →
        Qt t = (interior (D t) ∪ bpJ '' interior (D t))ᶜ ∧
          Wt t = (D t ∪ bpJ '' D t)ᶜ) := by
    have ht' : t ∈ Icc (1 / 4 : ℝ) (7 / 8) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have o9 : (7 / 8 : ℝ) ∈ Ico (1 / 4 : ℝ) 1 := by norm_num
    have hrpos : 0 < S.radial t := S.bqT t (c6p ht')
    have hrR : S.radial t < S.radial (7 / 8) :=
      S.bjd (c6p ht') o9 (by linarith [ht.2])
    obtain ⟨hDc, _hDconn, hDi, _hDf, bbj⟩ := ahJ t ht'
    obtain ⟨_hst, hQc, hQi, hQf, bog⟩ := htop t ht
    have nqe : IsClosed (D t) := hDc.isClosed
    have dSs : IsClosed (Qt t) := hQc.isClosed
    let A := interior (D t)
    let E := (D t ∪ bpJ '' D t)ᶜ
    have ds9 : IsConnected A := by
      rw [show A = e '' ball 0 (S.radial t) from hDi]
      apply (isConnected_ball hrpos).image _ (e.continuousOn.mono ?_)
      rw [hes]
      exact ball_subset_ball hrR.le
    obtain ⟨_rho, b3G, _, _, _, _, _, _, _, _, adfs, _, _, adft, _⟩ :=
      rRh e hrpos hrR hes hed b5z i6l
    have diJ : IsConnected E := by
      change IsConnected ((e '' closedBall 0 (S.radial t) ∪
        (fun x : vG => -x) '' (e '' closedBall 0 (S.radial t)))ᶜ)
      rwa [adfs] at adft
    have mMD : D t ⊆ e.target := e.e6r hes hrR
    have es3 : Disjoint A (frontier (Qt t)) := by
      apply disjoint_left.mpr
      intro x hx hxf
      rw [hQf] at hxf
      rcases hxf with hxD | ⟨y, hy, hyx⟩
      · exact disjoint_left.mp disjoint_interior_frontier hx hxD
      · exact disjoint_left.mp bbj (interior_subset hx)
          ⟨y, nqe.frontier_subset hy, hyx⟩
    have g03 : Disjoint E (frontier (Qt t)) := by
      apply disjoint_left.mpr
      intro x hx hxf
      rw [hQf] at hxf
      rcases hxf with hxD | ⟨y, hy, hyx⟩
      · exact hx (Or.inl (nqe.frontier_subset hxD))
      · exact hx (Or.inr ⟨y, nqe.frontier_subset hy, hyx⟩)
    have label {Z : Set vG} (hZ : IsPreconnected Z)
        (kO : Disjoint Z (frontier (Qt t))) :
        Z ⊆ interior (Qt t) ∨ Z ⊆ (Qt t)ᶜ := by
      apply hZ.subset_or_subset isOpen_interior dSs.isOpen_compl
      · exact disjoint_left.mpr (fun _ hx hi => hi (interior_subset hx))
      · intro x hx
        by_cases hxQ : x ∈ Qt t
        · apply Or.inl
          exact (mem_interior_iff_notMem_frontier hxQ).mpr
            (fun hxf => disjoint_left.mp kO hx hxf)
        · exact Or.inr hxQ
    let um := (t + 1 / 4) / 2
    let up := (t + 7 / 8) / 2
    have hum : um ∈ Icc (1 / 4 : ℝ) (7 / 8) := by
      dsimp [um]; constructor <;> linarith [ht.1, ht.2]
    have hup : up ∈ Icc (1 / 4 : ℝ) (7 / 8) := by
      dsimp [up]; constructor <;> linarith [ht.1, ht.2]
    have humt : um < t := by dsimp [um]; linarith [ht.1]
    have daN : t < up := by dsimp [up]; linarith [ht.2]
    have adfv : up < 7 / 8 := by dsimp [up]; linarith [ht.2]
    let xm := F (q0, S.side * um)
    let xp := F (q0, S.side * up)
    let vec (u : ℝ) := S.radial u • (S.amf q0).val
    have hnorm {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
        ‖vec u‖ = S.radial u := by
      dsimp only [vec]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (S.bqT u (c6p hu)),
        mem_sphere_zero_iff_norm.mp (S.amf q0).property, mul_one]
    have hxm : xm ∈ A := by
      rw [show A = e '' ball 0 (S.radial t) from hDi]
      refine ⟨vec um, ?_, (acX q0 um hum).1⟩
      rw [mem_ball_zero_iff, hnorm hum]
      exact S.bjd (c6p hum) (c6p ht') humt
    have rR9 : xp ∈ (D t)ᶜ ∩ e.target := by
      rw [e.rQ5 hes hrR]
      refine ⟨vec up, ?_, (acX q0 up hup).1⟩
      change S.radial t < ‖vec up‖ ∧ ‖vec up‖ < S.radial (7 / 8)
      rw [hnorm hup]
      exact ⟨S.bjd (c6p ht') (c6p hup) daN,
        S.bjd (c6p hup) o9 adfv⟩
    have hxp : xp ∈ E := by
      rintro (hx | ⟨y, hy, hyx⟩)
      · exact rR9.1 hx
      · exact disjoint_left.mp i6l rR9.2 ⟨y, mMD hy, hyx⟩
    have nqf {x : vG} (hx : x ∈ Qt t) : -x ∈ Qt t := by
      rw [← bog]
      exact ⟨x, hx, rfl⟩
    have e0u {x : vG} (hx : x ∈ interior (Qt t)) :
        -x ∈ interior (Qt t) := by
      have heq : bpJ '' interior (Qt t) = interior (Qt t) := by
        rw [bpJ.image_interior, bog]
      rw [← heq]
      exact ⟨x, hx, rfl⟩
    have bQI : frontier (D t) ⊆ Qt t :=
      fun _ hx => dSs.frontier_subset (hQf.symm ▸ Or.inl hx)
    have kxf {x : vG} (hx : x ∈ frontier (D t)) :
        x ∉ interior (Qt t) :=
      fun hi => disjoint_left.mp disjoint_interior_frontier hi (hQf.symm ▸ Or.inl hx)
    have ggx {x : vG} (hx : x ∈ D t) :
        x ∈ A ∨ x ∈ frontier (D t) := by
      by_cases hi : x ∈ A
      · exact Or.inl hi
      · exact Or.inr ((mem_frontier_iff_notMem_interior hx).mpr hi)
    constructor
    · intro kH
      have nqh : xm ∈ Qt t := by
        apply (kxe t um ht' hum).mpr
        dsimp only [s]
        rw [kH, neg_one_mul, neg_one_mul]
        nlinarith
      have nqi : xp ∉ Qt t := by
        intro hx
        have hle := (kxe t up ht' hup).mp hx
        dsimp only [s] at hle
        rw [kH, neg_one_mul, neg_one_mul] at hle
        nlinarith
      have hAQ : A ⊆ interior (Qt t) :=
        (label ds9.isPreconnected es3).resolve_right
          (fun hnot => hnot hxm nqh)
      have adfw : E ⊆ (Qt t)ᶜ :=
        (label diJ.isPreconnected g03).resolve_left
          (fun hyes => nqi (interior_subset (hyes hxp)))
      have hDQ : D t ⊆ Qt t := by
        intro x hx
        exact (ggx hx).elim (fun hi => interior_subset (hAQ hi)) (fun hf => bQI hf)
      have d4R : Qt t = D t ∪ bpJ '' D t := by
        apply Subset.antisymm
        · intro x hx
          by_contra hn
          exact adfw hn hx
        · rintro x (hx | ⟨y, hy, rfl⟩)
          · exact hDQ hx
          · exact nqf (hDQ hy)
      have dRt : interior (Qt t) = A ∪ bpJ '' A := by
        apply Subset.antisymm
        · intro x hx
          have hclosed := d4R ▸ interior_subset hx
          rcases hclosed with hxD | ⟨y, hy, rfl⟩
          · rcases ggx hxD with hi | hf
            · exact Or.inl hi
            · exact False.elim (kxf hf hx)
          · rcases ggx hy with hi | hf
            · exact Or.inr ⟨y, hi, rfl⟩
            · have hyi : y ∈ interior (Qt t) := by
                simpa only [neg_neg] using
                  (e0u hx : -(-y) ∈ interior (Qt t))
              exact False.elim (kxf hf hyi)
        · rintro x (hx | ⟨y, hy, rfl⟩)
          · exact hAQ hx
          · exact e0u (hAQ hy)
      exact ⟨d4R, hQi ▸ dRt⟩
    · intro kH
      have nqh : xm ∉ Qt t := by
        intro hx
        have hle := (kxe t um ht' hum).mp hx
        dsimp only [s] at hle
        rw [kH, one_mul, one_mul] at hle
        nlinarith
      have nqi : xp ∈ Qt t := by
        apply (kxe t up ht' hup).mpr
        dsimp only [s]
        rw [kH, one_mul, one_mul]
        nlinarith
      have kxg : A ⊆ (Qt t)ᶜ :=
        (label ds9.isPreconnected es3).resolve_left
          (fun hyes => nqh (interior_subset (hyes hxm)))
      have hEQ : E ⊆ interior (Qt t) :=
        (label diJ.isPreconnected g03).resolve_right
          (fun hnot => hnot hxp nqi)
      have adfx : bpJ '' A ⊆ (Qt t)ᶜ := by
        rintro x ⟨y, hy, rfl⟩ hx
        have hyQ : y ∈ Qt t := by
          simpa only [neg_neg] using (nqf hx : -(-y) ∈ Qt t)
        exact kxg hy hyQ
      have d4R : Qt t = (A ∪ bpJ '' A)ᶜ := by
        apply Subset.antisymm
        · intro x hx
          rintro (hi | hi)
          · exact kxg hi hx
          · exact adfx hi hx
        · intro x hx
          by_cases hxD : x ∈ D t ∪ bpJ '' D t
          · rcases hxD with hxD | ⟨y, hy, rfl⟩
            · exact (ggx hxD).elim
                (fun hi => False.elim (hx (Or.inl hi))) (fun hf => bQI hf)
            · apply nqf
              rcases ggx hy with hi | hf
              · exact False.elim (hx (Or.inr ⟨y, hi, rfl⟩))
              · exact bQI hf
          · exact interior_subset (hEQ hxD)
      have dRt : interior (Qt t) = E := by
        apply Subset.antisymm
        · intro x hx
          rintro (hxD | ⟨y, hy, rfl⟩)
          · rcases ggx hxD with hi | hf
            · exact kxg hi (interior_subset hx)
            · exact kxf hf hx
          · have hyi : y ∈ interior (Qt t) := by
              simpa only [neg_neg] using
                  (e0u hx : -(-y) ∈ interior (Qt t))
            rcases ggx hy with hi | hf
            · exact kxg hi (interior_subset hyi)
            · exact kxf hf hyi
        · exact hEQ
      exact ⟨d4R, hQi ▸ dRt⟩
  refine ⟨htop, ?_⟩
  rcases mul_self_eq_one_iff.mp S.dBP with kH | kH
  · exact Or.inr ⟨kH, fun t ht => (hcases t ht).2 kH⟩
  · exact Or.inl ⟨kH, fun t ht => (hcases t ht).1 kH⟩
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
variable {M : Type u} [Qb M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M} {C1 C2 : bnP g}
  {P2 : PoincareMT.ata M C2.puncture C2.carrier}
theorem e6v.adeG
    (d : e6v C1 C2 P2) :
    let L := C1.epsilon⁻¹
    let c := (d.v + L) / 2
    let h := (L - d.v) / 4
    let a := c - h * (3 / 4)
    let b := c - h * (1 / 2)
    let W := fun s => (C1.carrier ∪ C2.carrier) \
      (C1.carrier \ C1.region s L)
    ∃ J2 : OpenPartialHomeomorph M E3,
      J2.source = W a ∧ J2.target = ball 0 (d.S.radial (3 / 4)) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ J2 J2.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ J2.symm J2.target ∧
      (J2.symm : E3 → M) = P2.cover ∘ d.e ∧
      (∀ (q : aZ) (t : ℝ), t ∈ Icc (1 / 2) (3 / 4) →
        J2.symm (d.S.radial t • (d.S.amf q).val) =
          C1.cO (q, c - h * t) ∧
        J2 (C1.cO (q, c - h * t)) =
          d.S.radial t • (d.S.amf q).val) ∧
      J2 '' C1.region a b =
        {z : E3 | d.S.radial (1 / 2) < ‖z‖ ∧ ‖z‖ < d.S.radial (3 / 4)} := by
  classical
  let L := C1.epsilon⁻¹
  let N := C1
  let Y := C1.carrier ∪ C2.carrier
  let K (s : ℝ) := C1.carrier \ N.region s L
  let V (s : ℝ) := interior (K s)
  let W (s : ℝ) := Y \ K s
  let Q (s : ℝ) := Y \ V s
  let c := (d.v + L) / 2
  let h := (L - d.v) / 4
  let a := c - h * (3 / 4)
  let b := c - h * (1 / 2)
  let D (t : ℝ) := d.e '' closedBall 0 (d.S.radial t)
  let f : E3 → M := P2.cover ∘ d.e
  have hh : 0 < h := by dsimp [h, L]; linarith [d.v_mem.2]
  have hleft : d.v < c - h := by dsimp [c, h, L]; linarith [d.v_mem.2]
  have hright : c + h < L := by dsimp [c, h, L]; linarith [d.v_mem.2]
  have hva : d.v < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbL : b < L := by dsimp [b]; linarith
  have ju {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (13 / 16)) :
      c - h * t ∈ Ioo d.v L := by
    constructor <;> nlinarith [ht.1, ht.2]
  have abo {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (13 / 16)) :
      t ∈ Icc (1 / 4 : ℝ) (7 / 8) := by
    constructor <;> linarith [ht.1, ht.2]
  have hneg := d.negative
  change ∀ t ∈ Icc (1 / 2 : ℝ) (13 / 16),
    aAL C2.puncture ∩ P2.cover ⁻¹' Q (c + h * (d.S.side * t)) =
        D t ∪ (fun x : vG => -x) '' D t ∧
    aAL C2.puncture ∩ P2.cover ⁻¹' W (c + h * (d.S.side * t)) =
        interior (D t) ∪ (fun x : vG => -x) '' interior (D t) at hneg
  simp only [d.npV, neg_one_mul, mul_neg, ← sub_eq_add_neg] at hneg
  have hvalid {x : E3} (hx : x ∈ ball 0 (d.S.radial (13 / 16))) :
      d.e x ∈ aAL C2.puncture := by
    have hxD : d.e x ∈ D (13 / 16) := ⟨x, ball_subset_closedBall hx, rfl⟩
    have hm : d.e x ∈ aAL C2.puncture ∩
        P2.cover ⁻¹' Q (c - h * (13 / 16)) := by
      rw [(hneg (13 / 16) (by norm_num)).1]
      exact Or.inl hxD
    exact hm.1
  have kmB : d.S.radial (13 / 16) < d.S.radial (7 / 8) :=
    d.S.bjd (by norm_num) (by norm_num) (by norm_num)
  have adeH : d.S.radial (3 / 4) < d.S.radial (13 / 16) :=
    d.S.bjd (by norm_num) (by norm_num) (by norm_num)
  have hes {x : E3} (hx : x ∈ ball 0 (d.S.radial (13 / 16))) : x ∈ d.e.source := by
    rw [d.source_eq]
    exact ball_subset_ball kmB.le hx
  have hinj : InjOn f (ball 0 (d.S.radial (13 / 16))) := by
    intro x hx y hy hxy
    rcases (P2.fibers (d.e x) (d.e y) (hvalid hx) (hvalid hy)).mp hxy with he | he
    · exact d.e.injOn (hes hx) (hes hy) he
    · exact False.elim ((disjoint_left.mp d.disjoint) (d.e.map_source (hes hx))
        ⟨d.e y, d.e.map_source (hes hy), he.symm⟩)
  let de : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 vG ∞ :=
    { toPartialEquiv := d.e.toPartialEquiv
      open_source := d.e.open_source
      open_target := d.e.open_target
      contMDiffOn_toFun := d.smooth
      contMDiffOn_invFun := d.yF }
  have hlocal : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f
      (ball 0 (d.S.radial (13 / 16))) := by
    intro x
    have he : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ d.e x :=
      ⟨de, hes x.property, fun _ _ => rfl⟩
    exact he.comp (𝓡 3) M (P2.aHq ⟨d.e x, hvalid x.property⟩)
  have himage (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (13 / 16)) :
      f '' ball 0 (d.S.radial t) = W (c - h * t) := by
    have hint : interior (D t) = d.e '' ball 0 (d.S.radial t) :=
      d.rRO t (abo ht)
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have adeI : d.e x ∈ interior (D t) := hint.symm ▸ ⟨x, hx, rfl⟩
      have hm : d.e x ∈ aAL C2.puncture ∩
          P2.cover ⁻¹' W (c - h * t) := by
        rw [(hneg t ht).2]
        exact Or.inl adeI
      exact hm.2
    · intro y hy
      have hs := ju ht
      obtain ⟨_, a1B, _, _, _⟩ := d.cuts (c - h * t) ((c - h * t + L) / 2)
        hs.1 (by linarith [hs.2]) (by linarith [hs.2])
      have hyQ : y ∈ Q (c - h * t) :=
        ⟨hy.1, fun hyV => hy.2 (interior_subset hyV)⟩
      obtain ⟨x, hx, hxy⟩ := P2.image_eq.symm.subset (a1B hyQ)
      have hxW : x ∈ aAL C2.puncture ∩ P2.cover ⁻¹' W (c - h * t) :=
        ⟨hx, by change P2.cover x ∈ W (c - h * t); rw [hxy]; exact hy⟩
      rcases (hneg t ht).2 ▸ hxW with aga | ⟨z, hz, hzx⟩
      · obtain ⟨w, hw, hew⟩ := hint ▸ aga
        exact ⟨w, hw, (congrArg P2.cover hew).trans hxy⟩
      · change -z = x at hzx
        have hnz : -z ∈ aAL C2.puncture := by rw [hzx]; exact hx
        have hzD : z ∈ aAL C2.puncture :=
          (dKR C2.puncture z).mp hnz
        have hzy : P2.cover z = y :=
          (ata.d07 P2 hzD).symm.trans
            ((congrArg P2.cover hzx).trans hxy)
        obtain ⟨w, hw, hew⟩ := hint ▸ hz
        exact ⟨w, hw, (congrArg P2.cover hew).trans hzy⟩
  have hbij (x : E3) (hx : x ∈ ball 0 (d.S.radial (13 / 16))) :
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x) :=
    ((hlocal ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨dQ, aaV, cDb, _⟩ :=
    PoincareMT.oaw
      isOpen_ball hlocal.contMDiffOn hbij hinj
  let j0 := dQ.toOpenPartialHomeomorph
  have rRP : j0.source = ball 0 (d.S.radial (13 / 16)) := cDb
  have rRQ : (j0 : E3 → M) = f := aaV
  let j := j0.restrOpen (ball 0 (d.S.radial (3 / 4))) isOpen_ball
  have hjs : j.source = ball 0 (d.S.radial (3 / 4)) := by
    change j0.source ∩ ball 0 (d.S.radial (3 / 4)) = _
    rw [rRP, inter_eq_right.mpr (ball_subset_ball adeH.le)]
  have hjf : (j : E3 → M) = f := rRQ
  have hjt : j.target = W a := by
    rw [← j.image_source_eq_target, hjs, hjf]
    exact himage (3 / 4) (by norm_num)
  have hj : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j j.source :=
    dQ.contMDiffOn_toFun.mono inter_subset_left
  have hji : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j.symm j.target :=
    dQ.contMDiffOn_invFun.mono inter_subset_left
  have hnorm (q : aZ) (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) 1) :
      ‖d.S.radial t • (d.S.amf q).val‖ = d.S.radial t := by
    rw [norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp (d.S.amf q).property, mul_one,
      abs_of_pos (d.S.bqT t ht)]
  have kw9 (q : aZ) (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
      f (d.S.radial t • (d.S.amf q).val) = N.cO (q, c - h * t) := by
    have ht' : t ∈ Icc (1 / 4 : ℝ) (7 / 8) := by
      constructor <;> linarith [ht.1, ht.2]
    have he := d.ray q t ht'
    rw [d.npV, neg_one_mul] at he
    change P2.cover (d.e _) = _
    rw [he]
    have hf := d.lift_eq (show (q, -t) ∈ univ ×ˢ Ioo (-1 : ℝ) 1 from
      ⟨mem_univ _, by constructor <;> linarith [ht.1, ht.2]⟩)
    simpa only [Function.comp_apply, mul_neg, ← sub_eq_add_neg] using hf
  have adeJ (q : aZ) (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
      j (d.S.radial t • (d.S.amf q).val) = N.cO (q, c - h * t) ∧
      j.symm (N.cO (q, c - h * t)) =
        d.S.radial t • (d.S.amf q).val := by
    refine ⟨by rw [hjf]; exact kw9 q t ht, ?_⟩
    have ht' : t ∈ Ico (1 / 4 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    have hx : d.S.radial t • (d.S.amf q).val ∈ j0.source := by
      rw [rRP, mem_ball_zero_iff, hnorm q t ht']
      exact d.S.bjd ht' (by norm_num) (by linarith [ht.2])
    have hi := j0.left_inv hx
    rw [rRQ] at hi
    change j0.symm (N.cO (q, c - h * t)) = _
    rw [← kw9 q t ht]
    exact hi
  let A2 : Set E3 := {z | d.S.radial (1 / 2) < ‖z‖ ∧ ‖z‖ < d.S.radial (3 / 4)}
  obtain ⟨_, _, _, _, aae⟩ := d.cuts a b hva hab hbL
  have aYz : f '' A2 = N.region a b := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hcont : ContinuousOn d.S.radial (Icc (1 / 2 : ℝ) (3 / 4)) :=
        (d.S.ggq d.collar (by norm_num)).continuousOn.mono
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
        hcont (show ‖z‖ ∈ Icc (d.S.radial (1 / 2)) (d.S.radial (3 / 4)) from
          ⟨hz.1.le, hz.2.le⟩)
      have hto : t ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
        constructor
        · by_contra hnot
          have heq : t = 1 / 2 := le_antisymm (le_of_not_gt hnot) ht.1
          rw [heq] at hrt
          exact (ne_of_gt hz.1) hrt.symm
        · by_contra hnot
          have heq : t = 3 / 4 := le_antisymm ht.2 (le_of_not_gt hnot)
          rw [heq] at hrt
          exact (ne_of_lt hz.2) hrt.symm
      have ht' : t ∈ Ico (1 / 4 : ℝ) 1 := by
        constructor <;> linarith [hto.1, hto.2]
      have hr := d.S.bqT t ht'
      let q' : aZ := ⟨(d.S.radial t)⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr), ← hrt, inv_mul_cancel₀ hr.ne']⟩
      obtain ⟨q, hq⟩ := d.S.amf.surjective q'
      change d.S.amf q = q' at hq
      have hzq : d.S.radial t • (d.S.amf q).val = z := by
        rw [hq]
        exact smul_inv_smul₀ hr.ne' z
      rw [aae]
      refine ⟨(q, c - h * t), ⟨mem_univ _, ?_, ?_⟩,
        (kw9 q t ht).symm.trans (congrArg f hzq)⟩
      · dsimp only [a]
        nlinarith [hto.2]
      · dsimp only [b]
        nlinarith [hto.1]
    · intro y hy
      obtain ⟨⟨q, s⟩, hs, rfl⟩ := aae ▸ hy
      let t := (c - s) / h
      have hto : t ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
        constructor
        · apply (lt_div_iff₀ hh).mpr
          dsimp only [b] at hs
          linarith [hs.2.2]
        · apply (div_lt_iff₀ hh).mpr
          dsimp only [a] at hs
          linarith [hs.2.1]
      have ht' : t ∈ Ico (1 / 4 : ℝ) 1 := by
        constructor <;> linarith [hto.1, hto.2]
      have hcs : c - h * t = s := by dsimp [t]; field_simp; ring
      refine ⟨d.S.radial t • (d.S.amf q).val, ?_, ?_⟩
      · change d.S.radial (1 / 2) < ‖_‖ ∧ ‖_‖ < d.S.radial (3 / 4)
        rw [hnorm q t ht']
        exact ⟨d.S.bjd (by norm_num) ht' hto.1,
          d.S.bjd ht' (by norm_num) hto.2⟩
      · simpa only [hcs] using kw9 q t ⟨hto.1.le, hto.2.le⟩
  have l21 : j.symm '' N.region a b = A2 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := aYz.symm ▸ hx
      have hzj : z ∈ j.source := hjs.symm ▸ mem_ball_zero_iff.mpr hz.2
      rw [← hjf, j.left_inv hzj]
      exact hz
    · intro z hz
      have hzj : z ∈ j.source := hjs.symm ▸ mem_ball_zero_iff.mpr hz.2
      refine ⟨f z, aYz ▸ mem_image_of_mem f hz, ?_⟩
      rw [← hjf, j.left_inv hzj]
  exact ⟨j.symm, hjt, hjs, hji, hj, hjf, adeJ, l21⟩
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25.abJ
variable {M : Type u} [Qb M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M}
private theorem adez
    (C : bnP g)
    (P : PoincareMT.ata M C.puncture C.carrier)
    {s : ℝ} (hs : s ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    Nonempty (PoincareMT.ata M C.puncture
      (interior (C.carrier \ C.region s C.epsilon⁻¹))) := by
  let A : TopologicalSpace.Opens M := ⟨C.carrier, C.rO⟩
  let B : TopologicalSpace.Opens M :=
    ⟨interior (C.carrier \ C.region s C.epsilon⁻¹), isOpen_interior⟩
  obtain ⟨_, J, _⟩ := adeA C
    (r := (-C.epsilon⁻¹ + s) / 2) (by linarith [hs.1])
    (by linarith [hs.1]) hs.2
  change Diffeomorph (𝓡 3) (𝓡 3) A B ∞ at J
  obtain ⟨x, hx⟩ := C.fzJ.nonempty
  obtain ⟨PA⟩ := npT
    P A Subset.rfl ⟨x, hx⟩
  obtain ⟨PB⟩ := adey PA J
  have hA : (Subtype.val : A → M) ⁻¹' C.carrier = univ :=
    eq_univ_of_forall (fun y => y.property)
  have hJB : (J : A → B) '' ((Subtype.val : A → M) ⁻¹' C.carrier) = univ := by
    rw [hA, image_univ]
    exact range_eq_univ.mpr J.surjective
  rw [hJB] at PB
  refine ⟨{
    cover := Subtype.val ∘ PB.cover
    image_eq := ?_
    fibers := ?_
    aHq := ?_ }⟩
  · rw [image_comp, PB.image_eq, image_univ]
    exact Subtype.range_val
  · intro x y hx hy
    change (PB.cover x).val = (PB.cover y).val ↔ x = y ∨ x = -y
    rw [← Subtype.ext_iff]
    exact PB.fibers x y hx hy
  · intro x
    exact (PB.aHq x).comp (𝓡 3) M
      (Poincare.auM (𝓡 3) B (PB.cover x))
private theorem adeB
    (C1 C2 : bnP g)
    (hcompact : IsCompact (C1.carrier ∪ C2.carrier))
    (hconnected : IsConnected (C1.carrier ∪ C2.carrier))
    {s : ℝ} (hs : s ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹)
    (p2 : akp)
    (P1 : PoincareMT.ata M C1.puncture
      (interior (C1.carrier \ C1.region s C1.epsilon⁻¹)))
    (P2 : PoincareMT.ata M p2
      ((C1.carrier ∪ C2.carrier) \
        (C1.carrier \ C1.region s C1.epsilon⁻¹))) :
    let U : TopologicalSpace.Opens M :=
      ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
    Nonempty (PoincareMT.bhy U) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let N := C1
  let L := C1.epsilon⁻¹
  let U : TopologicalSpace.Opens M :=
    ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
  let K := C1.carrier \ N.region s L
  let V := interior K
  let W := (U : Set M) \ K
  let Sigma := N.cO '' (univ ×ˢ ({s} : Set ℝ))
  change s ∈ Ioo (-L) L at hs
  have aB9 : IsClosed K := (C1.cFu hs).isClosed
  have hVeq : V = C1.vQ ∪ N.region (-L) s :=
    (C1.bNQ hs).2.2.2.1
  have cW : frontier K = Sigma :=
    (C1.bNQ hs).2.2.2.2.2.1
  have aUT : Sigma = K \ V := by
    rw [← cW, frontier, aB9.closure_eq]
  have asj : V ⊆ (U : Set M) := fun _ hx => Or.inl (interior_subset hx).1
  obtain ⟨y, hy⟩ := hconnected.nonempty
  let y0 : U := ⟨y, hy⟩
  obtain ⟨B1⟩ := npT
    P1 U asj y0
  obtain ⟨B2⟩ := npT
    P2 U sdiff_subset y0
  let eta := min (s + L) (L - s) / 2
  have hsum : 0 < s + L := by linarith [hs.1]
  have hdiff : 0 < L - s := by linarith [hs.2]
  have jh : 0 < eta := by
    dsimp [eta]
    exact div_pos (lt_min hsum hdiff) (by norm_num)
  have aec : -L < s - eta := by
    have := min_le_left (s + L) (L - s)
    dsimp [eta]
    linarith [hs.1]
  have aeB : s + eta < L := by
    have := min_le_right (s + L) (L - s)
    dsimp [eta]
    linarith [hs.2]
  let Omega : Set e8 := univ ×ˢ Ioo (-1 : ℝ) 1
  have aoV : IsOpen Omega := isOpen_univ.prod isOpen_Ioo
  let k0 (z : e8) := N.cO (z.1, s + eta * z.2)
  have ju {z : e8} (hz : z ∈ Omega) :
      s + eta * z.2 ∈ Ioo (-L) L := by
    have hlo := mul_lt_mul_of_pos_left hz.2.1 jh
    have hhi := mul_lt_mul_of_pos_left hz.2.2 jh
    constructor <;> linarith
  have hdom {z : e8} (hz : z ∈ Omega) :
      (z.1, s + eta * z.2) ∈ N.acG := ⟨mem_univ _, ju hz⟩
  have hkU {z : e8} (hz : z ∈ Omega) : k0 z ∈ (U : Set M) :=
    Or.inl (C1.b8n (N.acj (hdom hz)))
  let kappa : e8 → U := fun z =>
    if hz : z ∈ Omega then ⟨k0 z, hkU hz⟩ else y0
  have aCY {z : e8} (hz : z ∈ Omega) : (kappa z).val = k0 z := by
    simp only [kappa, dif_pos hz]
  let height : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toFun := fun t => s + eta * t
      invFun := fun t => (t - s) / eta
      left_inv := by intro t; field_simp [jh.ne']; ring
      right_inv := by intro t; field_simp [jh.ne']; ring
      contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
      contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const eta).contMDiff }
  let A := (Diffeomorph.refl (𝓡 2) aZ ∞).prodCongr height
  have blh : N.aB4.source = N.acG := N.c6o
  let n : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 M ∞ :=
    { toPartialEquiv := N.aB4.toPartialEquiv
      open_source := N.aB4.open_source
      open_target := N.aB4.open_target
      contMDiffOn_toFun := N.ggn
      contMDiffOn_invFun := N.ggo }
  have i6p : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      N.cO N.acG :=
    fun z => ⟨n, blh.symm ▸ z.2, fun _ _ => rfl⟩
  have adeC : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k0 Omega := by
    intro z
    exact (A.isLocalDiffeomorph z.1).comp (𝓡 3) M (i6p ⟨A z.1, hdom z.2⟩)
  have gNJ : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ kappa Omega := by
    intro z
    have hk := adeC z
    have hi := Poincare.auM (𝓡 3) U (kappa z)
    have hinv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hi.localInverse (k0 z) := by
      rw [← aCY z.2]
      exact hi.localInverse_isLocalDiffeomorphAt
    apply (hk.comp (𝓡 3) U hinv).congr_of_eventuallyEq
    have ax7 : k0 z ∈ hi.localInverse.source := by
      rw [← aCY z.2]
      exact hi.localInverse_mem_source
    have hev : ∀ᶠ w in 𝓝 (z : e8), k0 w ∈ hi.localInverse.source :=
      hk.contMDiffAt.continuousAt (hi.localInverse_open_source.mem_nhds ax7)
    filter_upwards [hev, aoV.mem_nhds z.2] with w hw hwO
    apply Subtype.ext
    rw [aCY hwO]
    exact (hi.localInverse_right_inv hw).symm
  have bB0 : InjOn kappa Omega := by
    intro z hz w hw heq
    have heq' := congrArg Subtype.val heq
    rw [aCY hz, aCY hw] at heq'
    exact A.injective (N.aB4.injOn
      (blh.symm ▸ hdom hz) (blh.symm ▸ hdom hw) heq')
  have nio : IsOpen (kappa '' Omega) := by
    have hl : IsLocalHomeomorph (fun z : Omega => kappa z.val) := by
      apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      exact gNJ.isLocalHomeomorphOn.comp
        aoV.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun z _ => z.property)
    have heq : (fun z : Omega => kappa z.val) '' univ = kappa '' Omega := by
      ext x
      constructor
      · rintro ⟨z, _, rfl⟩
        exact ⟨z.val, z.property, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, mem_univ _, rfl⟩
    rw [← heq]
    exact hl.isOpenMap _ isOpen_univ
  have bIa (q : aZ) : (kappa (q, 0)).val = N.cO (q, s) := by
    rw [aCY (show (q, 0) ∈ Omega from ⟨mem_univ _, by norm_num, by norm_num⟩)]
    simp only [k0, mul_zero, add_zero]
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconnected
  refine ⟨{
    compact := isCompact_univ
    connected := isConnected_univ
    sphere := (Subtype.val : U → M) ⁻¹' Sigma
    ayh := (Subtype.val : U → M) ⁻¹' V
    aGn := (Subtype.val : U → M) ⁻¹' W
    bC6 := isOpen_interior.preimage continuous_subtype_val
    bAM := (U.isOpen.sdiff aB9).preimage continuous_subtype_val
    disjoint := ?_
    bTw := ?_
    cover := ?_
    cI9 := C1.puncture
    dDd := p2
    cJa := B1
    fSg := B2
    collar := kappa
    dSY := gNJ
    dck := bB0
    bMk := nio
    c1S := ?_
    dSZ := ?_
    do5 := ?_ }⟩
  · exact disjoint_left.mpr (fun _ hx hy => hy.2 (interior_subset hx))
  · apply disjoint_left.mpr
    intro x hx hy
    change x.val ∈ Sigma at hx
    rw [aUT] at hx
    exact hy.elim hx.2 (fun h => h.2 hx.1)
  · apply eq_univ_of_forall
    intro x
    by_cases hxV : x.val ∈ V
    · exact Or.inl (Or.inl hxV)
    · by_cases hxK : x.val ∈ K
      · exact Or.inr (aUT.symm ▸ ⟨hxK, hxV⟩)
      · exact Or.inl (Or.inr ⟨x.property, hxK⟩)
  · apply Subset.antisymm
    · rintro _ ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      change (kappa (q, 0)).val ∈ Sigma
      rw [bIa]
      exact ⟨(q, s), ⟨mem_univ _, rfl⟩, rfl⟩
    · intro x hx
      obtain ⟨⟨q, t⟩, ⟨_, ht⟩, htx⟩ := hx
      have hts : t = s := ht
      subst t
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, Subtype.ext ((bIa q).trans htx)⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hzO : z ∈ Omega := ⟨mem_univ _, hz.2.1, hz.2.2.trans (by norm_num)⟩
    change (kappa z).val ∈ V
    rw [aCY hzO, hVeq]
    refine Or.inr ⟨N.acj (hdom hzO), ?_⟩
    rw [N.aib (hdom hzO)]
    exact ⟨(ju hzO).1, by nlinarith [mul_neg_of_pos_of_neg jh hz.2.2]⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hzO : z ∈ Omega := ⟨mem_univ _, (by norm_num : (-1 : ℝ) < 0).trans hz.2.1,
      hz.2.2⟩
    change (kappa z).val ∈ W
    refine ⟨(kappa z).property, ?_⟩
    rw [aCY hzO]
    intro hxK
    apply hxK.2
    refine ⟨N.acj (hdom hzO), ?_⟩
    rw [N.aib (hdom hzO)]
    exact ⟨by nlinarith [mul_pos jh hz.2.1], (ju hzO).2⟩
theorem adeD
    (C1 C2 : bnP g)
    (P1 : PoincareMT.ata M C1.puncture C1.carrier)
    (P2 : PoincareMT.ata M C2.puncture C2.carrier)
    (hcompact : IsCompact (C1.carrier ∪ C2.carrier))
    (v c h : ℝ) (hv : v ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹)
    (hh : 0 < h) (hleft : v < c - h) (hright : c + h < C1.epsilon⁻¹)
    (ahw : ∀ a b : ℝ, v < a → a < b → b < C1.epsilon⁻¹ →
      ((C1.carrier ∪ C2.carrier) \
        interior (C1.carrier \ C1.region a C1.epsilon⁻¹)) ⊆
          C2.carrier ∧
      C1.cO '' (univ ×ˢ Icc a b) ⊆ C2.carrier)
    {psi : aZ × ℝ → E3} (S : aY1 psi (1 / 4))
    (e : Qa E3 vG)
    (hes : e.source = ball 0 (S.radial (7 / 8)))
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hdis : Disjoint e.target ((fun x : vG => -x) '' e.target))
    (mo :
      aAL C2.puncture ∩ P2.cover ⁻¹'
        ((C1.carrier ∪ C2.carrier) \
          (C1.carrier \ C1.region (c + h / 2) C1.epsilon⁻¹)) =
        (e '' closedBall 0 (S.radial (1 / 2)) ∪
          (fun x : vG => -x) ''
            (e '' closedBall 0 (S.radial (1 / 2))))ᶜ) :
    Nonempty (aDp .cmQ
      (C1.carrier ∪ C2.carrier)) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := C1.epsilon⁻¹
  let s := c + h / 2
  have hvs : v < s := by dsimp [s]; linarith
  have hsL : s < L := by dsimp [s, L]; linarith
  have hs : s ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹ := ⟨hv.1.trans hvs, hsL⟩
  obtain ⟨hQ, abC⟩ := ahw s ((s + L) / 2) hvs
    (by linarith) (by linarith)
  let W := (C1.carrier ∪ C2.carrier) \ (C1.carrier \ C1.region s L)
  have hW : W ⊆ C2.carrier := fun _ hx =>
    hQ ⟨hx.1, fun hxi => hx.2 (interior_subset hxi)⟩
  have nZ : (C1.carrier ∩ C2.carrier).Nonempty := by
    let q := (C1.dD C1.bYY).1
    have hz : (q, s) ∈ C1.acG := ⟨mem_univ _, hs⟩
    exact ⟨C1.cO (q, s),
      C1.b8n (C1.acj hz),
      abC ⟨(q, s), ⟨mem_univ _, le_rfl, by linarith⟩, rfl⟩⟩
  have hconnected := C1.fzJ.union nZ
    C2.fzJ
  have hr : 0 < S.radial (1 / 2) := S.bqT _ (by constructor <;> norm_num)
  have hrR : S.radial (1 / 2) < S.radial (7 / 8) :=
    S.bjd (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)
  obtain ⟨_, H, _, _, _, _, _, _, _, hHs, hHt, hH, hHi, _, hodd, _⟩ :=
    rRh e hr hrR hes he hei hdis
  let p2 : akp := Quotient.mk' (e 0)
  have hsource : H.source = aAL p2 :=
    hHs.trans (i6q (e 0) rfl).symm
  have htarget : H.target = aAL C2.puncture ∩ P2.cover ⁻¹' W :=
    hHt.trans mo.symm
  obtain ⟨Q2⟩ := adew
    P2 H hsource htarget hW hH hHi hodd
  obtain ⟨Q1⟩ := adez C1 P1 hs
  obtain ⟨D⟩ := adeB C1 C2 hcompact hconnected hs p2 Q1 Q2
  obtain ⟨T, _⟩ := D.ac8e
  exact aDp.kwk
    .cmQ
    ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
    hcompact hconnected T ⟨D⟩
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem adfL
    (hS : ca5) (hD : cgn)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : bnP g) (ayi : C.aqJ = bkU.euclidean)
    {v a b : ℝ} (hv : v ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹)
    (hva : v < a) (hab : a < b) (hb : b < C.epsilon⁻¹) :
    let U : TopologicalSpace.Opens M :=
      { carrier := C.carrier, is_open' := C.rO }
    let L := C.epsilon⁻¹
    let N := C
    let K : ℝ → Set M := fun t => C.carrier \ N.region t L
    ∃ (dQ : Diffeomorph (𝓡 3) (𝓡 3) U E3 ∞)
      (A : E3 ≃ₗᵢ[ℝ] E3) (r0 : ℝ) (sigma : OpenPartialHomeomorph ℝ ℝ)
      (I : OpenPartialHomeomorph M E3),
      0 < r0 ∧ sigma.source = Ioo v L ∧ sigma.target = Ioi r0 ∧
      ContDiffOn ℝ ∞ (sigma : ℝ → ℝ) sigma.source ∧
      ContDiffOn ℝ ∞ sigma.symm sigma.target ∧
      StrictMonoOn (sigma : ℝ → ℝ) sigma.source ∧
      (∀ s ∈ sigma.source, 0 < deriv (sigma : ℝ → ℝ) s) ∧
      (∀ (q : aZ) (s : ℝ) (x : U),
        s ∈ Ioo v L → x.val = N.cO (q, s) →
        dQ x = sigma s • (azv A q).val) ∧
      (∀ t ∈ Ioo v L,
        dQ '' ((Subtype.val : U → M) ⁻¹' (N.region t L)) =
            {z : E3 | sigma t < ‖z‖} ∧
        dQ '' ((Subtype.val : U → M) ⁻¹' (K t)) = closedBall 0 (sigma t) ∧
        dQ '' ((Subtype.val : U → M) ⁻¹' interior (K t)) = ball 0 (sigma t)) ∧
      I.source = interior (K b) ∧ I.target = ball 0 (sigma b) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ I I.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ I.symm I.target ∧
      (∀ x : U, x.val ∈ interior (K b) → I x.val = dQ x) ∧
      (∀ z ∈ I.target, I.symm z = (dQ.symm z).val) ∧
      I '' (N.region a b) = {z : E3 | sigma a < ‖z‖ ∧ ‖z‖ < sigma b} ∧
      (∀ (q : aZ) (s : ℝ), s ∈ Ioo a b →
        N.cO (q, s) ∈ I.source ∧
        I (N.cO (q, s)) = sigma s • (azv A q).val ∧
        sigma s • (azv A q).val ∈ I.target ∧
        I.symm (sigma s • (azv A q).val) = N.cO (q, s)) := by
  classical
  let U : TopologicalSpace.Opens M :=
    { carrier := C.carrier, is_open' := C.rO }
  let L := C.epsilon⁻¹
  let N := C
  let K : ℝ → Set M := fun t => C.carrier \ N.region t L
  obtain ⟨dQ, A, r0, sigma, hr0, hsrc, aKg, hsmooth, cGy, hmono, hderiv, oA⟩ :=
    addg hS hD C ayi hv
  have diK : StrictMonoOn (sigma : ℝ → ℝ) (Ioo v L) := by
    simpa only [hsrc] using hmono
  have hsource (s : ℝ) (hs : s ∈ Ioo v L) : s ∈ sigma.source := hsrc.symm ▸ hs
  have aao (s : ℝ) (hs : s ∈ Ioo v L) : r0 < sigma s := by
    have h := sigma.map_source (hsource s hs)
    simpa only [aKg, mem_Ioi] using h
  have mo (s : ℝ) (hs : s ∈ Ioo v L) : 0 < sigma s := hr0.trans (aao s hs)
  have hnorm (q : aZ) (s : ℝ) (hs : s ∈ Ioo v L) :
      ‖sigma s • (azv A q).val‖ = sigma s := by
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (azv A q).property,
      mul_one, abs_of_pos (mo s hs)]
  have hdomain {s : ℝ} (hs : s ∈ Ioo v L) :
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    exact ⟨hv.1.trans hs.1, hs.2⟩
  have ads (z : E3) (hz : ‖z‖ ∈ sigma.target) :
      ∃ (q : aZ) (s : ℝ), s ∈ Ioo v L ∧ sigma s = ‖z‖ ∧
        (dQ.symm z).val = N.cO (q, s) ∧
        z = sigma s • (azv A q).val := by
    let s := sigma.symm ‖z‖
    have hs : s ∈ Ioo v L := by
      simpa only [hsrc] using sigma.map_target hz
    have heq : sigma s = ‖z‖ := sigma.right_inv hz
    have hn : 0 < ‖z‖ := by
      have hnr : r0 < ‖z‖ := by simpa only [aKg, mem_Ioi] using hz
      exact hr0.trans hnr
    let q : aZ := ⟨A.symm (‖z‖⁻¹ • z), by
      rw [mem_sphere_zero_iff_norm, A.symm.norm_map, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩
    have hq : (azv A q).val = ‖z‖⁻¹ • z := A.apply_symm_apply _
    have dPW : z = sigma s • (azv A q).val := by
      rw [heq, hq, smul_inv_smul₀ hn.ne']
    let x : U := ⟨N.cO (q, s),
      C.b8n (N.acj ⟨mem_univ _, hdomain hs⟩)⟩
    have aaV : dQ x = z := (oA q s x hs rfl).trans dPW.symm
    have hxeq : dQ.symm z = x := by
      apply dQ.injective
      change dQ (dQ.symm z) = dQ x
      rw [dQ.apply_symm_apply, aaV]
    exact ⟨q, s, hs, heq, congrArg Subtype.val hxeq, dPW⟩
  have htail (t : ℝ) (ht : t ∈ Ioo v L) :
      dQ '' ((Subtype.val : U → M) ⁻¹' (N.region t L)) =
        {z : E3 | sigma t < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hs : (N.dD x.val).2 ∈ Ioo v L :=
        ⟨ht.1.trans hx.2.1, hx.2.2⟩
      have hf := oA (N.dD x.val).1 (N.dD x.val).2
        x hs (N.an7 hx.1).symm
      change sigma t < ‖dQ x‖
      rw [hf, hnorm _ _ hs]
      exact diK ht hs hx.2.1
    · intro hz
      have hzt : ‖z‖ ∈ sigma.target := by
        rw [aKg]
        exact (aao t ht).trans hz
      obtain ⟨q, s, hs, heq, hpoint, _⟩ := ads z hzt
      have hts : t < s := by
        by_contra hnot
        have hle := diK.monotoneOn hs ht (le_of_not_gt hnot)
        rw [heq] at hle
        exact (not_le_of_gt hz) hle
      refine ⟨dQ.symm z, ?_, dQ.apply_symm_apply z⟩
      change (dQ.symm z).val ∈ N.region t L
      rw [hpoint]
      refine ⟨N.acj ⟨mem_univ _, hdomain hs⟩, ?_⟩
      rw [N.aon (q, s) (hdomain hs)]
      exact ⟨hts, hs.2⟩
  have j8 (t : ℝ) (ht : t ∈ Ioo v L) :
      dQ '' ((Subtype.val : U → M) ⁻¹' (K t)) = closedBall 0 (sigma t) := by
    have hcomp : (Subtype.val : U → M) ⁻¹' (K t) =
        ((Subtype.val : U → M) ⁻¹' (N.region t L))ᶜ := by
      ext x
      change (x.val ∈ C.carrier ∧ x.val ∉ N.region t L) ↔ x.val ∉ N.region t L
      exact ⟨fun hx => hx.2, fun hx => ⟨x.property, hx⟩⟩
    have aaV : dQ '' (((Subtype.val : U → M) ⁻¹' (N.region t L))ᶜ) =
        (dQ '' ((Subtype.val : U → M) ⁻¹' (N.region t L)))ᶜ := by
      simpa only [Diffeomorph.coe_toHomeomorph] using
        dQ.toHomeomorph.image_compl ((Subtype.val : U → M) ⁻¹' (N.region t L))
    rw [hcomp, aaV, htail t ht]
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, mem_closedBall_zero_iff]
  have hopen (t : ℝ) (ht : t ∈ Ioo v L) :
      dQ '' ((Subtype.val : U → M) ⁻¹' interior (K t)) = ball 0 (sigma t) := by
    have hval : IsOpenMap (Subtype.val : U → M) :=
      C.rO.isOpenEmbedding_subtypeVal.isOpenMap
    have aaV : dQ '' interior ((Subtype.val : U → M) ⁻¹' (K t)) =
        interior (dQ '' ((Subtype.val : U → M) ⁻¹' (K t))) := by
      simpa only [Diffeomorph.coe_toHomeomorph] using
        dQ.toHomeomorph.image_interior ((Subtype.val : U → M) ⁻¹' (K t))
    rw [hval.preimage_interior_eq_interior_preimage continuous_subtype_val, aaV, j8 t ht,
      interior_closedBall (0 : E3) (mo t ht).ne']
  have ha : a ∈ Ioo v L := ⟨hva, hab.trans hb⟩
  have hb' : b ∈ Ioo v L := ⟨hva.trans hab, hb⟩
  let hU : Nonempty U := ⟨dQ.symm 0⟩
  let e := U.openPartialHomeomorphSubtypeCoe hU
  let J := e.symm.trans dQ.toHomeomorph.toOpenPartialHomeomorph
  have hEt : e.target = C.carrier := U.openPartialHomeomorphSubtypeCoe_target hU
  have hJs : J.source = C.carrier := by
    change e.target ∩ e.symm ⁻¹' univ = C.carrier
    rw [preimage_univ, inter_univ, hEt]
  have hJf (x : U) : J x.val = dQ x := by
    change dQ (e.symm x.val) = dQ x
    congr 1
    exact e.left_inv (show x ∈ e.source from mem_univ _)
  let I := J.restrOpen (interior (K b)) isOpen_interior
  have hIs : I.source = interior (K b) := by
    change J.source ∩ interior (K b) = interior (K b)
    rw [hJs]
    exact inter_eq_right.mpr (interior_subset.trans sdiff_subset)
  have hIf (x : U) : I x.val = dQ x := hJf x
  have hIi (z : E3) : I.symm z = (dQ.symm z).val := rfl
  have hIt : I.target = ball 0 (sigma b) := by
    rw [← I.image_source_eq_target, hIs]
    have himage : I '' interior (K b) =
        dQ '' ((Subtype.val : U → M) ⁻¹' interior (K b)) := by
      ext z
      constructor
      · rintro ⟨x, hx, hxeq⟩
        let y : U := ⟨x, (interior_subset hx).1⟩
        exact ⟨y, hx, (hIf y).symm.trans hxeq⟩
      · rintro ⟨x, hx, hxeq⟩
        exact ⟨x.val, hx, (hIf x).trans hxeq⟩
    exact himage.trans (hopen b hb')
  have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm C.carrier := by
    have hcomp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ e.symm) C.carrier :=
      contMDiff_id.contMDiffOn.congr (fun x hx => e.right_inv (hEt.symm ▸ hx))
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm C.carrier x).mp (hcomp x hx)
  have hI : ContMDiffOn (𝓡 3) (𝓡 3) ∞ I I.source := by
    have hJ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ J C.carrier :=
      dQ.contMDiff.comp_contMDiffOn he
    exact hJ.mono (hIs ▸ interior_subset.trans sdiff_subset)
  have hiI : ContMDiffOn (𝓡 3) (𝓡 3) ∞ I.symm I.target :=
    (contMDiff_subtype_val.comp dQ.symm.contMDiff).contMDiffOn
  have aYz : I '' (N.region a b) =
      {z : E3 | sigma a < ‖z‖ ∧ ‖z‖ < sigma b} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      let y : U := ⟨x, C.b8n hx.1⟩
      have hs : (N.dD x).2 ∈ Ioo v L :=
        ⟨hva.trans hx.2.1, hx.2.2.trans hb⟩
      have hf := (hIf y).trans (oA (N.dD x).1
        (N.dD x).2 y hs (N.an7 hx.1).symm)
      change sigma a < ‖I x‖ ∧ ‖I x‖ < sigma b
      rw [hf, hnorm _ _ hs]
      exact ⟨diK ha hs hx.2.1, diK hs hb' hx.2.2⟩
    · intro hz
      have hzt : ‖z‖ ∈ sigma.target := by
        rw [aKg]
        exact (aao a ha).trans hz.1
      obtain ⟨q, s, hs, heq, hpoint, _⟩ := ads z hzt
      have hsa : a < s := by
        by_contra hnot
        have hle := diK.monotoneOn hs ha (le_of_not_gt hnot)
        rw [heq] at hle
        exact (not_le_of_gt hz.1) hle
      have hsb : s < b := by
        by_contra hnot
        have hle := diK.monotoneOn hb' hs (le_of_not_gt hnot)
        rw [heq] at hle
        exact (not_le_of_gt hz.2) hle
      refine ⟨(dQ.symm z).val, ?_, (hIf (dQ.symm z)).trans (dQ.apply_symm_apply z)⟩
      rw [hpoint]
      refine ⟨N.acj ⟨mem_univ _, hdomain hs⟩, ?_⟩
      rw [N.aon (q, s) (hdomain hs)]
      exact ⟨hsa, hsb⟩
  refine ⟨dQ, A, r0, sigma, I, hr0, hsrc, aKg, hsmooth, cGy, hmono, hderiv,
    oA, fun t ht => ⟨htail t ht, j8 t ht, hopen t ht⟩,
    hIs, hIt, hI, hiI, fun x _ => hIf x, fun z _ => hIi z, aYz, ?_⟩
  intro q s hs
  have hs' : s ∈ Ioo v L := ⟨hva.trans hs.1, hs.2.trans hb⟩
  have hxN : N.cO (q, s) ∈ N.aB4.target :=
    N.acj ⟨mem_univ _, hdomain hs'⟩
  let x : U := ⟨N.cO (q, s), C.b8n hxN⟩
  have hxI : N.cO (q, s) ∈ I.source := by
    rw [hIs]
    have adfY := (C.bNQ
      (show b ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ from ⟨hv.1.trans hb'.1, hb⟩)).2.2.2.1
    rw [adfY]
    apply Or.inr
    refine ⟨hxN, ?_⟩
    rw [N.aon (q, s) (hdomain hs')]
    exact ⟨hv.1.trans hs'.1, hs.2⟩
  have yI : I (N.cO (q, s)) = sigma s • (azv A q).val :=
    (hIf x).trans (oA q s x hs' rfl)
  have htarget := I.map_source hxI
  rw [yI] at htarget
  have yQ := I.left_inv hxI
  rw [yI] at yQ
  exact ⟨hxI, yI, htarget, yQ⟩
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem rSb
    (hS : ca5)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (eFk : C2.aqJ = bkU.euclidean)
    (hcompact : IsCompact (C1.carrier ∪ C2.carrier)) :
    let +nondep U2 : TopologicalSpace.Opens M :=
      { carrier := C2.carrier, is_open' := C2.rO }
    let L := C1.epsilon⁻¹
    let Y := C1.carrier ∪ C2.carrier
    let N := C1
    let K : ℝ → Set M := fun s => C1.carrier \ N.region s L
    let V : ℝ → Set M := fun s => interior (K s)
    let W : ℝ → Set M := fun s => Y \ K s
    ∃ v ∈ Ioo (-L) L, (Y \ C2.carrier) ⊆ V v ∧
      let +nondep c := (v + L) / 2
      let +nondep h := (L - v) / 4
      let a := c - h * (3 / 4)
      let b := c - h * (1 / 2)
      0 < h ∧ v < c - h ∧ c + h < L ∧
      v < a ∧ a < b ∧ b < L ∧
      ∃ (aYu : Diffeomorph (𝓡 3) (𝓡 3) U2 E3 ∞)
        (e : OpenPartialHomeomorph (aZ × ℝ) U2)
        (S : aY1
          (fun p : aZ × ℝ => (aYu : U2 → E3)
            ((e : aZ × ℝ → U2) (p.1, c + h * p.2))) (1 / 4))
        (J : OpenPartialHomeomorph M E3),
        e.source = univ ×ˢ Ioo v L ∧
        e.target = (Subtype.val : U2 → M) ⁻¹' N.region v L ∧
        (∀ z ∈ e.source, (e z).val = N.cO z) ∧
        (∀ x : U2, e.symm x = N.dD x.val) ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target ∧
        bIR (fun p => aYu (e (p.1, c + h * p.2))) ∧
        S.side = -1 ∧
        (∀ t ∈ Ico (1 / 4 : ℝ) 1,
          aYu '' ((Subtype.val : U2 → M) ⁻¹' (Y \ V (c - h * t))) =
              S.chart '' closedBall 0 (S.radial t) ∧
          aYu '' ((Subtype.val : U2 → M) ⁻¹' W (c - h * t)) =
              S.chart '' ball 0 (S.radial t)) ∧
        J.source = W a ∧ J.target = ball 0 (S.radial (3 / 4)) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ J J.source ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ J.symm J.target ∧
        (J.symm : E3 → M) = (fun z => (aYu.symm (S.chart z)).val) ∧
        (∀ x : U2, x.val ∈ J.source → S.chart (J x.val) = aYu x) ∧
        V b ∪ J.source = Y ∧ V b ∩ J.source = N.region a b ∧
        J '' (N.region a b) =
          {z : E3 | S.radial (1 / 2) < ‖z‖ ∧ ‖z‖ < S.radial (3 / 4)} ∧
        (∀ (q : aZ) (t : ℝ), t ∈ Ico (1 / 4) (3 / 4) →
          N.cO (q, c - h * t) ∈ J.source ∧
          J (N.cO (q, c - h * t)) =
            S.radial t • (S.amf q).val) ∧
        (∀ (q : aZ) (t : ℝ), t ∈ Icc (1 / 2) (3 / 4) →
          J.symm (S.radial t • (S.amf q).val) =
            N.cO (q, c - h * t)) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let U2 : TopologicalSpace.Opens M :=
    { carrier := C2.carrier, is_open' := C2.rO }
  let L := C1.epsilon⁻¹
  let Y := C1.carrier ∪ C2.carrier
  let N := C1
  let K : ℝ → Set M := fun s => C1.carrier \ N.region s L
  let V : ℝ → Set M := fun s => interior (K s)
  let W : ℝ → Set M := fun s => Y \ K s
  let Q : ℝ → Set M := fun s => Y \ V s
  let Sigma : ℝ → Set M := fun s => N.cO '' (univ ×ˢ ({s} : Set ℝ))
  have adr := rR7 C1 C2 hcompact
  obtain ⟨v, hv, aHg, ahw⟩ := adr
  change v ∈ Ioo (-L) L at hv
  change (Y \ C2.carrier) ⊆ V v at aHg
  let c := (v + L) / 2
  let h := (L - v) / 4
  let a := c - h * (3 / 4)
  let b := c - h * (1 / 2)
  have hh : 0 < h := by dsimp only [h]; linarith [hv.2]
  have hleft : v < c - h := by dsimp only [c, h]; linarith [hv.2]
  have hright : c + h < L := by dsimp only [c, h]; linarith [hv.2]
  have hva : v < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hbL : b < L := by dsimp only [b]; linarith
  refine ⟨v, hv, aHg, hh, hleft, hright, hva, hab, hbL, ?_⟩
  have hdom {s : ℝ} (hs : s ∈ Ioo v L) :
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    exact ⟨hv.1.trans hs.1, hs.2⟩
  have aa9 {z : aZ × ℝ} (hz : z ∈ univ ×ˢ Ioo v L) :
      N.cO z ∈ C2.carrier := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, abC⟩ :=
      ahw ((v + z.2) / 2) ((z.2 + L) / 2)
        (by linarith [hz.2.1]) (by linarith [hz.2.1, hz.2.2])
        (by linarith [hz.2.2])
    exact abC ⟨z, ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩, rfl⟩
  have j8 {s : ℝ} (hs : s ∈ Ioo v L) :
      IsOpen (W s) ∧ closure (W s) = Q s ∧ interior (Q s) = W s ∧
      IsCompact (Q s) ∧ Q s ⊆ C2.carrier ∧ frontier (Q s) = Sigma s := by
    obtain ⟨_, ho, hc, hi, hq, hsub, hf, _, _, _, _, _⟩ :=
      ahw s ((s + L) / 2) hs.1 (by linarith [hs.2]) (by linarith [hs.2])
    refine ⟨ho, hc, hi, hq, hsub, ?_⟩
    rw [hq.isClosed.frontier_eq, hi, ← hc, ← ho.frontier_eq]
    exact hf
  let R := C2.aIN
  let : TopologicalSpace R.model := R.az6
  let : ChartedSpace E3 R.model := R.aEV
  let : IsManifold (𝓡 3) ∞ R.model := R.aKT
  obtain ⟨F, _, _⟩ := rQ7 U2 R
  have hstd : Nonempty (Diffeomorph (𝓡 3) (𝓡 3) R.model E3 ∞) := by
    have hs := R.aZO
    split at hs
    · exact hs
    · simp_all only [reduceCtorEq]
  obtain ⟨D0⟩ := hstd
  let aYu := F.trans D0
  let hU2 : Nonempty U2 := ⟨aYu.symm 0⟩
  let f := N.aB4.symm
  let e0 : OpenPartialHomeomorph (aZ × ℝ) U2 := (f.subtypeRestr hU2).symm
  let e := e0.restrOpen (univ ×ˢ Ioo v L) (isOpen_univ.prod isOpen_Ioo)
  have he0 {z : aZ × ℝ} (hz : z ∈ univ ×ˢ Ioo v L) : z ∈ e0.source := by
    change z ∈ (f.subtypeRestr hU2).target
    rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
      U2.openPartialHomeomorphSubtypeCoe_target]
    change z ∈ N.aB4.source ∧ N.cO z ∈ C2.carrier
    rw [N.c6o]
    exact ⟨⟨mem_univ _, hdom hz.2⟩, aa9 hz⟩
  have hes : e.source = univ ×ˢ Ioo v L := inter_eq_right.mpr (fun _ hz => he0 hz)
  have hef (z : aZ × ℝ) (hz : z ∈ e.source) :
      (e z).val = N.cO z :=
    f.subtypeRestr_symm_apply hU2 (he0 (hes ▸ hz))
  have hei (x : U2) : e.symm x = N.dD x.val := rfl
  have het : e.target = (Subtype.val : U2 → M) ⁻¹' N.region v L := by
    ext x
    change (x ∈ e0.target ∧ e0.symm x ∈ univ ×ˢ Ioo v L) ↔ _
    rw [show e0.target = (Subtype.val : U2 → M) ⁻¹' N.aB4.target from
      f.subtypeRestr_source hU2]
    change (x.val ∈ N.aB4.target ∧ N.dD x.val ∈ univ ×ˢ Ioo v L) ↔ _
    simp only [mem_prod, mem_univ, true_and, mem_preimage]
    rfl
  have he : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source := by
    have hm : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO e.source :=
      N.acz.mono (fun z hz => ⟨mem_univ _, hdom ((hes ▸ hz).2)⟩)
    have hc : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (Subtype.val ∘ e) e.source := hm.congr hef
    intro z hz
    exact (ContMDiffWithinAt.subtypeVal_comp_iff U2 e e.source z).mp (hc z hz)
  have bdi : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target := by
    exact N.afX.comp contMDiff_subtype_val.contMDiffOn
      (fun x hx => (show x ∈ (Subtype.val : U2 → M) ⁻¹' N.region v L from het ▸ hx).1)
  have aad := rRN aYu e hes he bdi hh hleft hright
  obtain ⟨S⟩ := hS _ aad (1 / 4) (by norm_num) (by norm_num)
  have ju (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) 1) :
      c + h * (S.side * t) ∈ Ioo v L := by
    rcases mul_self_eq_one_iff.mp S.dBP with hs | hs
    · rw [hs, one_mul]
      constructor <;> nlinarith [ht.1, ht.2]
    · rw [hs, neg_one_mul]
      constructor <;> nlinarith [ht.1, ht.2]
  have rSi : IsOpenMap (Subtype.val : U2 → M) :=
    C2.rO.isOpenEmbedding_subtypeVal.isOpenMap
  have dss (s : ℝ) (hs : s ∈ Ioo v L) :
      (Subtype.val : U2 → M) '' ((Subtype.val : U2 → M) ⁻¹' Q s) = Q s := by
    ext x
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy,
      fun hx => ⟨⟨x, (j8 hs).2.2.2.2.1 hx⟩, hx, rfl⟩⟩
  have rSj (T : Set M) :
      interior (aYu '' ((Subtype.val : U2 → M) ⁻¹' T)) =
        aYu '' ((Subtype.val : U2 → M) ⁻¹' interior T) := by
    have hh := aYu.toHomeomorph.image_interior ((Subtype.val : U2 → M) ⁻¹' T)
    rw [← rSi.preimage_interior_eq_interior_preimage continuous_subtype_val] at hh
    exact hh.symm
  have adfZ (T : Set M) :
      frontier (aYu '' ((Subtype.val : U2 → M) ⁻¹' T)) =
        aYu '' ((Subtype.val : U2 → M) ⁻¹' frontier T) := by
    have hh := aYu.toHomeomorph.image_frontier ((Subtype.val : U2 → M) ⁻¹' T)
    rw [← rSi.preimage_frontier_eq_frontier_preimage continuous_subtype_val] at hh
    exact hh.symm
  have ahJ (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) 1) :
      aYu '' ((Subtype.val : U2 → M) ⁻¹' Q (c + h * (S.side * t))) =
        S.chart '' closedBall 0 (S.radial t) := by
    let s := c + h * (S.side * t)
    have hs : s ∈ Ioo v L := ju t ht
    obtain ⟨_, _, hi, hQ, hQC, cW⟩ := j8 hs
    have hP : IsCompact (aYu '' ((Subtype.val : U2 → M) ⁻¹' Q s)) := by
      apply IsCompact.image _ aYu.continuous
      apply Subtype.isCompact_iff.mpr
      rw [dss s hs]
      exact hQ
    have hPi : (interior (aYu '' ((Subtype.val : U2 → M) ⁻¹' Q s))).Nonempty := by
      rw [rSj, hi]
      let q := (N.dD N.bYY).1
      let z : aZ × ℝ := (q, (s + L) / 2)
      have hz : z ∈ univ ×ˢ Ioo v L :=
        ⟨mem_univ _, by dsimp only [z]; linarith [hs.1, hs.2],
          by dsimp only [z]; linarith [hs.2]⟩
      let x : U2 := ⟨N.cO z, aa9 hz⟩
      refine ⟨aYu x, x, ?_, rfl⟩
      refine ⟨Or.inl (C1.b8n
        (N.acj ⟨mem_univ _, hdom hz.2⟩)), ?_⟩
      intro hxK
      apply hxK.2
      refine ⟨N.acj ⟨mem_univ _, hdom hz.2⟩, ?_⟩
      rw [N.aon z (hdom hz.2)]
      dsimp only [z]
      constructor <;> linarith [hs.2]
    have hBi : IsPreconnected (interior (S.chart '' closedBall 0 (S.radial t))) := by
      rw [S.i6m ht]
      exact isPreconnected_ball.image S.chart
        (S.a4n.continuousOn.mono (ball_subset_ball (S.cIm t ht).le))
    have duO : frontier (aYu '' ((Subtype.val : U2 → M) ⁻¹' Q s)) =
        frontier (S.chart '' closedBall 0 (S.radial t)) := by
      rw [adfZ, cW, S.npH ht,
        S.kw1 ht]
      ext y
      constructor
      · rintro ⟨x, ⟨⟨q, u⟩, ⟨_, hu⟩, hqx⟩, rfl⟩
        have hus : u = s := hu
        subst u
        refine ⟨q, mem_univ _, ?_⟩
        exact congrArg aYu
          (Subtype.ext ((hef (q, s) (hes.symm ▸ ⟨mem_univ _, hs⟩)).trans hqx))
      · rintro ⟨q, _, rfl⟩
        refine ⟨e (q, s), ?_, rfl⟩
        exact ⟨(q, s), ⟨mem_univ _, rfl⟩,
          (hef (q, s) (hes.symm ▸ ⟨mem_univ _, hs⟩)).symm⟩
    exact IsCompact.rQ0
      (NormedSpace.unbounded_univ ℝ E3) hP (S.e6u ht)
      hBi (S.npI ht).isPreconnected hPi duO
  have kH : S.side = -1 := by
    rcases mul_self_eq_one_iff.mp S.dBP with hs | hs
    · let q := (N.dD N.bYY).1
      have ht0 : (1 / 2 : ℝ) ∈ Ico (1 / 4 : ℝ) 1 := by norm_num
      have ht1 : (3 / 4 : ℝ) ∈ Ico (1 / 4 : ℝ) 1 := by norm_num
      have hh0 := ju (1 / 2) ht0
      have hh1 := ju (3 / 4) ht1
      rw [hs, one_mul] at hh0 hh1
      let x := e (q, c + h * (1 / 2))
      have hxval : x.val = N.cO (q, c + h * (1 / 2)) :=
        hef _ (hes.symm ▸ ⟨mem_univ _, hh0⟩)
      have hxB : aYu x ∈ S.chart '' closedBall 0 (S.radial (3 / 4)) := by
        refine ⟨S.radial (1 / 2) • (S.amf q).val, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            mem_sphere_zero_iff_norm.mp (S.amf q).property,
            mul_one, abs_of_pos (S.bqT _ ht0)]
          exact (S.bjd ht0 ht1 (by norm_num)).le
        · simpa only [hs, one_mul] using S.cRC q (1 / 2) ht0
      have heq := ahJ (3 / 4) ht1
      rw [hs, one_mul] at heq
      obtain ⟨y, hy, hyx⟩ := heq.symm ▸ hxB
      have hyx' : y = x := aYu.injective hyx
      have hxQ : x.val ∈ Q (c + h * (3 / 4)) := hyx' ▸ hy
      exfalso
      apply hxQ.2
      have hc := C1.bNQ
        (show c + h * (3 / 4) ∈ Ioo (-L) L from ⟨hv.1.trans hh1.1, hh1.2⟩)
      change x.val ∈ interior (K (c + h * (3 / 4)))
      rw [hc.2.2.2.1]
      apply Or.inr
      rw [hxval]
      refine ⟨N.acj ⟨mem_univ _, hdom hh0⟩, ?_⟩
      rw [N.aon _ (hdom hh0)]
      exact ⟨hv.1.trans hh0.1, by linarith⟩
    · exact hs
  have a6E (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) 1) :
      aYu '' ((Subtype.val : U2 → M) ⁻¹' Q (c - h * t)) =
          S.chart '' closedBall 0 (S.radial t) ∧
      aYu '' ((Subtype.val : U2 → M) ⁻¹' W (c - h * t)) =
          S.chart '' ball 0 (S.radial t) := by
    have hs := ju t ht
    have hb := ahJ t ht
    simp only [kH, neg_one_mul, mul_neg, ← sub_eq_add_neg] at hs hb
    refine ⟨hb, ?_⟩
    have hh := congrArg interior hb
    rw [rSj, (j8 hs).2.2.1, S.i6m ht] at hh
    exact hh
  have htm : (3 / 4 : ℝ) ∈ Ico (1 / 4 : ℝ) 1 := by norm_num
  have htl : (1 / 2 : ℝ) ∈ Ico (1 / 4 : ℝ) 1 := by norm_num
  let rm := S.radial (3 / 4)
  let rl := S.radial (1 / 2)
  have hrm : 0 < rm := S.bqT _ htm
  have hrlt : rm < S.radius := S.cIm _ htm
  have nql : rl < rm := S.bjd htl htm (by norm_num)
  obtain ⟨D, hDs, _, hDf, hD, hDi⟩ := S.e6s
  let Dm := D.restrOpen (ball 0 rm) isOpen_ball
  have nqm : ball (0 : E3) rm ⊆ D.source := by
    rw [hDs]
    exact ball_subset_ball hrlt.le
  have g1g : Dm.source = ball 0 rm := inter_eq_right.mpr nqm
  have g1h : (Dm : E3 → E3) = S.chart := hDf
  have rSa : Dm.target = S.chart '' ball 0 rm := by
    rw [← Dm.image_source_eq_target, g1g, g1h]
  let incl := U2.openPartialHomeomorphSubtypeCoe hU2
  let G := (Dm.trans aYu.symm.toHomeomorph.toOpenPartialHomeomorph).trans incl
  let J := G.symm
  have hJt : J.target = ball 0 rm := by
    change (Dm.source ∩ Dm ⁻¹' univ) ∩
      (fun z => aYu.symm (Dm z)) ⁻¹' univ = ball 0 rm
    simp only [preimage_univ, inter_univ, g1g]
  have hJi : (J.symm : E3 → M) = fun z => (aYu.symm (S.chart z)).val := by
    funext z
    change (aYu.symm (Dm z)).val = (aYu.symm (S.chart z)).val
    rw [g1h]
  have hJs : J.source = W a := by
    have heq : J.symm '' J.target = W a := by
      rw [hJi, hJt]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzW : aYu (aYu.symm (S.chart z)) ∈
            aYu '' ((Subtype.val : U2 → M) ⁻¹' W a) := by
          rw [aYu.apply_symm_apply, (a6E (3 / 4) htm).2]
          exact ⟨z, hz, rfl⟩
        obtain ⟨y, hy, heq⟩ := hzW
        have hyx := congrArg (Subtype.val : U2 → M) (aYu.injective heq)
        change (aYu.symm (S.chart z)).val ∈ W a
        exact hyx ▸ (show y.val ∈ W a from hy)
      · intro hx
        have hxQ : x ∈ Q a := by
          obtain ⟨ho, hc, _, _, _, _⟩ := j8 (show a ∈ Ioo v L from ⟨hva, hab.trans hbL⟩)
          exact hc ▸ subset_closure hx
        let y : U2 := ⟨x, (j8 ⟨hva, hab.trans hbL⟩).2.2.2.2.1 hxQ⟩
        have hy : aYu y ∈ S.chart '' ball 0 rm :=
          (a6E (3 / 4) htm).2 ▸ mem_image_of_mem aYu hx
        obtain ⟨z, hz, heq⟩ := hy
        refine ⟨z, hz, ?_⟩
        have hh := congrArg (fun w => (aYu.symm w).val) heq
        simpa only [aYu.symm_apply_apply] using hh
    exact J.symm.image_source_eq_target.symm.trans heq
  have hJf (x : U2) (hx : x.val ∈ J.source) : S.chart (J x.val) = aYu x := by
    have hi := J.left_inv hx
    rw [hJi] at hi
    have heq : aYu.symm (S.chart (J x.val)) = x := Subtype.ext hi
    simpa only [aYu.apply_symm_apply] using congrArg aYu heq
  have hincl : ContMDiffOn (𝓡 3) (𝓡 3) ∞ incl.symm C2.carrier := by
    have ht : incl.target = C2.carrier := U2.openPartialHomeomorphSubtypeCoe_target hU2
    have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ incl.symm) C2.carrier :=
      contMDiff_id.contMDiffOn.congr (fun x hx => incl.right_inv (ht.symm ▸ hx))
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff U2 incl.symm C2.carrier x).mp (hc x hx)
  have hJsub : J.source ⊆ C2.carrier := by
    intro x hx
    rw [hJs] at hx
    obtain ⟨_, hc, _, _, hs, _⟩ := j8 (show a ∈ Ioo v L from ⟨hva, hab.trans hbL⟩)
    exact hs (hc ▸ subset_closure hx)
  have ikE : ContMDiffOn (𝓡 3) (𝓡 3) ∞ J J.source := by
    have nqn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Dm.symm Dm.target :=
      hDi.contMDiffOn.mono (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := Dm.image_source_eq_target.symm ▸ hz
        exact D.map_source hw.1)
    apply nqn.comp (aYu.contMDiff.comp_contMDiffOn (hincl.mono hJsub))
    intro x hx
    have hx' := J.map_source hx
    have hz := Dm.map_source (g1g.symm ▸ (hJt ▸ hx'))
    have heq : Dm (J x) = aYu (incl.symm x) := by
      rw [g1h]
      have hv : (incl.symm x).val = x := incl.right_inv
        ((U2.openPartialHomeomorphSubtypeCoe_target hU2).symm ▸ hJsub hx)
      simpa only [hv] using hJf (incl.symm x) (hv.symm ▸ hx)
    change aYu (incl.symm x) ∈ Dm.target
    exact heq ▸ hz
  have nqo : ContMDiffOn (𝓡 3) (𝓡 3) ∞ J.symm J.target := by
    rw [hJi, hJt]
    exact (contMDiff_subtype_val.comp aYu.symm.contMDiff).comp_contMDiffOn
      (S.a4n.mono (ball_subset_ball hrlt.le)).contMDiffOn
  obtain ⟨_, _, _, _, _, _, _, _, hcover, hover, _, _⟩ := ahw a b hva hab hbL
  have asK : V b ∪ J.source = Y := by rw [hJs]; exact hcover
  have nqu : V b ∩ J.source = N.region a b := by rw [hJs]; exact hover
  have aYz : J '' (N.region a b) = {z : E3 | rl < ‖z‖ ∧ ‖z‖ < rm} := by
    have hQb (x : U2) (hx : x.val ∈ J.source) :
        x.val ∈ Q b ↔ J x.val ∈ closedBall 0 rl := by
      constructor
      · intro hxb
        have him := (a6E (1 / 2) htl).1 ▸ mem_image_of_mem aYu hxb
        obtain ⟨z, hz, heq⟩ := him
        have hzS : z ∈ ball (0 : E3) S.radius :=
          closedBall_subset_ball (nql.trans hrlt) hz
        have hxS : J x.val ∈ ball (0 : E3) S.radius :=
          ball_subset_ball hrlt.le (hJt ▸ J.map_source hx)
        have he := S.jCj hxS hzS ((hJf x hx).trans heq.symm)
        exact he.symm ▸ hz
      · intro hxr
        have him : aYu x ∈ S.chart '' closedBall 0 rl :=
          ⟨J x.val, hxr, hJf x hx⟩
        obtain ⟨y, hy, heq⟩ := (a6E (1 / 2) htl).1.symm ▸ him
        exact aYu.injective heq ▸ hy
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have kxj := nqu.symm ▸ hx
      let y : U2 := ⟨x, hJsub kxj.2⟩
      have hout : J x ∉ closedBall (0 : E3) rl := by
        intro hh
        exact ((hQb y kxj.2).mpr hh).2 kxj.1
      exact ⟨lt_of_not_ge (fun hn => hout (mem_closedBall_zero_iff.mpr hn)),
        mem_ball_zero_iff.mp (hJt ▸ J.map_source kxj.2)⟩
    · intro hz
      have hzJ : z ∈ J.target := hJt.symm ▸ mem_ball_zero_iff.mpr hz.2
      have hxJ := J.map_target hzJ
      let x : U2 := ⟨J.symm z, hJsub hxJ⟩
      have hxQ : x.val ∉ Q b := by
        intro hx
        have hnorm := (hQb x hxJ).mp hx
        rw [J.right_inv hzJ] at hnorm
        exact (not_le_of_gt hz.1) (mem_closedBall_zero_iff.mp hnorm)
      have hxY : x.val ∈ Y := (hJs ▸ hxJ).1
      have hxV : x.val ∈ V b := by
        by_contra hnot
        exact hxQ ⟨hxY, hnot⟩
      exact ⟨x.val, nqu ▸ ⟨hxV, hxJ⟩, J.right_inv hzJ⟩
  refine ⟨aYu, e, S, J, hes, het, hef, hei, he, bdi, aad, kH,
    a6E, hJs, hJt, ikE, nqo, hJi, hJf, asK, nqu, aYz, ?_, ?_⟩
  · intro q t ht
    have ht1 : t ∈ Ico (1 / 4 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have hr : S.radial t • (S.amf q).val ∈ J.target := by
      rw [hJt, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp (S.amf q).property,
        mul_one, abs_of_pos (S.bqT t ht1)]
      exact S.bjd ht1 htm ht.2
    have hi : J.symm (S.radial t • (S.amf q).val) =
        N.cO (q, c - h * t) := by
      rw [hJi]
      dsimp only
      rw [S.cRC q t ht1, aYu.symm_apply_apply]
      have hh := hef (q, c + h * (S.side * t))
        (hes.symm ▸ ⟨mem_univ _, ju t ht1⟩)
      simpa only [kH, neg_one_mul, mul_neg, ← sub_eq_add_neg] using hh
    refine ⟨hi ▸ J.map_target hr, ?_⟩
    rw [← hi, J.right_inv hr]
  · intro q t ht
    have ht1 : t ∈ Ico (1 / 4 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hJi]
    dsimp only
    rw [S.cRC q t ht1, aYu.symm_apply_apply]
    have hh := hef (q, c + h * (S.side * t))
      (hes.symm ▸ ⟨mem_univ _, ju t ht1⟩)
    simpa only [kH, neg_one_mul, mul_neg, ← sub_eq_add_neg] using hh
end PoincareMT.M25.abJ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Half" => Set.prod (Set.prod I I) (Icc (0 : ℝ) 1)
theorem aaKd
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {W S F Q O : Set X}
    {g : C3 → X} (hg : e5 e g Half) (hgi : InjOn g Half)
    (hgW : MapsTo g Half W)
    (f61 : ∀ z ∈ Half,(g z ∈ S ↔ z.2 = 0) ∧
      (g z ∈ F ↔ z.1.1 = 0) ∧ (g z ∈ Q ↔ z.1.2 ≤ 0))
    (hO : IsOpen O) (hgO : g 0 ∈ O) :
    ∃ (δ : ℝ) (f : C3 → X), 0 < δ ∧ δ ≤ 1 ∧
      (∀ z,f z = g (δ • z)) ∧
      e5 e f Half ∧ InjOn f Half ∧ f 0 = g 0 ∧
      MapsTo f Half (O ∩ W) ∧
      ∀ z ∈ Half,(f z ∈ S ↔ z.2 = 0) ∧
        (f z ∈ F ↔ z.1.1 = 0) ∧ (f z ∈ Q ↔ z.1.2 ≤ 0) := by
  let V : Set Half := (fun z => g z) ⁻¹' O
  have hV : IsOpen V := hO.preimage hg.continuousOn.domRestrict
  obtain ⟨U,hU,hUV⟩ := isOpen_induced_iff.mp hV
  have h0U : (0 : C3) ∈ U := by
    have h0 : (0 : C3) ∈ Half := by
      change ((0 : ℝ) ∈ I ∧ (0 : ℝ) ∈ I) ∧ (0 : ℝ) ∈ Icc 0 1
      norm_num
    change (⟨0,h0⟩ : Half) ∈ (Subtype.val : Half → C3) ⁻¹' U
    rw [hUV]
    exact hgO
  obtain ⟨ε,hε,hεU⟩ := alF.iOS hU h0U
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let a : C3 →L[ℝ] C3 := δ • ContinuousLinearMap.id ℝ C3
  have dbb (z : C3) (hz : z ∈ Half) : a z ∈ Half := by
    change ((-1 ≤ δ*z.1.1 ∧ δ*z.1.1 ≤ 1) ∧ (-1 ≤ δ*z.1.2 ∧ δ*z.1.2 ≤ 1)) ∧
      (0 ≤ δ*z.2 ∧ δ*z.2 ≤ 1)
    rcases hz with ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,⟨he,hf⟩⟩
    constructor
    · constructor <;> constructor <;> nlinarith
    · constructor <;> nlinarith
  have haU (z : C3) (hz : z ∈ Half) : a z ∈ U := by
    apply hεU
    change ((-ε ≤ δ*z.1.1 ∧ δ*z.1.1 ≤ ε) ∧ (-ε ≤ δ*z.1.2 ∧ δ*z.1.2 ≤ ε)) ∧
      (-ε ≤ δ*z.2 ∧ δ*z.2 ≤ ε)
    rcases hz with ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,⟨he,hf⟩⟩
    constructor
    · constructor <;> constructor <;> nlinarith
    · constructor <;> nlinarith
  let f := g ∘ a
  have hi := aa2 (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKH,_⟩,_⟩,_⟩ :=
    (hi.prod hi).prod (aa2 (by norm_num : (0 : ℝ) < 1))
  change K.space = Half at hKH
  have hf : e5 e f Half := by
    rw [←hKH]
    exact hg.afH K hK
      ⟨K,hK,rfl,K.wY a.toContinuousAffineMap⟩
      (fun z hz => dbb z (hKH.subset hz))
  have hfi : InjOn f Half := by
    intro z hz w hw heq
    have h := hgi (dbb z hz) (dbb w hw) heq
    change δ • z = δ • w at h
    exact (smul_right_injective C3 hδ.ne') h
  refine ⟨δ,f,hδ,hδ1,fun _ => rfl,hf,hfi,?_,?_,?_⟩
  · change g (a 0) = g 0
    rw [map_zero]
  · intro z hz
    refine ⟨?_,hgW (dbb z hz)⟩
    have hh : (⟨a z,dbb z hz⟩ : Half) ∈ (Subtype.val : Half → C3) ⁻¹' U := haU z hz
    rw [hUV] at hh
    exact hh
  · intro z hz
    obtain ⟨hS,hF,hQ⟩ := f61 (a z) (dbb z hz)
    change (g (a z) ∈ S ↔ z.2 = 0) ∧
      (g (a z) ∈ F ↔ z.1.1 = 0) ∧ (g (a z) ∈ Q ↔ z.1.2 ≤ 0)
    refine ⟨hS.trans ?_,hF.trans ?_,hQ.trans ?_⟩
    · change δ*z.2 = 0 ↔ z.2 = 0
      exact mul_eq_zero.trans (or_iff_right hδ.ne')
    · change δ*z.1.1 = 0 ↔ z.1.1 = 0
      exact mul_eq_zero.trans (or_iff_right hδ.ne')
    · change δ*z.1.2 ≤ 0 ↔ z.1.2 ≤ 0
      constructor <;> intro h <;> nlinarith
theorem aaDL
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S W Q F : Set X} {x : X}
    (B : Qa X V3)
    (hB : ∀ i,(e i).symm.trans B ∈ jz V3)
    (L : V3 ≃L[ℝ] C3) (hxB : x ∈ B.source) (hBx : B x = 0)
    (hQW : Q ⊆ W)
    (hW : ∀ z ∈ B.target,B.symm z ∈ W ↔ 0 ≤ (L z).2)
    (hS : ∀ z ∈ B.target,B.symm z ∈ S ↔ (L z).2 = 0)
    (hF : ∀ z ∈ B.target,B.symm z ∈ F ↔ (L z).1.1 = 0)
    (g : C3 → X) (hg : e5 e g Half) (hgi : InjOn g Half)
    (hg0 : g 0 = x) (hgW : MapsTo g Half W)
    (f61 : ∀ z ∈ Half,(g z ∈ S ↔ z.2 = 0) ∧
      (g z ∈ F ↔ z.1.1 = 0) ∧ (g z ∈ Q ↔ z.1.2 ≤ 0)) :
    ∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ (L (H y)).1.1 = 0) ∧
      (∀ y ∈ H.source,y ∈ Q ↔ (L (H y)).1.1 ≤ 0 ∧ (L (H y)).1.2 ≤ 0) ∧
      ∀ y ∈ H.source,y ∈ F ↔ (L (H y)).2 = 0 := by
  obtain ⟨_,f,_,_,_,hf,hfi,hf0,qUz,kel⟩ :=
    aaKd hg hgi hgW f61 B.open_source (hg0.symm ▸ hxB)
  exact aaEl B hB L hxB hBx hQW hW hS hF
    f hf hfi (hf0.trans hg0) (fun _ hz => (qUz hz).1)
    (fun _ hz => (qUz hz).2) kel
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aiV.aaC6
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : e5 e p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {n : ℕ} (P : Polygon P2 (n+3)) (hP : P.vH)
    (hPi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
        (beB : dO.aeD 8 1 ⊆ P.inside)
    {S : Set (lY ι κ L)} (s : oG e S)
    {A U C : Set P2} {f : P2 → lY ι κ L}
    {u0 u1 c d : P2} (hA : c8 P2 A (U ∪ C))
    (hU : c8 ℝ U {u0,u1}) (hC : c8 ℝ C {u0,u1})
    (hUC : U ∩ C = {u0,u1}) (hu : u0 ≠ u1)
    (hf : e5 e f A) (hfi : InjOn f A)
    (hS : f '' A ∩ S = f '' C)
    (hF : f '' A ∩ frontier (closure (p7 ι κ L \ D)) = f '' U)
    (hPS : p '' P.boundary ℝ ⊆ S)
    (hc : c ∈ P.boundary ℝ) (hd : d ∈ P.boundary ℝ) (hcd : c ≠ d)
    (h0 : f u0 = p c) (h1 : f u1 = p d)
    (hinter : f '' U ∩ p '' P.boundary ℝ = {f u0,f u1})
    (hSR : S ⊆ interior (p7 ι κ L))
    (m : ℕ) (ns : Fin m → ℕ) (Ps : ∀ i, Polygon P2 (ns i+3)) (k : Fin m)
    (hPk : (Ps k).boundary ℝ = P.boundary ℝ)
    (axW : p '' (⋃ i, (Ps i).boundary ℝ) = S ∩ frontier D)
    (hPs : ∀ i, Function.Injective (Ps i) ∧ (Ps i).vH)
    (hdisjoint : Pairwise (fun i j => Disjoint ((Ps i).boundary ℝ) ((Ps j).boundary ℝ)))
    (hstrict : ∀ i x, x ∈ (Ps i).boundary ℝ →
      -1 < depth 8 x ∧ depth 8 x < 1)
    (aZe : ∀ i, dO.aeD 8 1 ⊆ (Ps i).inside) :
    let E := closure (p7 ι κ L \ D)
    ∃ V W : Set P2, c8 ℝ V {c,d} ∧ c8 ℝ W {c,d} ∧
      V ∪ W = P.boundary ℝ ∧ V ∩ W = {c,d} ∧
      ∃ Z : Set P2, (Z = V ∨ Z = W) ∧
      ∃ j : (Fin 2 → ℝ) → lY ι κ L,
        e5 e j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
        j '' closedBall 0 1 ⊆ frontier E ∧
        j '' sphere 0 1 = f '' U ∪ p '' Z ∧
        j '' closedBall 0 1 ∩ S = p '' Z ∧
        f '' A ∩ j '' closedBall 0 1 = f '' U := by
  classical
  intro E
  let X := lY ι κ L
  obtain ⟨V,W,hV,hW,hVW,e1d,j,hj,hji,hjF,hjr,hjP,aSe⟩ :=
    b.aaC7 he hdim hi p hp hpi
      cW kL hint rP P hP hPi ahb beB s hA hU hC hUC hu hf hfi
      hS hF hPS hc hd hcd h0 h1 hinter
  have hUA : U ⊆ A := subset_union_left.trans hA.1
  have hCA : C ⊆ A := subset_union_right.trans hA.1
  have hfree : f '' U ∩ S ⊆ {f u0,f u1} := by
    rintro x ⟨⟨z,hz,rfl⟩,hxS⟩
    obtain ⟨w,hw,hh⟩ := hS.subset ⟨mem_image_of_mem f (hUA hz),hxS⟩
    have hwz := hfi (hCA hw) (hUA hz) hh
    have iOr := hUC.subset ⟨hz,hwz ▸ hw⟩
    simp only [mem_insert_iff,mem_singleton_iff] at iOr ⊢
    exact iOr.imp (congrArg f) (congrArg f)
  have aaC8 : S ∩ frontier E = p '' (⋃ i, (Ps i).boundary ℝ) := by
    rw [axW]
    ext x
    exact and_congr_right (fun hx => b.dX0 he hdim hi (hSR hx))
  have aLv (i : Fin m) (hik : i ≠ k) :
      Disjoint (p '' P.boundary ℝ) (p '' (Ps i).boundary ℝ) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ ⟨w,hw,hh⟩
    have egC := arO.mpr
      ⟨(ahb z hz).1.le,(ahb z hz).2.le⟩
    have aaC9 := arO.mpr
      ⟨(hstrict i w hw).1.le,(hstrict i w hw).2.le⟩
    have hwz := hpi aaC9 egC hh
    exact disjoint_left.mp (hdisjoint hik.symm) (hPk.symm.subset hz) (hwz ▸ hw)
  have hPsS (i : Fin m) : p '' (Ps i).boundary ℝ ⊆ S := by
    intro x hx
    exact (axW.subset ((image_mono (subset_iUnion _ i)) hx)).1
  have finish (Z : Set P2) (hZ : c8 ℝ Z {c,d})
      (hZP : Z ⊆ P.boundary ℝ) (lW : j '' sphere 0 1 = f '' U ∪ p '' Z) :
      j '' closedBall 0 1 ∩ S = p '' Z ∧
      f '' A ∩ j '' closedBall 0 1 = f '' U := by
    have aaDb : {f u0,f u1} ⊆ p '' Z := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact ⟨c,hZ.1 (by simp),h0.symm⟩
      · rw [mem_singleton_iff] at hx
        subst x
        exact ⟨d,hZ.1 (by simp),h1.symm⟩
    have bNk : j '' sphere 0 1 ∩ S = p '' Z := by
      rw [lW]
      apply Subset.antisymm
      · rintro x ⟨hx,hxs⟩
        rcases hx with hx | hx
        · exact aaDb (hfree ⟨hx,hxs⟩)
        · exact hx
      · intro x hx
        exact ⟨Or.inr hx,hPS ((image_mono hZP) hx)⟩
    have abZ (i : Fin m) (hik : i ≠ k) :
        Disjoint (j '' closedBall 0 1) (p '' (Ps i).boundary ℝ) := by
      apply aSe (ns i) (Ps i) (hPs i).2 (hPs i).1 (hstrict i) (aZe i)
      apply disjoint_left.mpr
      intro x hxr hxi
      exact disjoint_left.mp (aLv i hik)
        ((image_mono hZP) (bNk.subset ⟨hxr,hPsS i hxi⟩)) hxi
    constructor
    · apply Subset.antisymm
      · rintro x ⟨⟨z,hz,rfl⟩,hxS⟩
        by_cases hzr : z ∈ sphere (0 : Fin 2 → ℝ) 1
        · exact bNk.subset ⟨mem_image_of_mem j hzr,hxS⟩
        have aaDc := aaC8.subset ⟨hxS,hjF (mem_image_of_mem j hz)⟩
        obtain ⟨w,hw,hh⟩ := aaDc
        obtain ⟨i,hiw⟩ := mem_iUnion.mp hw
        by_cases hik : i = k
        · subst i
          exact False.elim (disjoint_left.mp hjP ⟨z,⟨hz,hzr⟩,rfl⟩
            ⟨w,hPk.subset hiw,hh⟩)
        · exact False.elim (disjoint_left.mp (abZ i hik)
            (mem_image_of_mem j hz) ⟨w,hiw,hh⟩)
      · intro x hx
        obtain ⟨z,hz,rfl⟩ := (bNk.symm.subset hx).1
        exact ⟨mem_image_of_mem j (sphere_subset_closedBall hz),
          (bNk.symm.subset hx).2⟩
    · apply Subset.antisymm
      · rintro x ⟨hxA,hxj⟩
        exact hF.subset ⟨hxA,hjF hxj⟩
      · intro x hxU
        have hxr : x ∈ j '' sphere 0 1 := lW.symm.subset (Or.inl hxU)
        exact ⟨(image_mono hUA) hxU,(image_mono sphere_subset_closedBall) hxr⟩
  refine ⟨V,W,hV,hW,hVW,e1d,?_⟩
  rcases hjr with hjr | hjr
  · exact ⟨V,Or.inl rfl,j,hj,hji,hjF,hjr,
      (finish V hV (fun z hz => hVW.subset (Or.inl hz)) hjr).1,
      (finish V hV (fun z hz => hVW.subset (Or.inl hz)) hjr).2⟩
  · exact ⟨W,Or.inr rfl,j,hj,hji,hjF,hjr,
      (finish W hW (fun z hz => hVW.subset (Or.inr hz)) hjr).1,
      (finish W hW (fun z hz => hVW.subset (Or.inr hz)) hjr).2⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem ank.aawr
    {X E F ι κ : Type*} [MetricSpace X] [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : ι → OpenPartialHomeomorph X V3} {f : X → E}
    {R Q₀ V : Set X} (O₀ S : κ → Set X)
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : IsCompact Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure (O₀ i.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f Q₀)
    (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R) (hSR : ∀ i, S i ⊆ interior R)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (i : κ) {d r : Set F} (hd : c8 (ℝ × ℝ) d r)
    (j : F → X) (hj : e5 e j d) (hji : InjOn j d)
    (hdR : j '' d ⊆ interior R)
    (kZ : (j '' d) ∩ (⋃ k, S k) = j '' r) (fsZ : j '' r ⊆ S i)
    (hV : IsOpen V) (hjV : j '' d ⊆ V) :
    ∃ (Q : Set X) (B : κ × Bool → Set X) (sB : ∀ b, oG e (B b))
      (O : κ → Set X) (W : ∀ k, (S k × unitInterval) ≃ₜ closure (O k)) (a : X),
      let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
      let C := connectedComponentIn A a
      Q = R \ ⋃ k, O k ∧ IsCompact Q ∧ j3 e Q ∧
      ank e f Q ∧
      (∀ k, IsOpen (O k) ∧ IsCompact (closure (O k)) ∧
        IsConnected (closure (O k)) ∧ closure (O k) ⊆ interior R) ∧
      Pairwise (fun k l => Disjoint (closure (O k)) (closure (O l))) ∧
      (∀ k z, (W k z : X) ∈ O k ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ k z, (W k z : X) ∈ S k ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ k, S k ⊆ closure (O k)) ∧
      frontier Q = frontier R ∪ ⋃ k, B k ∧
      Pairwise (fun k l => Disjoint (B k) (B l)) ∧
      (∀ k, B k ⊆ closure (O k.1)) ∧
      IsCompact C ∧ IsConnected C ∧ j3 e C ∧ S i ⊆ interior C ∧
      closure (O i) ⊆ interior C ∧
    ∃ (K eBL : Set X) (j₀ : V2 → X)
      (P : uY e (C ∩ (interior K)ᶜ) j₀)
      (k q : Bool → Set V3) (b : Bool)
      (caps : ∀ b, oG e (((sS i).map '' k b) ∪ P.adB b))
      (U : Set X) (WU : U ≃ₜ (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
      (σ : P3 × ℝ → X),
      IsCompact K ∧ j3 e K ∧ K ⊆ O i ∩ interior C ∧
      j₀ '' Disk = j '' d ∧ j₀ '' Rim = j '' r ∧
      MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (V ∩ interior C ∩ eBLᶜ) ∧
      (∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S i ↔ z.1 ∈ Rim) ∧
      IsOpen ((Subtype.val : S i → X) ⁻¹' (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)))) ∧
      (∀ b, c8 (ℝ × ℝ) (k b) (q b) ∧ k b ⊆ Sphere ∧
        c8 (ℝ × ℝ) (Sphere \ (k b \ q b)) (q b) ∧
        (sS i).map '' q b = P.aw0 b ∧
        ((sS i).map '' k b) ∩ P.wR = (sS i).map '' q b) ∧
      Disjoint ((sS i).map '' k true) ((sS i).map '' k false) ∧
      (((sS i).map '' k true) ∪ ((sS i).map '' k false)) ∪ (P.map '' (Rim ×ˢ J)) = S i ∧
      (∀ b, EqOn (caps b).map (sS i).map (k b) ∧
        (caps b).map '' (Sphere \ (k b \ q b)) = P.adB b) ∧
      e5 e σ (frontier (aqr 1) ×ˢ I) ∧
      (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (WU.symm z : X)) ∧
      IsCompact U ∧ j3 e U ∧ U ⊆ K ∪ P.wR ∧ U ⊆ interior C ∧
      (((sS i).map '' k b) ∪ P.adB b) ⊆ frontier U ∧
      (∀ x : U, (x : X) ∈ (((sS i).map '' k b) ∪ P.adB b) ↔
        (WU x : P3 × ℝ).2 = if b then (1 : ℝ) else 0) ∧
      ank e f (C \ interior U) ∧
      ank e f (A \ interior U) := by
  classical
  obtain ⟨Q,B,sB,O,W,a,aoW,hQ,akn,cVd,hO,blM,hW,bkS,hSC,cW,f6b,
      hBsub,ha,hCc,bgj,aXy,hZC,dXF,e0v,e0w,mEP,mEQ,hOf,aqt⟩ :=
    hno.aaug O₀ S W₀ a7a hQ₀ aVX hO₀ aYm a2c
      aEU aKi aQz B₀ sB₀ a3r a7b aJg sS hdis hR he hSR
      L g hg hgi hreal i hd j hj.continuousOn hdR kZ fsZ
  let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
  let C := connectedComponentIn A a
  have hCR : C ⊆ R := (connectedComponentIn_subset A a).trans inter_subset_left
  have aaws : ∀ z ∈ d, j z ∈ S i ↔ z ∈ r := by
    intro z hz
    constructor
    · intro hs
      obtain ⟨w,hw,hjwv⟩ := kZ.subset ⟨mem_image_of_mem j hz,mem_iUnion.mpr ⟨i,hs⟩⟩
      exact hji (hd.1 hw) hz hjwv ▸ hw
    · intro hr
      exact fsZ (mem_image_of_mem j hr)
  obtain ⟨K,eBL,j₀,P,k,q,b,caps,U,WU,σ,hK,aRw,hKO,hjd,hjr,hP,hmark,hopen,hk,hkd,
      bqR,adJ,e0x,hσ,aBp,hU,c4z,hUsub,hcap,e0y,dge⟩ :=
    (sS i).aawu hCc bgj aXy
      (fun x hx => hZC (Or.inl hx))
      (W i) (hO i).1 dXF (hW i) (bkS i) (hSC i)
      e0v e0w (fun b => B (i,b)) (fun b => sB (i,b))
      (fun b c hbc => f6b (by simpa using hbc))
      (fun b => hBsub (i,b)) (by
        rw [mEQ]
        congr 1
        ext x
        simp only [mem_union,mem_iUnion,Bool.exists_bool])
      f L g hf hg hgi (fun x hx => hreal x (hCR hx)) mEP hd j hj hji
      (fun z hz => hZC (Or.inr (mem_image_of_mem j hz))) aaws hV hjV
  have hUi : U ⊆ interior C := by
    intro x hx
    rcases hUsub hx with hxK | hxP
    · exact (hKO hxK).2
    · obtain ⟨z,hz,rfl⟩ := hxP
      exact (hP ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩).1.2
  have hAQ : A \ O i = Q := by
    rw [aoW]
    ext x
    simp only [A,mem_sdiff,mem_iUnion,Subtype.exists,not_exists]
    constructor
    · rintro ⟨⟨hxR,xQ⟩,hxi⟩
      refine ⟨hxR,fun j hj => ?_⟩
      by_cases hji : j = i
      · exact hxi (hji ▸ hj)
      · exact xQ j hji hj
    · rintro ⟨hxR,xQ⟩
      exact ⟨⟨hxR,fun j _ => xQ j⟩,xQ i⟩
  have e0z : ank e f (A \ interior U) :=
    (hAQ.symm ▸ cVd).mER
      (subset_closure.trans (dXF.trans interior_subset))
      (interior_subset.trans (hUi.trans interior_subset)) dge
  exact ⟨Q,B,sB,O,W,a,aoW,hQ,akn,cVd,hO,blM,hW,bkS,hSC,cW,f6b,hBsub,
    hCc,bgj,aXy,fun x hx => hZC (Or.inl hx),dXF,
    K,eBL,j₀,P,k,q,b,caps,U,WU,σ,hK,aRw,hKO,hjd,hjr,hP,hmark,hopen,hk,hkd,bqR,
    adJ,hσ,aBp,hU,c4z,hUsub,hUi,hcap,e0y,dge,e0z⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem ank.qOk
    {X E ι κ : Type*} [MetricSpace X] [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {f : X → E}
    {R Q₀ D : Set X} (O₀ S : κ → Set X)
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : IsCompact Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure (O₀ i.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f Q₀)
    (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R) (hSR : ∀ i, S i ⊆ interior R)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (i : κ) (hD : IsCompact D) (hDc : IsConnected D)
    (hDR : D ⊆ interior R) (fsR : ∀ k, k ≠ i → Disjoint D (S k))
    (nZ : (S i ∩ D).Nonempty)
    (p : V2 × ℝ → X) (hp : e5 e p (Disk ×ˢ Icc (-1 : ℝ) 1))
    (hpi : InjOn p (Disk ×ˢ Icc (-1 : ℝ) 1))
    (hpD : MapsTo p (Disk ×ˢ Icc (-1 : ℝ) 1) D)
    (hpS : ∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, p z ∈ S i ↔ z.1 ∈ Rim) :
    ∃ (Q : Set X) (B : κ × Bool → Set X) (sB : ∀ b, oG e (B b))
      (O : κ → Set X) (W : ∀ k, (S k × unitInterval) ≃ₜ closure (O k)) (a : X),
      let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
      let C := connectedComponentIn A a
      Q = R \ ⋃ k, O k ∧ IsCompact Q ∧ j3 e Q ∧
      ank e f Q ∧
      (∀ k, IsOpen (O k) ∧ IsCompact (closure (O k)) ∧
        IsConnected (closure (O k)) ∧ closure (O k) ⊆ interior R) ∧
      Pairwise (fun k l => Disjoint (closure (O k)) (closure (O l))) ∧
      (∀ k z, (W k z : X) ∈ O k ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ k z, (W k z : X) ∈ S k ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ k, S k ⊆ closure (O k)) ∧
      frontier Q = frontier R ∪ ⋃ k, B k ∧
      Pairwise (fun k l => Disjoint (B k) (B l)) ∧
      (∀ k, B k ⊆ closure (O k.1)) ∧
      IsCompact C ∧ IsConnected C ∧ j3 e C ∧ S i ⊆ interior C ∧
      closure (O i) ⊆ interior C ∧ D ⊆ interior C ∧
    ∃ (K eBL : Set X)
      (P : uY e (C ∩ (interior K)ᶜ) (fun z => p (z,0)))
      (k q : Bool → Set V3) (b : Bool)
      (caps : ∀ b, oG e (((sS i).map '' k b) ∪ P.adB b))
      (U : Set X) (WU : U ≃ₜ (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
      (σ : P3 × ℝ → X),
      IsCompact K ∧ j3 e K ∧ K ⊆ O i ∩ interior C ∧
      P.map = p ∧
      MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior C ∩ eBLᶜ) ∧
      (∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S i ↔ z.1 ∈ Rim) ∧
      IsOpen ((Subtype.val : S i → X) ⁻¹' (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)))) ∧
      (∀ b, c8 (ℝ × ℝ) (k b) (q b) ∧ k b ⊆ Sphere ∧
        c8 (ℝ × ℝ) (Sphere \ (k b \ q b)) (q b) ∧
        (sS i).map '' q b = P.aw0 b ∧
        ((sS i).map '' k b) ∩ P.wR = (sS i).map '' q b) ∧
      Disjoint ((sS i).map '' k true) ((sS i).map '' k false) ∧
      (((sS i).map '' k true) ∪ ((sS i).map '' k false)) ∪ (P.map '' (Rim ×ˢ J)) = S i ∧
      (∀ b, EqOn (caps b).map (sS i).map (k b) ∧
        (caps b).map '' (Sphere \ (k b \ q b)) = P.adB b) ∧
      e5 e σ (frontier (aqr 1) ×ˢ I) ∧
      (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (WU.symm z : X)) ∧
      IsCompact U ∧ j3 e U ∧ U ⊆ K ∪ P.wR ∧ U ⊆ interior C ∧
      (((sS i).map '' k b) ∪ P.adB b) ⊆ frontier U ∧
      (∀ x : U, (x : X) ∈ (((sS i).map '' k b) ∪ P.adB b) ↔
        (WU x : P3 × ℝ).2 = if b then (1 : ℝ) else 0) ∧
      ank e f (C \ interior U) ∧
      ank e f (A \ interior U) := by
  classical
  obtain ⟨Q,B,sB,O,W,a,aoW,hQ,akn,cVd,hO,blM,hW,bkS,hSC,cW,f6b,
      hBsub,ha,hCc,bgj,aXy,hZC,dXF,e0v,e0w,mEP,mEQ,hOf,aqt⟩ :=
    hno.aar9 O₀ S W₀ a7a hQ₀ aVX hO₀ aYm a2c
      aEU aKi aQz B₀ sB₀ a3r a7b aJg sS hdis hR he hSR
      L g hg hgi hreal i hD hDc hDR fsR nZ
  let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
  let C := connectedComponentIn A a
  have hCR : C ⊆ R := (connectedComponentIn_subset A a).trans inter_subset_left
  obtain ⟨K,eBL,P,k,q,b,caps,U,WU,σ,hK,aRw,hKO,dHX,hP,hmark,hopen,hk,hkd,
      bqR,adJ,e0x,hσ,aBp,hU,c4z,hUsub,hcap,e0y,dge⟩ :=
    (sS i).aasa hCc bgj aXy
      (fun x hx => hZC (Or.inl hx))
      (W i) (hO i).1 dXF (hW i) (bkS i) (hSC i)
      e0v e0w (fun b => B (i,b)) (fun b => sB (i,b))
      (fun b c hbc => f6b (by simpa using hbc))
      (fun b => hBsub (i,b)) (by
        rw [mEQ]
        congr 1
        ext x
        simp only [mem_union,mem_iUnion,Bool.exists_bool])
      f L g hf hg hgi (fun x hx => hreal x (hCR hx)) mEP p hp hpi
      (fun z hz => hZC (Or.inr (hpD hz))) hpS
  have hUi : U ⊆ interior C := by
    intro x hx
    rcases hUsub hx with hxK | hxP
    · exact (hKO hxK).2
    · obtain ⟨z,hz,rfl⟩ := hxP
      exact (hP ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩).1
  have hAQ : A \ O i = Q := by
    rw [aoW]
    ext x
    simp only [A,mem_sdiff,mem_iUnion,Subtype.exists,not_exists]
    constructor
    · rintro ⟨⟨hxR,xQ⟩,hxi⟩
      refine ⟨hxR,fun j hj => ?_⟩
      by_cases hji : j = i
      · exact hxi (hji ▸ hj)
      · exact xQ j hji hj
    · rintro ⟨hxR,xQ⟩
      exact ⟨⟨hxR,fun j _ => xQ j⟩,xQ i⟩
  have e0z : ank e f (A \ interior U) :=
    (hAQ.symm ▸ cVd).mER
      (subset_closure.trans (dXF.trans interior_subset))
      (interior_subset.trans (hUi.trans interior_subset)) dge
  exact ⟨Q,B,sB,O,W,a,aoW,hQ,akn,cVd,hO,blM,hW,bkS,hSC,cW,f6b,hBsub,
    hCc,bgj,aXy,fun x hx => hZC (Or.inl hx),dXF,(fun x hx => hZC (Or.inr hx)),
    K,eBL,P,k,q,b,caps,U,WU,σ,hK,aRw,hKO,dHX,hP,hmark,hopen,hk,hkd,bqR,
    adJ,hσ,aBp,hU,c4z,hUsub,hUi,hcap,e0y,dge,e0z⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaUC
    {E X ι : Type*} [Qc E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq ι]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {g : E → X} {S : Set X} {t : Finset E}
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    {B R : Set E} (hB : c8 ((ℝ × ℝ) × ℝ) B R)
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (owner : ∀ f, (D f).Arc → ι)
    (dIy : ∀ f k i, (D f).carrier k ∩ cut i =
      (if owner f ((D f).cap k false) = i then (D f).arc ((D f).cap k false) else ∅) ∪
      (if owner f ((D f).cap k true) = i then (D f).arc ((D f).cap k true) else ∅))
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁)
    (acR : ∀ z : avy D B,
      owner z.1.1 ((D z.1.1).cap z.1.2 false) = i₀ ∨
      owner z.1.1 ((D z.1.1).cap z.1.2 true) = i₀)
    (htop : ∀ z : avy D B,
      owner z.1.1 ((D z.1.1).cap z.1.2 false) = i₁ ∨
      owner z.1.1 ((D z.1.1).cap z.1.2 true) = i₁)
    (hcover : (cut i₀ ∪ cut i₁) ∪
      (⋃ z : avy D B, (D z.1.1).carrier z.1.2) = R)
    (aWG : cut i₀ ∩ (⋃ z : avy D B, (D z.1.1).carrier z.1.2) = rim i₀)
    (kS : ∀ z w : avy D B, z ≠ w →
      ((D z.1.1).carrier z.1.2 ∩ (D w.1.1).carrier w.1.2).Nonempty →
      ∃ b c, (D z.1.1).side z.1.2 b = (D w.1.1).side w.1.2 c ∧
        (D z.1.1).carrier z.1.2 ∩ (D w.1.1).carrier w.1.2 = (D z.1.1).side z.1.2 b)
    (G : ∀ z : avy D B, Square ≃ₜ (D z.1.1).carrier z.1.2)
    (hG : ∀ z, (G z).f8)
    (hGW : ∀ z x, (G z x : E) ∈ (D z.1.1).arc ((D z.1.1).cap z.1.2 false) ↔ (x : ℝ × ℝ).2 = 0)
    (hGZ : ∀ z x, (G z x : E) ∈ (D z.1.1).arc ((D z.1.1).cap z.1.2 true) ↔ (x : ℝ × ℝ).2 = 1)
    (hGL : ∀ z b x, (G z x : E) ∈ (D z.1.1).side z.1.2 b ↔
      (x : ℝ × ℝ).1 = if b then 1 else 0)
    (mMZ : ∀ z b t, (G z (ag3 b t) : E) =
      AffineMap.lineMap (G z (ag3 b 0) : E) (G z (ag3 b 1) : E) (t : ℝ)) :
    ∃ flip : avy D B → Bool,
      (∀ z, owner z.1.1 ((D z.1.1).cap z.1.2 (flip z)) = i₀ ∧
        owner z.1.1 ((D z.1.1).cap z.1.2 (!(flip z))) = i₁) ∧
      ∃ H : (cut i₀ ×ˢ I : Set (E × ℝ)) ≃ₜ B, H.f8 ∧
        (∀ (x : E) (hx : x ∈ cut i₀), (H ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x) ∧
        (∀ x, (H x : E) ∈ cut i₀ ↔ (x : E × ℝ).2 = 0) ∧
        (∀ x, (H x : E) ∈ cut i₁ ↔ (x : E × ℝ).2 = 1) ∧
        (∀ z x, (H x : E) ∈ (D z.1.1).carrier z.1.2 ↔
          (x : E × ℝ).1 ∈ (D z.1.1).arc ((D z.1.1).cap z.1.2 (flip z))) ∧
        ∀ (z : avy D B) (u t : I),
          (H.symm ⟨G z ⟨(u,afQ (flip z) t),u.property,(afQ (flip z) t).property⟩,
            z.2 (G z _).property⟩ : E × ℝ) =
            ((G z ⟨(u,afQ (flip z) 0),u.property,(afQ (flip z) 0).property⟩ : E),(t : ℝ)) := by
  classical
  let := K.bwK hK 3
  let M (z : avy D B) := (D z.1.1).carrier z.1.2
  let flip (z : avy D B) :=
    if owner z.1.1 ((D z.1.1).cap z.1.2 false) = i₀ then false else true
  have hf (z : avy D B) :
      owner z.1.1 ((D z.1.1).cap z.1.2 (flip z)) = i₀ ∧
      owner z.1.1 ((D z.1.1).cap z.1.2 (!(flip z))) = i₁ := by
    dsimp only [flip]
    split_ifs with h
    · refine ⟨h,?_⟩
      exact (htop z).resolve_left (fun h' => hne (h.symm.trans h'))
    · have h' := (acR z).resolve_left h
      exact ⟨h',(htop z).resolve_right (fun hh => hne (h'.symm.trans hh))⟩
  let W (z : avy D B) := (D z.1.1).arc ((D z.1.1).cap z.1.2 (flip z))
  let Z (z : avy D B) := (D z.1.1).arc ((D z.1.1).cap z.1.2 (!(flip z)))
  let L (z : avy D B) (b : Bool) := (D z.1.1).side z.1.2 b
  choose corner aij hL aPM mM0 using fun z : avy D B =>
    (D z.1.1).mMX z.1.2
  let p (z : avy D B) (b : Bool) := corner z b (flip z)
  let q (z : avy D B) (b : Bool) := corner z b (!(flip z))
  have hM0 (z : avy D B) : M z ∩ cut i₀ = W z := by
    have h := dIy z.1.1 z.1.2 i₀
    have hb := hf z
    cases he : flip z <;> simp only [he,Bool.not_false,Bool.not_true] at hb ⊢
    · simpa [hb.1,hb.2,Ne.symm hne,W,he,M] using h
    · simpa [hb.1,hb.2,Ne.symm hne,W,he,M] using h
  have hM1 (z : avy D B) : M z ∩ cut i₁ = Z z := by
    have h := dIy z.1.1 z.1.2 i₁
    have hb := hf z
    cases he : flip z <;> simp only [he,Bool.not_false,Bool.not_true] at hb ⊢
    · simpa [hb.1,hb.2,hne,Z,he,M] using h
    · simpa [hb.1,hb.2,hne,Z,he,M] using h
  have hWL (z : avy D B) (b : Bool) : W z ∩ L z b = {p z b} :=
    mM0 z (flip z) b
  have hZL (z : avy D B) (b : Bool) : Z z ∩ L z b = {q z b} :=
    mM0 z (!(flip z)) b
  have hAL (z : avy D B) (b : Bool) : cut i₀ ∩ L z b = {p z b} := by
    rw [←hWL,←hM0]
    ext x
    constructor
    · intro hx
      exact ⟨⟨(D z.1.1).cVD z.1.2 b hx.2,hx.1⟩,hx.2⟩
    · exact fun hx => ⟨hx.1.2,hx.2⟩
  have hBL (z : avy D B) (b : Bool) : cut i₁ ∩ L z b = {q z b} := by
    rw [←hZL,←hM1]
    ext x
    constructor
    · intro hx
      exact ⟨⟨(D z.1.1).cVD z.1.2 b hx.2,hx.1⟩,hx.2⟩
    · exact fun hx => ⟨hx.1.2,hx.2⟩
  have kgn (z : avy D B) (b a : Bool) :
      (G z (ag3 b (if a then 1 else 0)) : E) = corner z b a := by
    apply (mM0 z a b).subset
    constructor
    · cases a
      · exact (hGW z _).mpr rfl
      · exact (hGZ z _).mpr rfl
    · exact (hGL z b _).mpr rfl
  have kf6 (z : avy D B) (b : Bool) (t : I) :
      (G z (ag3 b t) : E) = AffineMap.lineMap (corner z b false) (corner z b true) (t : ℝ) := by
    rw [mMZ,show (G z (ag3 b 0) : E) = corner z b false from kgn z b false,
      show (G z (ag3 b 1) : E) = corner z b true from kgn z b true]
  let C (z : avy D B) := (e1W (flip z)).trans (G z)
  have hC (z : avy D B) : (C z).f8 :=
    (aaUz _).trans (hG z)
  have hCW (z : avy D B) (x : Square) :
      (C z x : E) ∈ W z ↔ (x : ℝ × ℝ).2 = 0 := by
    cases he : flip z
    · simpa only [C,W,he,Homeomorph.trans_apply,qX7] using hGW z x
    · have h := hGZ z (e1W true x)
      change (C z x : E) ∈ W z ↔ _
      change (G z (e1W (flip z) x) : E) ∈
        (D z.1.1).arc ((D z.1.1).cap z.1.2 (flip z)) ↔ _
      rw [he]
      exact h.trans (by
        change 1-(x : ℝ × ℝ).2 = 1 ↔ (x : ℝ × ℝ).2 = 0
        constructor <;> intro hh <;> linarith)
  have hCZ (z : avy D B) (x : Square) :
      (C z x : E) ∈ Z z ↔ (x : ℝ × ℝ).2 = 1 := by
    cases he : flip z
    · simpa only [C,Z,he,Bool.not_false,Homeomorph.trans_apply,qX7] using hGZ z x
    · have h := hGW z (e1W true x)
      change (G z (e1W (flip z) x) : E) ∈
        (D z.1.1).arc ((D z.1.1).cap z.1.2 (!(flip z))) ↔ _
      rw [he]
      exact h.trans (by
        change 1-(x : ℝ × ℝ).2 = 0 ↔ (x : ℝ × ℝ).2 = 1
        constructor <;> intro hh <;> linarith)
  have iDh (z : avy D B) (b : Bool) (t : I) :
      (C z (ag3 b t) : E) = AffineMap.lineMap (p z b) (q z b) (t : ℝ) := by
    change (G z (ag3 b (afQ (flip z) t)) : E) = _
    rw [kf6]
    cases he : flip z
    · simp only [p,q,he,Bool.not_false,aaUx]
    · change AffineMap.lineMap (corner z b false) (corner z b true) (1-(t : ℝ)) =
        AffineMap.lineMap (p z b) (q z b) (t : ℝ)
      simpa only [p,q,he,Bool.not_true] using
        AffineMap.lineMap_apply_one_sub (corner z b false) (corner z b true) (t : ℝ)
  have ahG (z : avy D B) (b : Bool) :
      L z b = segment ℝ (p z b) (q z b) := by
    cases he : flip z <;> simpa only [p,q,he,Bool.not_false,Bool.not_true,segment_symm] using
      (D z.1.1).qYc z.1.2 b (hL z b)
  have hpq (z : avy D B) (b : Bool) : p z b ≠ q z b := by
    cases he : flip z
    · simpa only [p,q,he,Bool.not_false] using aij z b
    · simpa only [p,q,he,Bool.not_true] using (aij z b).symm
  obtain ⟨J,hJ,bCu,hJM,kgk,fuo,oA⟩ := aaUE
    M W Z L p q (cut i₀) (cut i₁) ahG hpq hAL hBL
    (fun z => (hM0 z).symm.subset.trans inter_subset_left)
    (fun z => (hM1 z).symm.subset.trans inter_subset_left)
    C hC hCW hCZ iDh kS
  have iQa : cut i₀ ∩ (⋃ z, M z) = ⋃ z, W z := by
    rw [inter_iUnion]
    congr 1
    funext z
    exact (inter_comm _ _).trans (hM0 z)
  have aaUG : cut i₁ ∩ (⋃ z, M z) = ⋃ z, Z z := by
    rw [inter_iUnion]
    congr 1
    funext z
    exact (inter_comm _ _).trans (hM1 z)
  have hBase : c8 (ℝ × ℝ) (cut i₀) (⋃ z, W z) :=
    (aWG.symm.trans iQa) ▸ j8 i₀
  obtain ⟨H,hH,a92,eg4,aaUH,aaUI,hHT⟩ := aaT4
    hB hBase hcover (hdis hne) iQa aaUG J hJ bCu kgk fuo
  refine ⟨flip,hf,H,hH,a92,aaUH,aaUI,?_,?_⟩
  · intro z x
    constructor
    · intro hx
      have hxq := (hHT x).mp (mem_iUnion.mpr ⟨z,hx⟩)
      let y : ((⋃ z, W z) ×ˢ I : Set (E × ℝ)) := ⟨x,hxq,x.2.2⟩
      exact (hJM z y).mp ((eg4 y) ▸ hx)
    · intro hx
      let y : ((⋃ z, W z) ×ˢ I : Set (E × ℝ)) := ⟨x,mem_iUnion.mpr ⟨z,hx⟩,x.2.2⟩
      exact (eg4 y).symm ▸ (hJM z y).mpr hx
  · intro z u t
    let y : ((⋃ z, W z) ×ˢ I : Set (E × ℝ)) :=
      ⟨((C z ⟨(u,0),u.property,le_rfl,zero_le_one⟩ : E),t),
        mem_iUnion.mpr ⟨z,(hCW z _).mpr rfl⟩,t.property⟩
    have he : H ⟨y,hBase.1 y.property.1,y.property.2⟩ =
        ⟨C z ⟨(u,t),u.property,t.property⟩,z.2 (C z _).property⟩ :=
      Subtype.ext ((eg4 y).trans (oA z u t))
    have hh := congrArg (fun x : B => (H.symm x : E × ℝ)) he
    have hzero : e1W (flip z) ⟨(u,0),u.property,le_rfl,zero_le_one⟩ =
        ⟨(u,afQ (flip z) 0),u.property,(afQ (flip z) 0).property⟩ := rfl
    simpa only [H.symm_apply_apply,y,C,Homeomorph.trans_apply,aaUA,hzero] using hh.symm
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
theorem j3.e42
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) (hR : IsCompact R) {x : X} (hx : x ∈ R) :
    frontier (_root_.connectedComponentIn R x) =
      _root_.connectedComponentIn R x ∩ frontier R := by
  let : LocallyPathConnectedSpace R := he.locallyPathConnectedSpace
  have hclosed := (Set.bnk hR hx).isClosed
  obtain ⟨U, hU, hPU⟩ := Set.b2Z
    (connectedComponentIn_subset R x) (Set.bNc hx)
  exact Set.b20 he.closed hclosed hU hPU
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab3e
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {base phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (cWZ : base.HomotopyRel phi B0)
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : a ∈ Ioo (p / 4) (p / 3))
    (hb : b ∈ Ioo (2 * p / 3) (3 * p / 4))
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    (hinj : ∀ x : frontier (rG phi ⁻¹' AddCircle.nV p a b),
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion _) x))
    {a7o a7p : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    (cL9 : ∀ i, ¬ Nonempty (oG e (lower.components i)))
    (c51 : ∀ i, ¬ Nonempty (oG e (upper.components i)))
    (b8c : ∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x))
    (b8d : ∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))
    (hmin : ∀ m, dKf e d base m →
      lower.count + upper.count ≤ m)
    (complementary side : Bool)
    {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hK : IsCompact K) (c : E × ℝ → X0)
    {r : ℝ} (hr : 0 < r)
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hopen : IsOpen (c '' (K ×ˢ Ioo (-r) r))) :
    let l := if complementary then b else a
    let u := if complementary then a + p else b
    let R := rG phi ⁻¹' AddCircle.nV p l u
    let S := rG phi ⁻¹' {((if side then u else l : ℝ) : C0)}
    c '' (K ×ˢ ({0} : Set ℝ)) = S →
    (∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2) →
    (∀ z ∈ K ×ˢ Icc (-r) 0, rG phi (c z) =
      ((if side then u - z.2 else l + z.2 : ℝ) : C0)) →
    ∀ x ∈ R, ∃ y ∈ frontier (connectedComponentIn R x),
      rG phi y = ((if side then l else u : ℝ) : C0) ∧
      ∀ z ∈ frontier R, z ∈ S → y ∉ connectedComponentIn (frontier R) z := by
  intro l u R S hzero kH zW x hx
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let Q := afz.trans ahg
  let : T2Space X0 := Q.isEmbedding.t2Space
  let : CompactSpace X0 := Q.symm.compactSpace
  have hnot := ab3r
    hI hd jw cWZ F ha hb he cW hinj lower upper cL9 c51 b8c b8d
    hmin complementary side hK c hr hi hopen hzero kH zW x hx
  simp only [Set.subset_def, not_forall] at hnot
  obtain ⟨y, hy, hyS⟩ := hnot
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  have hcomp := ejM p (rG phi)
    ha0 hab hbp cW
  have heR : j3 e R := by
    cases complementary
    · exact he
    · simpa only [R, l, u, ↓reduceIte, hcomp] using he.compl_interior.1
  have bex : frontier R = rG phi ⁻¹' {(a : C0), (b : C0)} := by
    cases complementary
    · exact cW
    · simpa only [R, l, u, ↓reduceIte, hcomp] using he.compl_interior.2.trans cW
  have hyF : y ∈ frontier R :=
    ((heR.e42 heR.closed.isCompact hx).subset hy).2
  have kpr : rG phi y = (a : C0) ∨
      rG phi y = (b : C0) := by
    simpa only [bex, mem_preimage, mem_insert_iff, mem_singleton_iff] using hyF
  refine ⟨y, hy, ?_, ?_⟩
  · change rG phi y ≠ ((if side then u else l : ℝ) : C0) at hyS
    cases complementary <;> cases side <;>
      simp only [l, u, Bool.false_eq_true, ↓reduceIte, AddCircle.coe_add_period] at hyS ⊢ <;>
      tauto
  · intro z hz hzS hyC
    have heq := isPreconnected_connectedComponentIn.constant_of_mapsTo
      (Set.toFinite ({(a : C0), (b : C0)} : Set C0)).isDiscrete
      (rG phi).continuous.continuousOn
      (show MapsTo (rG phi) (connectedComponentIn (frontier R) z)
          {(a : C0), (b : C0)} from fun w hw => by
        have hwF := connectedComponentIn_subset (frontier R) z hw
        rwa [bex] at hwF)
      hyC (mem_connectedComponentIn hz)
    apply hyS
    change rG phi y = _
    exact heq.trans hzS
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
private theorem rnR
    {Y : Type*} [Qb Y] {S : Set Y} (A : Ann ≃ₜ S) :
    IsPreconnected S ∧ ∀ x : S, Nontrivial (FundamentalGroup S x) := by
  obtain ⟨E, _⟩ := cEp
    (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : 4 * (1 : ℝ) < 8)
  let Q := AddCircle (4 * (8 : ℝ))
  let I := Icc (-1 : ℝ) 1
  let G : (Q × I) ≃ₜ S := E.trans A
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let : ConnectedSpace I := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
  let : ConnectedSpace S := G.connectedSpace_iff.mp inferInstance
  refine ⟨isConnected_iff_connectedSpace.mpr inferInstance |>.isPreconnected, ?_⟩
  intro x
  let z := G.symm x
  let : Nontrivial (FundamentalGroup Q z.1) :=
    (gcR (4 * (8 : ℝ)) (by norm_num) z.1).symm.injective.nontrivial
  let : Nontrivial (FundamentalGroup (Q × I) z) :=
    (FundamentalGroup.rnS z.2 z.1).nontrivial
  have h : Nontrivial (FundamentalGroup S (G z)) :=
    (FundamentalGroup.dgG G.toHomotopyEquiv z).1.nontrivial
  simpa only [z, G.apply_symm_apply] using h
private theorem rnT
    {α : Type*} {e : α → Qa X V3}
    {phi : C(H, H)} (hI : alo e R) {u v : ℝ}
    (he : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) =
      (wQ phi u v ∩ frontier R) ∪
        (v7 phi (u : C) ∪ v7 phi (v : C)))
    (A : Ann ≃ₜ v7 phi (u : C))
    (B : Ann ≃ₜ v7 phi (v : C))
    (hA : ∀ x : v7 phi (u : C), Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi (u : C), X)) x))
    (hB : ∀ x : v7 phi (v : C), Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi (v : C), X)) x)) :
    alo e (wQ phi u v) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let M : Bool → Set X := fun b => if b then v7 phi (v : C)
    else v7 phi (u : C)
  have a3u (b : Bool) : M b ⊆ frontier (wQ phi u v) := by
    intro x hx
    rw [cW]
    cases b
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  obtain ⟨abVF, m8g⟩ := rnR A
  obtain ⟨abVG, m8h⟩ := rnR B
  apply hI.rnU he (a7n phi u v) M a3u
  · intro x hx aga
    rw [cW] at hx
    rcases hx with ajL | hxa | hxb
    · exact (ajL.2.2 aga).elim
    · exact ⟨false, hxa⟩
    · exact ⟨true, hxb⟩
  · intro b
    cases b
    · exact abVF
    · exact abVG
  · intro b x
    have hinj : Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(M b, X)) x) := by
      cases b
      · exact hA x
      · exact hB x
    refine ⟨?_, ?_⟩
    · cases b
      · exact m8g x
      · exact m8h x
    · let hMR := (a3u b).trans (he.closed.frontier_subset.trans
        (a7n phi u v))
      have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(M b, X)) =
          (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X)).comp
            (ContinuousMap.inclusion hMR) := rfl
      rw [heq, FundamentalGroup.map_comp] at hinj
      exact Function.Injective.of_comp hinj
theorem cxi.abVH
    {α : Type*} {e : α → Qa X V3}
    {phi : C(H, H)} {a b : ℝ} (ad5 : cxi e phi a b)
    (hI : alo e R)
    (A : Ann ≃ₜ v7 phi (a : C))
    (B : Ann ≃ₜ v7 phi (b : C)) :
    ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
      alo e (wQ phi uv.1 uv.2) := by
  have p8 : ((a + p : ℝ) : C) = (a : C) := by simp
  intro uv huv
  rcases huv with huv | huv
  · subst uv
    exact rnT hI
      (ad5.domains _ (Or.inl rfl)) (ad5.frontiers _ (Or.inl rfl)) A B
      (ad5.eEm a (Or.inl rfl)) (ad5.eEm b (Or.inr rfl))
  · have huv' : uv = (b, a + p) := huv
    subst uv
    apply rnT hI
      (ad5.domains _ (Or.inr rfl)) (ad5.frontiers _ (Or.inr rfl)) B
      (p8.symm ▸ A) (ad5.eEm b (Or.inr rfl))
    exact p8.symm ▸ ad5.eEm a (Or.inl rfl)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry amA
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem cxi.abVE
    {α : Type*} {e : α → Qa X V3}
    {phi : C(H, H)} {a b : ℝ} (geometry : cxi e phi a b)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    (ha : 0 < a) (hab : a < b) (hb : b < p) :
    ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
      ∀ x : wQ phi uv.1 uv.2,
        Function.Injective (FundamentalGroup.map
          (ContinuousMap.inclusion (a7n phi uv.1 uv.2)) x) := by
  let : TopologicalSpace.MetrizableSpace ((Fin 2 → ℝ) ⧸ (L).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let A := v7 phi (a : C)
  let B' := v7 phi (b : C)
  let N := wQ phi a b
  let M := wQ phi b (a + p)
  have hA : IsClosed A := (b3K phi (a : C)).isClosed
  have hB : IsClosed B' := (b3K phi (b : C)).isClosed
  have hdis : Disjoint A B' := m73 phi ha hab hb
  have dTT (uv : ℝ × ℝ) (huv : uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ))) :
      ∃ hSN : A ∪ B' ⊆ wQ phi uv.1 uv.2,
        (∀ x : ↥(A ∪ B'),
          ∃ c : Qa (↥(A ∪ B') × Ico (0 : ℝ) 1)
              (wQ phi uv.1 uv.2),
            aeM x ∈ c.source ∧ ∀ y, aeM y ∈ c.source →
              c (aeM y) = Set.inclusion hSN y) ∧
        ∀ x : ↥(A ∪ B'), Function.Injective
          (FundamentalGroup.map (ContinuousMap.inclusion hSN) x) := by
    let he := geometry.domains uv huv
    have rP : v7 phi (uv.1 : C) ∪ v7 phi (uv.2 : C) = A ∪ B' := by
      rcases huv with rfl | rfl
      · rfl
      · simp only [AddCircle.coe_add_period, A, B', union_comm]
    have hf : frontier (wQ phi uv.1 uv.2) =
        (wQ phi uv.1 uv.2 ∩ frontier R) ∪ (A ∪ B') := by
      rw [geometry.frontiers uv huv, rP]
    obtain ⟨hSN, hc⟩ := m72 he
      (he.closed.inter isClosed_frontier) hA hB hf hdis (by
        intro P hP x hx
        obtain ⟨s, hs, rfl⟩ : ∃ s ∈ ({uv.1, uv.2} : Set ℝ), P = v7 phi (s : C) := by
          rcases huv with rfl | rfl
          · rcases hP with rfl | rfl
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨b, Or.inr rfl, rfl⟩
          · rcases hP with rfl | rfl
            · exact ⟨a + p, Or.inr rfl, by simp only [AddCircle.coe_add_period, A]⟩
            · exact ⟨b, Or.inl rfl, rfl⟩
        obtain ⟨ell, lambda, w, z, G, hw, hz, hlz, hxG, _, _, hGN, _, hGP⟩ :=
          geometry.corners uv huv s hs x ⟨hx.1, hx.2.2⟩
        exact ⟨G, ell, lambda, w, z, hw, hz, hlz, hxG, hGN, hGP⟩)
    refine ⟨hSN, hc, ?_⟩
    apply FundamentalGroup.ko4 hA hB hdis rfl hSN
    · intro hAN x
      have hi := geometry.eEm a (Or.inl rfl) x
      have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) =
          (⟨Subtype.val, continuous_subtype_val⟩ : C(wQ phi uv.1 uv.2, X)).comp
            (ContinuousMap.inclusion hAN) := rfl
      rw [heq, FundamentalGroup.map_comp] at hi
      exact Function.Injective.of_comp hi
    · intro hBN x
      have hi := geometry.eEm b (Or.inr rfl) x
      have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(B', X)) =
          (⟨Subtype.val, continuous_subtype_val⟩ : C(wQ phi uv.1 uv.2, X)).comp
            (ContinuousMap.inclusion hBN) := rfl
      rw [heq, FundamentalGroup.map_comp] at hi
      exact Function.Injective.of_comp hi
  obtain ⟨hcover, nZ⟩ := ko3 phi ha hab hb
  obtain ⟨hSN, hcN, hpN⟩ := dTT (a, b) (Or.inl rfl)
  obtain ⟨hSM, hcM, hpM⟩ := dTT (b, a + p) (Or.inr rfl)
  have cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧ ∀ y, aeM y ∈ c.source →
          c (aeM y) = Set.inclusion inter_subset_left y := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hcN
  have cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧ ∀ y, aeM y ∈ c.source →
          c (aeM y) = Set.inclusion inter_subset_right y := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hcM
  have dvg : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hpN
  have d0a : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x) := by
    generalize_proofs hNM
    revert hNM
    rw [nZ]
    intro _
    exact hpM
  have hne : (N ∩ M).Nonempty := by
    rw [nZ]
    exact (ko5 phi (a : C) F0).mono subset_union_left
  obtain ⟨hN, hM⟩ := m77
    (bRh phi a b) (bRh phi b (a + p))
    (a7n phi a b) (a7n phi b (a + p))
    hcover hne cE8 cWQ dvg d0a
  intro uv huv
  rcases huv with rfl | rfl
  · exact hN
  · exact hM
theorem cxi.rnP
    {α : Type*} {e : α → Qa X V3}
    {phi : C(H, H)} {a b : ℝ} (geometry : cxi e phi a b)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    (ha : 0 < a) (hab : a < b) (hb : b < p) :
    ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
      ∀ x : wQ phi uv.1 uv.2,
        Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(wQ phi uv.1 uv.2, X)) x) := by
  intro uv huv x
  have h := (rnQ
    (ContinuousMap.inclusion (a7n phi uv.1 uv.2) x)).comp
      (geometry.abVE F0 ha hab hb uv huv x)
  have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(wQ phi uv.1 uv.2, X)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X)).comp
        (ContinuousMap.inclusion (a7n phi uv.1 uv.2)) := rfl
  rw [heq, FundamentalGroup.map_comp]
  exact h
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY.acr
theorem m8V
    {X : Type*} [Qb X] {P K : Set X} {n : ℕ}
    (T : Fin n → Set X) (hcover : (⋃ i, T i) = P)
    (hT : ∀ i, IsConnected (T i)) (hK : IsClosed K)
    (cW : Disjoint P (frontier K)) (nZ : (P ∩ K).Nonempty) :
    ∃ (m : ℕ) (U : Fin m → Set X),
      m < n ∧ (⋃ i, U i) = P \ K ∧ (∀ i, IsConnected (U i)) := by
  classical
  let remaining := {i : Fin n // Disjoint (T i) K}
  let equiv : Fin (Fintype.card remaining) ≃ remaining := (Fintype.equivFin remaining).symm
  let U (i : Fin (Fintype.card remaining)) := T (equiv i).val
  have hsub (i : Fin n) : T i ⊆ P :=
    fun x hx => hcover.subset (mem_iUnion.mpr ⟨i, hx⟩)
  have hstrict : Fintype.card remaining < n := by
    obtain ⟨x, hxP, hxK⟩ := nZ
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm.subset hxP)
    have hnot : ¬ Disjoint (T i) K := fun h => disjoint_left.mp h hxi hxK
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_lt (p := fun i : Fin n => Disjoint (T i) K) hnot
  refine ⟨Fintype.card remaining, U, hstrict, ?_, fun i => hT (equiv i).val⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact ⟨hsub (equiv i).val hxi, fun hxK => disjoint_left.mp (equiv i).property hxi hxK⟩
  · rintro x ⟨hxP, hxK⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm.subset hxP)
    have hi : Disjoint (T i) K := by
      rcases Poincare.Topology.dXM
          (hT i).isPreconnected hK (cW.mono_left (hsub i)) with hin | hout
      · exact (hxK (interior_subset (hin hxi))).elim
      · exact hout
    refine mem_iUnion.mpr ⟨equiv.symm ⟨i, hi⟩, ?_⟩
    change x ∈ T ((equiv (equiv.symm ⟨i, hi⟩)).val)
    rw [equiv.apply_symm_apply]
    exact hxi
theorem abX6
    {X : Type*} [Qb X] {P Q : Set X} {n m : ℕ}
    (T : Fin n → Set X) (U : Fin m → Set X)
    (bdn : (⋃ i, T i) = P) (hUcover : (⋃ i, U i) = Q)
    (hT : ∀ i, IsConnected (T i)) (hU : ∀ i, IsConnected (U i)) :
    ∃ V : Fin (n + m) → Set X, (⋃ i, V i) = P ∪ Q ∧ ∀ i, IsConnected (V i) := by
  let equiv : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  let V : Fin (n + m) → Set X := fun i => Sum.elim T U (equiv i)
  refine ⟨V, ?_, ?_⟩
  · change (⋃ i, (Sum.elim T U) (equiv i)) = P ∪ Q
    rw [equiv.surjective.iUnion_comp, iUnion_sumElim, bdn, hUcover]
  · intro i
    rcases h : equiv i with j | j
    · simpa only [V, h, Sum.elim_inl] using hT j
    · simpa only [V, h, Sum.elim_inr] using hU j
theorem abX7
    {E F X : Type*} [Qc E] [NormedSpace ℝ E]
    [Qc F] [NormedSpace ℝ F] [Qb X] [T2Space X]
    (K : Geometry.SimplicialComplex ℝ E) (J : Geometry.SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hJ : J.faces.Finite) {P Q : Set X}
    (HP : K.space ≃ₜ P) (HQ : J.space ≃ₜ Q)
    (f : X → E) (g : X → F) (hf : Continuous f) (hg : Continuous g)
    (hHP : ∀ x : P, (HP.symm x : E) = f x)
    (hHQ : ∀ x : Q, (HQ.symm x : F) = g x) :
    ∃ (n : ℕ) (T : Fin n → Set X), (⋃ i, T i) = P ∪ Q ∧
      ∀ i, IsConnected (T i) := by
  obtain ⟨n, T, hcover, _, hT⟩ :=
    m8W K hK HP f hf hHP
  obtain ⟨m, U, asK, _, hU⟩ :=
    m8W J hJ HQ g hg hHQ
  obtain ⟨V, hV, aNL⟩ := abX6 T U hcover asK
    (fun i => (hT i).2.1) (fun i => (hU i).2.1)
  exact ⟨n + m, V, hV, aNL⟩
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem cxi.abX3
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3} {phi : C(H, H)} {a b : ℝ}
    (G : cxi e phi a b)
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    (ha : 0 < a) (hab : a < b) (hb : b < p) :
    ∃ (n : ℕ) (T : Fin n → Set X),
      (⋃ i, T i) = v7 phi (a : C) ∪ v7 phi (b : C) ∧
      ∀ i, IsConnected (T i) := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  have he := G.domains (a, b) (Or.inl rfl)
  have cW := G.frontiers (a, b) (Or.inl rfl)
  have hAB := m73 phi ha hab hb
  obtain ⟨s, f, K, _, HP, _, hf, _, _, hK, _, _, _, _, hHP, _⟩ :=
    gXT e d phi jw F0 he cW hAB
      (G.corners (a, b) (Or.inl rfl) a (Or.inl rfl))
  have arA : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier (p7 (Fin 1) (Fin 2) L)) ∪
        (v7 phi (b : C) ∪ v7 phi (a : C)) := by
    rw [cW, union_comm (v7 phi (a : C)) (v7 phi (b : C))]
  obtain ⟨t, g, J, _, HQ, _, hg, _, _, hJ, _, _, _, _, hHQ, _⟩ :=
    gXT e d phi jw F0 he arA hAB.symm
      (G.corners (a, b) (Or.inl rfl) b (Or.inr rfl))
  exact abX7 K J hK hJ HP HQ f g hf hg hHP hHQ
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Q" => aKy
local notation "E" => aoO (Fin 1) (Fin 2) L
theorem cxi.abX5
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (hI : alo e R)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (geometry : cxi e phi a b)
    {theta : ℝ} (lX : theta ∈ ({a, b} : Set ℝ))
    {S : Set X} (hSne : S.Nonempty) (hS : S ⊆ v7 phi (theta : C))
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi (theta : C)) x = S)
    (lW : Disjoint S (frontier R)) :
    ∃ (psi : C(H, H)) (K : Set X) (T : phi.HomotopyRel psi B)
      (_F : (ContinuousMap.id H).HomotopyRel psi B),
      IsCompact K ∧ K ⊆ interior R ∧ S ⊆ interior K ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      cxi e psi a b ∧
      (∀ (t : unitInterval) (x : H), ((E).symm x : X) ∉ interior K → T (t, x) = phi x) ∧
      (∀ (t : unitInterval) (x : H), (Q (T (t, x))).1 = (Q (phi x)).1) ∧
      (∀ x : H, ((E).symm x : X) ∉ K → psi x = phi x) ∧
      psi ⁻¹' B = phi ⁻¹' B ∧ Disjoint S (v7 psi (theta : C)) ∧
      (∀ s ∈ ({a, b} : Set ℝ),
        v7 psi (s : C) = v7 phi (s : C) \ K) ∧
      v7 psi (a : C) ∪ v7 psi (b : C) =
        (v7 phi (a : C) ∪ v7 phi (b : C)) \ K ∧
      Disjoint (v7 phi (a : C) ∪ v7 phi (b : C)) (frontier K) := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  have arA : frontier (wQ phi b (a + p)) =
      (wQ phi b (a + p) ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)) := by
    simpa only [AddCircle.coe_add_period, union_comm (v7 phi (b : C))] using
      geometry.frontiers (b, a + p) (Or.inr rfl)
  obtain ⟨psi, K, T, hK, hKR, hSK, aad, ⟨F⟩, nT, jU, hB, a3i,
      aQt, he, hf, he', hf', aCa⟩ :=
    abXC e d hd phi jw hI F0 ha hab hb
      (geometry.domains (a, b) (Or.inl rfl))
      (geometry.domains (b, a + p) (Or.inr rfl))
      (geometry.frontiers (a, b) (Or.inl rfl)) arA
      geometry.eEm geometry.corners lX hSne hS xO lW
  have abYa : cxi e psi a b := {
    domains := by
      intro uv huv
      rcases huv with rfl | rfl
      · exact he
      · exact he'
    frontiers := by
      intro uv huv
      rcases huv with rfl | rfl
      · exact hf
      · simpa only [AddCircle.coe_add_period, union_comm (v7 psi (b : C))]
          using hf'
    corners := aCa
    eEm := fun s hs => (aQt s hs).2 }
  have ao4 (x : H) (hx : ((E).symm x : X) ∉ interior K) : psi x = phi x :=
    (T.apply_one x).symm.trans (nT 1 x hx)
  have roX (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
      Disjoint (v7 phi (s : C)) (frontier K) := by
    apply disjoint_left.mpr
    intro x hx hxK
    have kmF :=
      (kpm phi psi ao4 (s : C) x hxK.2).mpr hx
    rw [(aQt s hs).1] at kmF
    exact kmF.2 (hK.isClosed.frontier_subset hxK)
  refine ⟨psi, K, T, F, hK, hKR, hSK, aad, abYa, nT, jU,
    (fun x hx => ao4 x (fun hi => hx (interior_subset hi))),
    hB, a3i, (fun s hs => (aQt s hs).1), ?_, ?_⟩
  · rw [(aQt a (Or.inl rfl)).1, (aQt b (Or.inr rfl)).1, union_sdiff_distrib]
  · exact disjoint_union_left.mpr
      ⟨roX a (Or.inl rfl), roX b (Or.inr rfl)⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
theorem cxi.abX8
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (geometry : cxi e phi a b)
    (m8X : ∀ theta ∈ ({a, b} : Set ℝ), ∀ S : Set X,
      S.Nonempty → S ⊆ v7 phi (theta : C) →
      (∀ x ∈ S, connectedComponentIn (v7 phi (theta : C)) x = S) →
      Disjoint S (frontier R) → False) :
    ∀ theta ∈ ({a, b} : Set ℝ),
      ∃ (A : Ann ≃ₜ v7 phi (theta : C)) (q : ℝ × ℝ → X),
        e5 e q Ann ∧ (∀ x : Ann, (A x : X) = q x) ∧
        ∀ side z, (A (dO.ab3 side z) : X) =
          (aU9 phi (theta : C) F0 (aQb side)
            (beK side)
            (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
              (by norm_num) (by norm_num) z) : X) := by
  intro theta lX
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := ⟨(ha.trans hab).le, by linarith⟩
  have hdis : Disjoint (v7 phi (a : C)) (v7 phi (b : C)) := by
    rw [bpG, bpG]
    apply disjoint_left.mpr
    intro x hx hy
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp (hx.2.symm.trans hy.2))
  obtain ⟨other, cW, gXS⟩ : ∃ other : C,
      frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
        (v7 phi (theta : C) ∪ v7 phi other) ∧
      Disjoint (v7 phi (theta : C)) (v7 phi other) := by
    rcases lX with ht | ht
    · change theta = a at ht
      rw [ht]
      exact ⟨(b : C), geometry.frontiers (a, b) (Or.inl rfl), hdis⟩
    · change theta = b at ht
      rw [ht]
      exact ⟨(a : C), by simpa only [union_comm] using
        geometry.frontiers (a, b) (Or.inl rfl), hdis.symm⟩
  obtain ⟨S, A, q, n, T, hS, _, hq, hA, hmark, hcover, _, _, hT⟩ :=
    abX9 e d hd phi jw F0
      (geometry.domains (a, b) (Or.inl rfl)) cW gXS
      (geometry.corners (a, b) (Or.inl rfl) theta lX)
      (geometry.eEm theta lX)
  have oL : S = v7 phi (theta : C) := by
    apply Subset.antisymm hS
    intro x hx
    rcases hcover.symm.subset hx with hxS | hxT
    · exact hxS
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxT
      obtain ⟨_, hconn, hsub, xO, lW, _⟩ := hT i
      exact (m8X theta lX (T i) hconn.nonempty hsub xO lW).elim
  exact ⟨A.trans (Homeomorph.setCongr oL), q, hq, hA, hmark⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Src" => aef.source
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem af0.acve
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R W : Set X} (F : Bool → Set X)
    {f g : P2 → X}
    (U : af0 e R W Ann Ann
      (Ann ∩ g ⁻¹' (f '' Ann)) (Ann ∩ f ⁻¹' (g '' Ann)) g f)
    (hF : ∀ b, F b ⊆ frontier R) (hdis : Disjoint (F false) (F true))
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F false ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1)
    (cFj : MapsTo g (Ann ∩ Last) (F true))
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {p})
    (hlast : (((f '' Ann) ∩ (g '' Ann)) ∩ F true).Nonempty) :
    ∃ V : af0 e R W Ann Ann
        (Ann ∩ g ⁻¹' (f '' Ann)) (Ann ∩ f ⁻¹' (g '' Ann)) g f,
      V.map ((0, 0), 0) = p ∧ V.map ((0, 0), 1) ∈ F true ∧
      (∀ t ∈ Icc (0 : ℝ) 1, V.map ((0, 0), t) ∈ F false ↔ t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, V.map ((0, 0), t) ∈ F true ↔ t = 1) ∧
      (∀ q ∈ Src, depth 8 (V.first q) = -1 ↔ q.1 = 0) ∧
      (∀ q ∈ Src, depth 8 (V.first q) = 1 ↔ q.1 = 1) ∧
      (∀ q ∈ Src, depth 8 (V.second q) = -1 ↔ q.1 = 0) ∧
      (∀ q ∈ Src, depth 8 (V.second q) = 1 ↔ q.1 = 1) := by
  have hzero : (0, 0) ∈ Src := by norm_num [aef.source]
  have hone : (1, 0) ∈ Src := by norm_num [aef.source]
  have axis (V : af0 e R W Ann Ann
      (Ann ∩ g ⁻¹' (f '' Ann)) (Ann ∩ f ⁻¹' (g '' Ann)) g f)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g (V.first (t, 0)) = V.map ((0, 0), t) ∧
      f (V.second (t, 0)) = V.map ((0, 0), t) := by
    constructor
    · simpa [aIu] using V.cwD (t, 0) ⟨ht, by norm_num⟩
    · simpa [aIu] using V.cEj (t, 0) ⟨ht, by norm_num⟩
  have hu (x : P2) (hx : x ∈ Ann) : g x ∈ F false ∪ F true ↔ g x ∈ frontier R := by
    constructor
    · rintro (h | h)
      · exact hF false h
      · exact hF true h
    · intro h
      rcases (bzm x).mp ((hgp x hx).mp h) with h | h
      · exact Or.inl ((a5U x hx).mpr h)
      · exact Or.inr (cFj ⟨hx, h⟩)
  have cW (q : P2) (hq : q ∈ Src) :
      (g ∘ U.first) q ∈ F false ∪ F true ↔ q.1 = 0 ∨ q.1 = 1 := by
    change g (U.first q) ∈ F false ∪ F true ↔ _
    rw [hu _ (U.ciU hq), U.cwD q hq]
    exact U.brS _ (brU false hq)
  have himage : (g ∘ U.first) '' arm 0 = f '' Ann ∩ g '' Ann := by
    rw [image_comp, U.b3j]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2, x, hx.1, rfl⟩
    · rintro ⟨hz, x, hx, rfl⟩
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
  have fO : (((g ∘ U.first) '' arm 0) ∩ F false).Nonempty := by
    rw [himage, hpoint]
    exact singleton_nonempty p
  have hlast' : (((g ∘ U.first) '' arm 0) ∩ F true).Nonempty := himage.symm ▸ hlast
  obtain ⟨V, hv0, hv1⟩ : ∃ V : af0 e R W Ann Ann
      (Ann ∩ g ⁻¹' (f '' Ann)) (Ann ∩ f ⁻¹' (g '' Ann)) g f,
      g (V.first (0, 0)) ∈ F false ∧ g (V.first (1, 0)) ∈ F true := by
    rcases krF (g ∘ U.first) hdis cW fO hlast' with h | h
    · exact ⟨U, h⟩
    · refine ⟨U.nfJ, ?_, ?_⟩
      · simpa [af0.nfJ, e5o] using h.2
      · simpa [af0.nfJ, e5o] using h.1
  have bQP : Disjoint (frontier br9) (frontier bw7) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hx' := (b8g x).mp hx
    have hy' := (bY9 x).mp hy
    linarith
  have hs {c : P2 → P2} {a : P2 → X} (hc : ContinuousOn c Src) (hcS : MapsTo c Src Ann)
      (hap : ∀ x ∈ Ann, a x ∈ frontier R ↔ x ∈ frontier Ann)
      (ham : ∀ x ∈ Ann, a x ∈ F false ↔ depth 8 x = -1)
      (hcf : ∀ q ∈ Src, a (c q) ∈ frontier R ↔ q.1 = 0 ∨ q.1 = 1)
      (hc0 : a (c (0, 0)) ∈ F false) (hc1 : a (c (1, 0)) ∈ F true) :
      (∀ q ∈ Src, depth 8 (c q) = -1 ↔ q.1 = 0) ∧
      (∀ q ∈ Src, depth 8 (c q) = 1 ↔ q.1 = 1) := by
    have hcf' (q : P2) (hq : q ∈ Src) :
        c q ∈ frontier br9 ∪ frontier bw7 ↔ q.1 = 0 ∨ q.1 = 1 := by
      rw [mem_union, b8g, bY9,
        ← bzm, ← hap _ (hcS hq)]
      exact hcf q hq
    have h0 : c (0, 0) ∈ frontier br9 :=
      (b8g _).mpr ((ham _ (hcS hzero)).mp hc0)
    have h1 : c (1, 0) ∈ frontier bw7 := by
      have hh := (bzm _).mp ((hap _ (hcS hone)).mp (hF true hc1))
      apply (bY9 _).mpr
      exact hh.resolve_left (fun hh ↦ disjoint_left.mp hdis ((ham _ (hcS hone)).mpr hh) hc1)
    have hh := gd0 hc isClosed_frontier isClosed_frontier bQP hcf' h0 h1
    simpa only [b8g, bY9] using hh
  have rA5 (q : P2) (hq : q ∈ Src) : g (V.first q) ∈ frontier R ↔ q.1 = 0 ∨ q.1 = 1 := by
    rw [V.cwD q hq]
    exact V.brS _ (brU false hq)
  have acvP (q : P2) (hq : q ∈ Src) : f (V.second q) ∈ frontier R ↔ q.1 = 0 ∨ q.1 = 1 := by
    rw [V.cEj q hq]
    exact V.brS _ (brU true hq)
  have hs0 := hs V.cVp.continuousOn V.ciU hgp a5U rA5 hv0 hv1
  have hs1 := hs V.cVq.continuousOn V.cEi hfp aZ8 acvP
    ((axis V 0 (by norm_num)).2.trans (axis V 0 (by norm_num)).1.symm ▸ hv0)
    ((axis V 1 (by norm_num)).2.trans (axis V 1 (by norm_num)).1.symm ▸ hv1)
  have hp0 : V.map ((0, 0), 0) = p := by
    have hc : V.first (0, 0) ∈ Ann ∩ g ⁻¹' (f '' Ann) :=
      V.b3j.subset ⟨(0, 0), by norm_num [arm], rfl⟩
    have hh : g (V.first (0, 0)) = p := mem_singleton_iff.mp
      (hpoint.subset ⟨⟨hc.2, V.first (0, 0), hc.1, rfl⟩, hv0⟩)
    exact (axis V 0 (by norm_num)).1.symm.trans hh
  refine ⟨V, hp0, (axis V 1 (by norm_num)).1 ▸ hv1, ?_, ?_, hs0.1, hs0.2, hs1.1, hs1.2⟩
  · intro t ht
    rw [← (axis V t ht).1, a5U _ (V.ciU ⟨ht, by norm_num⟩)]
    exact hs0.1 (t, 0) ⟨ht, by norm_num⟩
  · intro t ht
    rw [← (axis V t ht).1]
    constructor
    · intro hh
      have hh' := (rA5 (t, 0) ⟨ht, by norm_num⟩).mp (hF true hh)
      exact hh'.resolve_left (fun hbad ↦ disjoint_left.mp hdis
        ((a5U _ (V.ciU ⟨ht, by norm_num⟩)).mpr
          ((hs0.1 (t, 0) ⟨ht, by norm_num⟩).mpr hbad)) hh)
    · rintro rfl
      exact hv1
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
noncomputable def bDY (positive : Bool) : P2 →ᴬ[ℝ] P2 :=
  let t := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let u := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  t.prod (if positive then u else -u)
theorem ksy (s : Bool) :
    Function.Involutive (bDY s) := by
  intro p
  cases s <;> simp [bDY]
theorem dIg (s : Bool) (p : P2) :
    bDY s p ∈ source ↔ p ∈ source := by
  cases s <;> simp [bDY, source, Prod.le_def, neg_le,
    and_comm, and_left_comm, and_assoc]
theorem keE (s : Bool) :
    bDY s '' source = source := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact (dIg s p).mpr hp
  · intro p hp
    exact ⟨bDY s p,
      (dIg s p).mpr hp,
      ksy s p⟩
theorem rBj (s b : Bool) (p : P2) :
    bDY s p ∈ aow b ↔
      p ∈ aow (if s then b else !b) := by
  cases s <;> cases b <;>
    simp [bDY, aow, Prod.le_def, neg_le,
      and_comm, and_left_comm, and_assoc]
theorem ftO (s b : Bool) :
    bDY s '' aow b = aow (if s then b else !b) := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    rw [rBj]
    cases s <;> simpa using hp
  · intro p hp
    refine ⟨bDY s p, ?_, ksy s p⟩
    exact (rBj s b p).mpr hp
theorem keH (s : Bool) :
    bDY s '' arm 0 = arm 0 := by
  have hfix (p : P2) (hp : p ∈ arm 0) : bDY s p = p := by
    have hp0 : p.2 = 0 := hp.2
    cases s <;> apply Prod.ext <;> simp [bDY, hp0]
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [hfix p hp] using hp
  · intro p hp
    exact ⟨p, hp, hfix p hp⟩
theorem keF
    {E : Type*} [Qc E] [NormedSpace ℝ E]
    {c : P2 → E} (hc : fF c source) (s : Bool) :
    fF (c ∘ bDY s) source := by
  have hc' := hc
  obtain ⟨K, hK, hKs, _⟩ := hc'
  have ha : fF (bDY s) source :=
    ⟨K, hK, hKs, K.wY (bDY s)⟩
  exact hc.comp ha
    (fun p hp ↦ (dIg s p).mpr hp)
theorem keG
    {E : Type*} [Qb E] {c : P2 → E}
    (hc : IsEmbedding (fun p : source ↦ c p)) (s : Bool) :
    IsEmbedding (fun p : source ↦ (c ∘ bDY s) p) := by
  let h : source ≃ₜ source := {
    toFun := fun p ↦ ⟨bDY s p,
      (dIg s p).mpr p.property⟩
    invFun := fun p ↦ ⟨bDY s p,
      (dIg s p).mpr p.property⟩
    left_inv := fun p ↦ Subtype.ext (ksy s p)
    right_inv := fun p ↦ Subtype.ext (ksy s p)
    continuous_toFun := ((bDY s).continuous.comp
      continuous_subtype_val).subtype_mk _
    continuous_invFun := ((bDY s).continuous.comp
      continuous_subtype_val).subtype_mk _ }
  exact hc.comp h.isEmbedding
theorem mJs
    {E : Type*} [Qc E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B QA QB : Set E} {c : P2 → E}
    (hA : c8 P2 A QA) (hB : c8 P2 B QB)
    (hc : fF c source) (hci : InjOn c source)
    (dtA : c '' source ⊆ A ∪ B) (hi : A ∩ B = c '' arm 0)
    (hQA : c '' arm 0 ⊆ QA) (hQB : c '' arm 0 ⊆ QB) :
    ∃ s : Bool,
      (c ∘ bDY s) '' aow true ⊆ A ∧
      (c ∘ bDY s) '' aow false ⊆ B := by
  rcases mRl hA hB c hc hci dtA hi hQA hQB with h | h
  · refine ⟨false, ?_, ?_⟩
    · rw [image_comp, ftO]
      exact h.1
    · rw [image_comp, ftO]
      exact h.2
  · refine ⟨true, ?_, ?_⟩
    · rw [image_comp, ftO]
      exact h.2
    · rw [image_comp, ftO]
      exact h.1
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem qTq
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) {f₀ f₁ : P2 → X} {S₀ S₁ C₀ C₁ : Set P2}
    (hS₀ : IsCompact S₀) (hS₁ : IsCompact S₁)
    (hf₀ : e5 e f₀ S₀) (hf₁ : e5 e f₁ S₁)
    (bZb : InjOn f₀ S₀) (hf₁i : InjOn f₁ S₁)
    (b3l : MapsTo f₀ S₀ R) (b7M : MapsTo f₁ S₁ R)
    (hC₀ : IsCompact C₀) (hC₁ : IsCompact C₁) (hc₀ : IsConnected C₀)
    (neO : C₀ ⊆ interior S₀) (neP : C₁ ⊆ interior S₁)
    (himage : f₀ '' C₀ = f₁ '' C₁) (hCR : MapsTo f₀ C₀ (interior R))
    (neQ : IsClosed ({x | x ∈ S₀ ∧ f₀ x ∈ f₁ '' S₁} \ C₀))
    (neR : IsClosed ({y | y ∈ S₁ ∧ f₁ y ∈ f₀ '' S₀} \ C₁))
    (abp : ∀ x ∈ C₀,
      Nonempty (aes e (f₀ '' S₀) (f₁ '' S₁) (f₀ x) false))
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (kr0 e f₀ f₁ S₀ S₁ C₀ C₁ R L d) := by
  obtain ⟨D⟩ := acqh he hS₀ hS₁ hf₀ hf₁ bZb hf₁i
    b3l b7M hC₀ hC₁ neO neP himage hCR neQ neR abp
  obtain ⟨i,T,hi,hmi,gea,geb⟩ := D.acqi he hS₀ hS₁
    hf₀.continuousOn hf₁.continuousOn bZb hf₁i hC₀ hC₁ hc₀ himage hd oT
  exact D.acqj T hi hmi gea geb
theorem kr0.qTr
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X} {L d : ℝ}
    (T : kr0 e f₀ f₁ S₀ S₁ C₀ C₁ R L d)
    {n m : ℕ} (P₀ : Polygon P2 (n + 3)) (P₁ : Polygon P2 (m + 3))
    (hP₀ : P₀.vH) (dZx : Function.Injective P₀)
    (hP₁ : P₁.vH) (eDJ : Function.Injective P₁)
    (dtl : P₀.boundary ℝ = C₀) (eEN : P₁.boundary ℝ = C₁)
    (acqk : closure P₀.inside ⊆ interior S₀)
    (fK6 : closure P₁.inside ⊆ interior S₁)
    (kO : Disjoint P₁.inside (S₁ ∩ f₁ ⁻¹' (f₀ '' S₀))) :
    closure T.ciW.outer.inside ⊆ interior S₀ ∧
      closure T.cVu.outer.inside ⊆ interior S₁ ∧
      Disjoint (f₁ '' closure T.cVu.inner.inside) (f₀ '' S₀) := by
  obtain ⟨_,bjM⟩ := mJW T.depth_pos T.a7g
    T.ciW P₀ hP₀ dZx (T.neU.trans dtl.symm)
  obtain ⟨dG4,bKd⟩ := mJW T.depth_pos T.a7g
    T.cVu P₁ hP₁ eDJ (T.keO.trans eEN.symm)
  refine ⟨bjM.trans (union_subset acqk T.neV),
    bKd.trans (union_subset fK6 T.neW),?_⟩
  apply disjoint_left.mpr
  rintro y ⟨x,hx,rfl⟩ hy
  have hxP := dG4 hx
  exact disjoint_left.mp kO hxP ⟨interior_subset (fK6 (subset_closure hxP)),hy⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open aht aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem acnE
    (U : af0 e R W S T C D f₀ f₁)
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    (fun q : P2 => U.map (q,t)) '' bbB 1 ⊆
      connectedComponentIn (frontier R) (U.map ((0,0),t)) := by
  have hc : ContinuousOn (fun q : P2 => U.map (q,t)) (bbB 1) :=
    U.pl.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun q hq => ⟨hq,t.property⟩)
  apply ((((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected).image _ hc).subset_connectedComponentIn
  · exact ⟨(0,0),by norm_num [bbB],rfl⟩
  · rintro x ⟨q,hq,rfl⟩
    exact (U.brS _ ⟨hq,t.property⟩).mpr ht
theorem acnF
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (_hr : 0 < r) (hr1 : r < 1)
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    {q : P2} (hq : q ∈ frontier (bbB r))
    {B : Set X} (hB : IsClosed B) (hqB : U.map (q,t) ∉ B)
    (x : connectedComponentIn (frontier R) (U.map ((0,0),t)))
    (hx : (x : X) = U.map (q,t)) :
    x ∈ closure ((Subtype.val : connectedComponentIn (frontier R)
      (U.map ((0,0),t)) → X) ⁻¹' (U.map '' aS6 r ∪ B)ᶜ) := by
  let V : Set P2 := interior (bbB 1)
  have b8V : q ∈ bbB r := (i2a r).frontier_subset hq
  have hqV : q ∈ V := by
    change q ∈ interior (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    rw [interior_prod_eq,interior_Icc]
    exact ⟨⟨by linarith [b8V.1.1],by linarith [b8V.1.2]⟩,
      ⟨by linarith [b8V.2.1],by linarith [b8V.2.2]⟩⟩
  let F := connectedComponentIn (frontier R) (U.map ((0,0),t))
  have bBh (p : V) : U.map (p,t) ∈ F :=
    acnE U t ht ⟨p,interior_subset p.property,rfl⟩
  let g : V → F := fun p => ⟨U.map (p,t),bBh p⟩
  have hgc : Continuous g := by
    apply Continuous.subtype_mk
    exact U.pl.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun p => ⟨interior_subset p.property,t.property⟩)
  have bH5 : (⟨q,hqV⟩ : V) ∈ closure ((Subtype.val : V → P2) ⁻¹' (bbB r)ᶜ) := by
    apply isOpen_interior.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage
    exact ((frontier_eq_closure_inter_closure (s := bbB r)).subset hq).2
  have him : MapsTo g ((Subtype.val : V → P2) ⁻¹' (bbB r)ᶜ)
      ((Subtype.val : F → X) ⁻¹' (U.map '' aS6 r)ᶜ) := by
    intro p hp hmem
    obtain ⟨z,hz,hzp⟩ := hmem
    have heq : z = ((p : P2),(t : ℝ)) := congrArg Subtype.val
      (U.embedding.injective (a₁ := ⟨z,bHl hr1.le hz⟩)
        (a₂ := ⟨((p : P2),(t : ℝ)),⟨interior_subset p.property,t.property⟩⟩) hzp)
    exact hp (heq ▸ hz).1
  have ry2 : g ⟨q,hqV⟩ ∈ closure ((Subtype.val : F → X) ⁻¹' (U.map '' aS6 r)ᶜ) :=
    hgc.continuousAt.continuousWithinAt.mem_closure bH5 him
  have hgx : g ⟨q,hqV⟩ = x := Subtype.ext hx.symm
  rw [hgx] at ry2
  have hBo : IsOpen ((Subtype.val : F → X) ⁻¹' Bᶜ) := hB.isOpen_compl.preimage continuous_subtype_val
  have hxB : x ∈ (Subtype.val : F → X) ⁻¹' Bᶜ := by
    simpa only [mem_preimage,mem_compl_iff,hx] using hqB
  have hfinal := hBo.inter_closure ⟨hxB,ry2⟩
  apply closure_mono ?_ hfinal
  intro y hy
  exact fun h => h.elim hy.2 hy.1
end PoincareMT.aY.dO.Annuli.bw8
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def sign (b : Bool) : ℝ := if b then -1 else 1
@[simp] theorem ejX (b : Bool) (x : ℝ) : sign b * (sign b * x) = x := by
  cases b <;> simp [sign]
noncomputable def bpI (r : ℝ) (i : Bool × Bool) (s : ℝ) : P2 :=
  (sign i.1 * (r - max 0 s), sign i.2 * (r + s - max 0 s))
noncomputable def bEl (r : ℝ) (i : Bool × Bool) (p : P2) : C3 :=
  (bpI r i p.1, p.2)
def parameter (δ : ℝ) : Set P2 := Icc (-δ) δ ×ˢ Icc 0 1
def aclI (δ : ℝ) : Set P2 := Ioo (-δ) δ ×ˢ Icc 0 1
def footprint (r δ : ℝ) (i : Bool × Bool) : Set P2 :=
  {z | (sign i.1 * z.1 ∈ Icc (r - δ) r) ∧
    (sign i.2 * z.2 ∈ Icc (r - δ) r) ∧
    (sign i.1 * z.1 = r ∨ sign i.2 * z.2 = r)}
def rE (r δ : ℝ) (i : Bool × Bool) : Set C3 := footprint r δ i ×ˢ Icc 0 1
theorem gY1 (r : ℝ) (i : Bool × Bool) (s : ℝ) :
    sign i.1 * (bpI r i s).1 = r - max 0 s ∧
      sign i.2 * (bpI r i s).2 = r + s - max 0 s := by
  simp [bpI]
theorem aclP (r : ℝ) (i : Bool × Bool) (s : ℝ) :
    sign i.2 * (bpI r i s).2 - sign i.1 * (bpI r i s).1 = s := by
  rw [(gY1 r i s).1,(gY1 r i s).2]
  ring
theorem rx5 (r : ℝ) (i : Bool × Bool) : Function.Injective (bpI r i) := by
  intro s t h
  simpa only [aclP] using
    congrArg (fun z : P2 => sign i.2 * z.2 - sign i.1 * z.1) h
theorem aclE (r : ℝ) (i : Bool × Bool) : Function.Injective (bEl r i) := by
  intro p q h
  apply Prod.ext (rx5 r i (congrArg Prod.fst h))
  exact congrArg (fun z : C3 => z.2) h
@[simp] theorem afBi (r : ℝ) (i : Bool × Bool) :
    bpI r i 0 = (sign i.1 * r,sign i.2 * r) := by
  simp [bpI]
theorem gY0 {r δ : ℝ} (hδ : 0 ≤ δ) (i : Bool × Bool)
    {s : ℝ} (hs : s ∈ Icc (-δ) δ) : bpI r i s ∈ footprint r δ i := by
  change (_ ∈ Icc _ _) ∧ (_ ∈ Icc _ _) ∧ (_ = _ ∨ _ = _)
  rw [(gY1 r i s).1,(gY1 r i s).2]
  rcases le_total s 0 with h | h
  · rw [max_eq_left h]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [hs.1],by linarith⟩,Or.inl (by ring)⟩
  · rw [max_eq_right h]
    exact ⟨⟨by linarith [hs.2],by linarith⟩,⟨by linarith,by linarith⟩,Or.inr (by ring)⟩
theorem rxZ {r δ : ℝ} {i : Bool × Bool} {z : P2}
    (hz : z ∈ footprint r δ i) :
    bpI r i (sign i.2 * z.2 - sign i.1 * z.1) = z := by
  have h₁ : sign i.1 * z.1 ≤ r := hz.1.2
  have h₂ : sign i.2 * z.2 ≤ r := hz.2.1.2
  apply Prod.ext
  · change sign i.1 * (r - max 0 (sign i.2 * z.2 - sign i.1 * z.1)) = z.1
    rcases hz.2.2 with h | h
    · rw [max_eq_left (by linarith)]
      simpa only [sub_zero,← h] using ejX i.1 z.1
    · rw [max_eq_right (by linarith)]
      have heq : r - (sign i.2 * z.2 - sign i.1 * z.1) = sign i.1 * z.1 := by linarith
      rw [heq,ejX]
  · change sign i.2 * (r + (sign i.2 * z.2 - sign i.1 * z.1) -
      max 0 (sign i.2 * z.2 - sign i.1 * z.1)) = z.2
    rcases hz.2.2 with h | h
    · rw [max_eq_left (by linarith)]
      have heq : r + (sign i.2 * z.2 - sign i.1 * z.1) - 0 = sign i.2 * z.2 := by linarith
      rw [heq,ejX]
    · rw [max_eq_right (by linarith)]
      have heq : r + (sign i.2 * z.2 - sign i.1 * z.1) -
          (sign i.2 * z.2 - sign i.1 * z.1) = sign i.2 * z.2 := by linarith
      rw [heq,ejX]
theorem aclQ {r δ : ℝ} (hδ : 0 ≤ δ) (i : Bool × Bool) :
    bpI r i '' Icc (-δ) δ = footprint r δ i := by
  apply Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact gY0 hδ i hs
  · intro z hz
    exact ⟨sign i.2 * z.2 - sign i.1 * z.1,
      ⟨by linarith [hz.1.2,hz.2.1.1],by linarith [hz.1.1,hz.2.1.2]⟩,
      rxZ hz⟩
theorem i15 {r δ : ℝ} (hδ : 0 ≤ δ) (i : Bool × Bool) :
    bEl r i '' parameter δ = rE r δ i := by
  change Prod.map (bpI r i) id '' (Icc (-δ) δ ×ˢ Icc 0 1) = _
  rw [prodMap_image_prod,image_id,aclQ hδ]
  rfl
theorem rxY (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (i : Bool × Bool) :
    fF (bEl r i) (parameter δ) := by
  have hball := (aa2 (show -δ < δ by linarith)).prod
    (aa2 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
  have ha (a : P2 →ᴬ[ℝ] ℝ) : fF a (parameter δ) :=
    ⟨K,hK,hKs,K.wY a⟩
  have hs := ha (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  have ht := ha (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hr := ha (ContinuousAffineMap.const ℝ P2 r)
  have hx := (hr.sub hs.cdm).postcomp
    (sign i.1 • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  have hy := ((hr.add hs).sub hs.cdm).postcomp
    (sign i.2 • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  exact (hx.prod_mk hy).prod_mk ht
end PoincareMT.aY.dO.Annuli.aht.aAr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem aclh {r : ℝ} (hr : 0 < r)
    {z : C3} (hz : z ∈ arn r) :
    ∃ P Q V : Set C3,
      c8 P2 P Q ∧ P ⊆ arn r ∧ IsOpen V ∧ z ∈ V ∧
      (∀ w ∈ V, w ∈ arn r ↔ w ∈ P) ∧
      (∀ w ∈ P, w ∈ V → (w ∈ Q ↔ w.2 = 0 ∨ w.2 = 1)) := by
  obtain ⟨n, B, hB, hBi, hBd⟩ :=
    _root_.dO.q8S (L := 0) (u := -r) (by linarith)
  have hsq : _root_.dO.aeD 0 (-r) = bbB r := by
    simp only [_root_.dO.aeD, bbB, zero_sub, neg_neg]
  rw [hsq] at hBd
  obtain ⟨u, v, hu, hv, huv, hsub, hlocal⟩ :=
    B.fwl hB hBi (hBd.symm.subset hz.1)
  let A := segment ℝ z.1 u ∪ segment ℝ z.1 v
  have hA : c8 ℝ A {u, v} := by
    have hp := e3t hu hv.symm (by
      simpa only [segment_symm ℝ u z.1] using huv)
    simpa only [A, segment_symm ℝ u z.1] using hp
  have eAw : A ⊆ frontier (bbB r) := hsub.trans hBd.subset
  obtain ⟨O, b0w, hO, hzO⟩ := mem_nhds_iff.mp hlocal
  let V := (O \ ({u, v} : Set P2)) ×ˢ (univ : Set ℝ)
  have hV : IsOpen V := (hO.sdiff ((finite_singleton v).insert u).isClosed).prod
    isOpen_univ
  have hzV : z ∈ V := by
    refine ⟨⟨hzO, ?_⟩, mem_univ _⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    exact not_or.mpr ⟨hu.symm, hv.symm⟩
  refine ⟨A ×ˢ Icc 0 1, ({u, v} ×ˢ Icc 0 1) ∪ (A ×ˢ {0, 1}), V,
    hA.prod (aa2 (by norm_num : (0 : ℝ) < 1)),
    prod_mono eAw Subset.rfl, hV, hzV, ?_, ?_⟩
  · intro w hw
    change (w.1 ∈ frontier (bbB r) ∧ w.2 ∈ Icc 0 1) ↔ _
    rw [← hBd]
    exact and_congr_left (fun _ => b0w hw.1.1)
  · intro w hw hwV
    change ((w.1 ∈ ({u, v} : Set P2) ∧ w.2 ∈ Icc 0 1) ∨
      (w.1 ∈ A ∧ (w.2 = 0 ∨ w.2 = 1))) ↔ _
    simp only [hwV.1.2, false_and, false_or, hw.1, true_and]
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem af0.ej0
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    e5 e (fun z : C3 => U.map z) (aS6 r) ∧
    InjOn U.map (aS6 r) ∧ MapsTo U.map (aS6 r) R ∧
    MapsTo U.map (aS6 r) W ∧
    (∀ z ∈ aS6 r, U.map z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) := by
  have hsub := bHl hr1
  obtain ⟨_, ⟨_,_,_,_, c, hc, _⟩⟩ := rxR hr
  obtain ⟨_, ⟨K,hK,hKs,_⟩, _⟩ := hc
  have hpl : e5 e U.map (aS6 r) := by
    rw [← hKs]
    exact U.pl.restrict_finite K hK (hKs.subset.trans hsub)
  refine ⟨hpl,?_,?_,?_,?_⟩
  · intro x hx
    intro y hy hxy
    exact congrArg Subtype.val (U.embedding.injective (a₁ := ⟨x,hsub hx⟩)
      (a₂ := ⟨y,hsub hy⟩) hxy)
  · intro x hx
    exact U.cwC (hsub hx)
  · intro x hx
    exact U.dX4 (hsub hx)
  · exact fun z hz => U.brS z (hsub hz)
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.aqa
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
local notation "P2" => (ℝ × ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "X0" => lY (Fin 0) (Fin 3) afV
theorem aGT.ruF
    {E X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K)
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : j3 e R) (cff : IsCompact R) (hR : IsConnected R)
    {S₀ S₁ : Set X} (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R)
    (hdis : Disjoint S₀ S₁)
    (x₀ : S₀) (x₁ : S₁)
    (b8b : connectedComponentIn (frontier R) (x₀ : X) = S₀)
    (bY8 : connectedComponentIn (frontier R) (x₁ : X) = S₁)
    (hinj : ∀ x : S₀, Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x))
    (k₀ : Path
      ((ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀)
      ((ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)) x₁))
    (hcomm : (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k₀.symm).toMonoidHom.comp
        (FundamentalGroup.map
          (ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)) x₁)).range))
    (H : K.space ≃ₜ S₀) (F : E → X)
    (hF : e5 e F K.space) (aos : ∀ x : K.space, F x = (H x : X)) :
    ∃ h : (AddCircle p × AddCircle p) ≃ₜ S₀,
      (∀ z : Square p, h (projection p z) = H (M.map z)) ∧
    ∃ (B : Set X) (hBS : B ⊆ S₀) (A : Ann ≃ₜ B) (j : P2 → X),
      IsCompact B ∧ IsClosed B ∧
      e5 e j Ann ∧ (∀ z : Ann, j z = (A z : X)) ∧
      IsOpen ((Subtype.val : frontier R → X) ⁻¹' a6b A) ∧
      (∀ z : Circle, (A (aU1 z) : X) =
        (h (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
          (Fact.out : (0 : ℝ) < p).ne' z, ((p / 2 : ℝ) : AddCircle p)) : X)) ∧
      ∃ retract : C(S₀, Circle), (∀ z, retract (eEB A hBS z) = z) ∧
      let marks : Bool → Set X := fun b => if b then S₁ else a6b A
      let core := eEB A hBS
      let alpha := (AddCircle.bGW (4 * (8 : ℝ))).map core.continuous
      ∃ (g : (V1 × V2) → X) (f : C(source, R)),
        e5 e g source ∧ (∀ x : source, g x = (f x : X)) ∧
        (∀ (b : Bool) (u : Q2), g (endpoint b, u) ∈ marks b) ∧
        (∀ b, ¬ (a8s f b).Nullhomotopic) ∧
        ∃ n : ℕ, 0 < n ∧ ∃ (beta : Path x₁ x₁)
          (gamma bzi : ∀ b, C(Q2, marks b)),
          (∀ (b : Bool) (u : Q2), g (endpoint b, u) = (bzi b u : X)) ∧
          (∀ b, Nonempty ((gamma b).Homotopy (bzi b))) ∧
          (∀ s : unitInterval, (gamma false (acZ s) : X) =
            (cW0 alpha n s : X)) ∧
          (∀ s : unitInterval, (gamma true (acZ s) : X) = (beta s : X)) := by
  have hp : 0 < p := Fact.out
  have aEU := he.i1s cff
    (hS₀ x₀.property) b8b
  have bkR := he.i1s cff
    (hS₁ x₁.property) bY8
  obtain ⟨h, B, hBS, A, j, hvalue, hcompact, hclosed, hj, aOM, hmark, lP,
      ⟨retract, hret⟩, _⟩ :=
    M.accG e he.compatible H F hF aos
      (r := p / 4) (by positivity) (by linarith)
  let : PathConnectedSpace S₀ := h.surjective.pathConnectedSpace h.continuous
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp hR
  let : LocallyPathConnectedSpace R := he.locallyPathConnectedSpace
  let : PathConnectedSpace R := PathConnectedSpace.of_locallyPathConnectedSpace
  let i₀ : C(S₀, R) := ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)
  let i₁ : C(S₁, R) := ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)
  let core := eEB A hBS
  let scale := AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num) hp.ne'
  let ruG : C(S₀, Circle) := ⟨fun x => scale.symm (retract x),
    scale.symm.continuous.comp retract.continuous⟩
  have accH (z : Circle) : ruG (core z) = z := by
    change scale.symm (retract _) = z
    exact (congrArg scale.symm (hret z)).trans (scale.symm_apply_apply z)
  let alpha := (AddCircle.bGW (4 * (8 : ℝ))).map core.continuous
  let l := PathConnectedSpace.somePath x₀ (core 0)
  let k := (l.map i₀.continuous).symm.trans k₀
  have hcomm' := _root_.FundamentalGroup.acch
    i₀ i₁ x₀ x₁ k₀ hcomm l
  have accI : (FundamentalGroup.map i₀ (core 0)).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom.comp
        (FundamentalGroup.map i₁ x₁)).range) := by
    simpa [k] using hcomm'
  have ruH : IsOpen ((Subtype.val : frontier R → X) ⁻¹'
      a6b A) := by
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hmark
    have heq : (Subtype.val : frontier R → X) ⁻¹' a6b A =
        (Subtype.val : frontier R → X) ⁻¹' S₀ ∩ (Subtype.val : frontier R → X) ⁻¹' U := by
      ext x
      constructor
      · intro hx
        have hxS := hBS (cM3 A hx)
        exact ⟨hxS, show (⟨x, hxS⟩ : S₀) ∈ (Subtype.val : S₀ → X) ⁻¹' U by
          rw [hUeq]; exact hx⟩
      · rintro ⟨hxS, hxU⟩
        have : (⟨x, hxS⟩ : S₀) ∈ (Subtype.val : S₀ → X) ⁻¹' U := hxU
        rwa [hUeq] at this
    rw [heq]
    exact aEU.inter (hU.preimage continuous_subtype_val)
  let marks : Bool → Set X := fun b => if b then S₁ else a6b A
  have hmarks : ∀ b, marks b ⊆ frontier R := by
    intro b
    cases b
    · exact (cM3 A).trans (hBS.trans hS₀)
    · exact hS₁
  have nce : ∀ b, IsOpen ((Subtype.val : frontier R → X) ⁻¹' marks b) := by
    intro b
    cases b
    · exact ruH
    · exact bkR
  have kqJ : Disjoint (marks false) (marks true) :=
    hdis.mono_left ((cM3 A).trans hBS)
  have ha : orderOf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk alpha)) = 0 :=
    orderOf_eq_zero_iff.mpr (accJ A hBS retract hret)
  obtain ⟨g, f, hg, hgf, lW, anv, hn⟩ :=
    accK he marks hmarks
      nce kqJ i₀ i₁ (fun x => x.property) (core 0) x₁ k accI
      (hinj (core 0)) alpha (fun t => accL A hBS _) ha
  exact ⟨h, hvalue, B, hBS, A, j, hcompact, hclosed, hj, aOM, ruH, lP,
    ruG, accH, g, f, hg, hgf, lW, anv, hn⟩
end PoincareMT.aY.aqa
end
