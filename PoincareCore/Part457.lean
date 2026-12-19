/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part455
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => AffineBasis
local notation:max "Qi" => IsManifold
local notation:max "Qj" => HasDerivAt
local notation:max "Qk" => BorelSpace
local notation:max "Ql" => ConnectedSpace
local notation:max "Qm" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qg (Qd ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ug9
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9)
    (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A0 : agw (P.flow.metric time) ad9 agM)
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < auxiliary) :
    let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
    let c1 := anB Q (Q.circle.quotient delta) ∘ agM
    ∃ (m : ℕ) (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
      (R T : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
      (H0 H1 : ℝ ≃o ℝ) (D : ℝ)
      (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ),
      ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e ∧ IsClosedEmbedding e ∧
      q6.aKE (n := (n + 1) + 1) e ∧
      (∀ q, R (e q) = aSK q.1.2) ∧
      (∀ q, T (e q) = aSK q.2) ∧
      0 < D ∧
      (∀ x, H0 (x + c9) = H0 x + D) ∧
      (∀ x, H1 (x + c9) = H1 x + D) ∧
      (∀ x, P.circle.quotient (H0 x) = (ad9 x).2) ∧
      (∀ x, P.circle.quotient (H1 x) = (agM x).2) ∧
      Continuous B ∧ (∀ q v, 0 ≤ B q v v) ∧
      (∀ q v w, B q v w = B q w v) ∧
      (∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
        B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
          (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = (Q.flow.metric time).inner q v v) ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ L : ah9 (n := (n + 1) + 1)
            e R c0 c1 H0 H1 (c9 / circumference) D,
          ContinuousOn L.annulus.map (interior pJ) ∧
          L.annulus.anI B r ≤ aMt (Q.flow.metric time) c0 c1 ∧
          ∀ s : ℝ, 0 < s →
            ∀ A : ah9 (n := (n + 1) + 1)
                e R c0 c1 H0 H1 (c9 / circumference) D,
              L.annulus.anI B r ≤ A.annulus.anI B s := by
  obtain ⟨m, e, R, T, H0, H1, D, B, he, hei, yA, hR, hT, hD, hH0, hH1,
      hzero, hone, hB, hpos, hsymm, hdiag, r, hr, A, aeW, ai4⟩ :=
    uhc P Q time ad9 agM axj aTx
      hp0 hp1 a5p bku A0 hdelta cQ
  obtain ⟨L, -, -, hL, -, -, -, -, zQ, hmin⟩ :=
    k7P P Q (he.of_le (by simp)) hei yA
      hR A (Q.flow.metric time) B hB hpos hdiag hr ai4
  refine ⟨m, e, R, T, H0, H1, D, B, he, hei, yA, hR, hT, hD, hH0, hH1,
    hzero, hone, hB, hpos, hsymm, hdiag, r, hr, L, hL, ?_, hmin⟩
  rw [zQ]
  exact aeW
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem oD7
    {phi : d6 → ℝ} {ell : d6 →L[ℝ] ℝ}
    {q w : d6} (jw : HasFDerivAt phi ell q)
    (hzero : phi q = 0) (hw : ell w ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (0 ≤ phi (q + r • w) ↔ 0 < ell w) ∧
      (phi (q + r • w) ≤ 0 ↔ ell w < 0) := by
  have acX : Qj (fun r : ℝ => q + r • w) w 0 := by
    convert! (hasDerivAt_const (0 : ℝ) q).add
      ((hasDerivAt_id (0 : ℝ)).smul_const w) using 1
    simp
  have hd : Qj (fun r : ℝ => phi (q + r • w)) (ell w) 0 := by
    have hp : HasFDerivAt phi ell (q + (0 : ℝ) • w) := by simpa using jw
    exact hp.comp_hasDerivAt 0 acX
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · filter_upwards [hd.tendsto_slope_zero_right.eventually_lt_const hneg,
      self_mem_nhdsWithin] with r hr hrpos
    have cz9 : 0 < r := hrpos
    simp only [zero_add, zero_smul, add_zero, hzero, sub_zero, smul_eq_mul] at hr
    have hp : phi (q + r • w) < 0 := by
      have hinv := inv_pos.mpr cz9
      nlinarith
    exact ⟨iff_of_false (not_le_of_gt hp) (not_lt_of_ge hneg.le),
      iff_of_true hp.le hneg⟩
  · filter_upwards [hd.tendsto_slope_zero_right.eventually_const_lt hpos,
      self_mem_nhdsWithin] with r hr hrpos
    have cz9 : 0 < r := hrpos
    simp only [zero_add, zero_smul, add_zero, hzero, sub_zero, smul_eq_mul] at hr
    have hp : 0 < phi (q + r • w) :=
      (mul_pos_iff_of_pos_left (inv_pos.mpr cz9)).mp hr
    exact ⟨iff_of_true hp.le hpos,
      iff_of_false (not_le_of_gt hp) (not_lt_of_ge hpos.le)⟩
theorem uEa
    {I : Type*} [Finite I]
    (F : I → Qa d6 d6)
    (b : I → Qh (Fin 3) ℝ d6)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (cW : ∀ i j, i ≠ j →
      (F i '' convexHull ℝ (range (b i))) ∩ (F j '' convexHull ℝ (range (b j))) ⊆
        frontier (F i '' convexHull ℝ (range (b i))))
    {q : d6} {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap q) (hzero : phi q = 0)
    (positive : Bool)
    (wD : ∀ᶠ z in 𝓝 q,
      z ∈ ⋃ i, F i '' convexHull ℝ (range (b i)) ↔
        if positive then 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2
        else (phi z).1 ≤ 0 ∨ (phi z).2 ≤ 0) :
    ∀ᵐ w : d6,
      ((if positive then 0 < (L w).1 ∧ 0 < (L w).2
        else ¬ (0 < (L w).1 ∧ 0 < (L w).2)) →
        ∃! i, q ∈ F i '' convexHull ℝ (range (b i)) ∧
          ∀ k, (b i).coord k ((F i).symm q) = 0 →
            0 < fderiv ℝ (fun z => (b i).coord k ((F i).symm z)) q w) ∧
      (∀ i, q ∈ F i '' convexHull ℝ (range (b i)) →
        (∀ k, (b i).coord k ((F i).symm q) = 0 →
          0 < fderiv ℝ (fun z => (b i).coord k ((F i).symm z)) q w) →
        if positive then 0 < (L w).1 ∧ 0 < (L w).2
        else ¬ (0 < (L w).1 ∧ 0 < (L w).2)) := by
  let a0C := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L.toContinuousLinearMap
  let bPa := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap
  have ceA : a0C ≠ 0 := by
    intro h
    have hh := congrArg (fun f : d6 →L[ℝ] ℝ => f (L.symm (1, 0))) h
    simp [a0C] at hh
  have dQh : bPa ≠ 0 := by
    intro h
    have hh := congrArg (fun f : d6 →L[ℝ] ℝ => f (L.symm (0, 1))) h
    simp [bPa] at hh
  have cZF : ∀ᵐ w : d6, a0C w ≠ 0 := by
    simpa only [ae_iff, not_not] using lcL a0C ceA
  have feg : ∀ᵐ w : d6, bPa w ≠ 0 := by
    simpa only [ae_iff, not_not] using lcL bPa dQh
  have a95 (i : I) : ∀ᵐ w : d6,
      q ∈ F i '' convexHull ℝ (range (b i)) →
        ∀ k, (b i).coord k ((F i).symm q) = 0 →
          fderiv ℝ (fun z => (b i).coord k ((F i).symm z)) q w ≠ 0 := by
    by_cases hqi : q ∈ F i '' convexHull ℝ (range (b i))
    · have hqt : q ∈ (F i).target := by
        obtain ⟨z, hz, rfl⟩ := hqi
        exact (F i).map_source (hsource i hz)
      have hk (k : Fin 3) : ∀ᵐ w : d6,
          fderiv ℝ (fun z => (b i).coord k ((F i).symm z)) q w ≠ 0 := by
        rw [ae_iff]
        simpa only [not_not] using
          lcM (F i) (b i) (hF i) (hFi i) hqt k
      filter_upwards [ae_all_iff.mpr hk] with w hw
      exact fun _ k _ => hw k
    · exact Eventually.of_forall (fun _ h => (hqi h).elim)
  filter_upwards [cZF, feg, ae_all_iff.mpr a95] with w hw0 hw1 hw
  have gvr := oD7 jw.fst (congrArg Prod.fst hzero) hw0
  have uEh := oD7 jw.snd (congrArg Prod.snd hzero) hw1
  have abf : Tendsto (fun r : ℝ => q + r • w) (𝓝[>] 0) (𝓝 q) := by
    have hc : ContinuousAt (fun r : ℝ => q + r • w) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsign : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (q + r • w ∈ ⋃ i, F i '' convexHull ℝ (range (b i))) ↔
        if positive then 0 < (L w).1 ∧ 0 < (L w).2
        else ¬ (0 < (L w).1 ∧ 0 < (L w).2) := by
    filter_upwards [abf.eventually wD, gvr, uEh] with r hr hs0 hs1
    rw [hr]
    change a0C w ≠ 0 at hw0
    change bPa w ≠ 0 at hw1
    cases positive
    · simp only [Bool.false_eq_true, if_false, hs0.2, hs1.2]
      change (a0C w < 0 ∨ bPa w < 0) ↔ ¬ (0 < a0C w ∧ 0 < bPa w)
      rcases lt_or_gt_of_ne hw0 with h0 | h0 <;>
        rcases lt_or_gt_of_ne hw1 with h1 | h1 <;> simp [h0, h1, not_lt_of_ge h0.le,
          not_lt_of_ge h1.le]
    · simpa using hs0.1.and hs1.1
  constructor
  · intro hin
    have acX := hsign.mono (fun _ hr => hr.mpr hin)
    exact oD8 F b hFi hsource cW acX hw
  · intro i hqi hi
    have c99 := jw7 (F i) (b i)
      (hFi i) (hsource i) hqi hi
    obtain ⟨r, hr, hs⟩ := (c99.and hsign).exists
    exact hs.mp (mem_iUnion.mpr ⟨i, interior_subset hr⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
structure bLO (K : Set d6) where
  count : ℕ
  face : Fin count → auq d6
  coordinates : Fin count → Qa Plane d6
  basis : Fin count → Qh (Fin 3) ℝ Plane
  smooth : ∀ p, Qc (𝓡 2) (𝓡 2) ∞ (coordinates p) (coordinates p).source
  yF : ∀ p,
    Qc (𝓡 2) (𝓡 2) ∞ (coordinates p).symm (coordinates p).target
  source : ∀ p, convexHull ℝ (range (basis p)) ⊆ (coordinates p).source
  carrier : ∀ p, (face p).carrier = coordinates p '' convexHull ℝ (range (basis p))
  boundary : ∀ p k, ((face p).boundary k).map = coordinates p ∘
    adz (basis p (k.succAbove 0)) (basis p (k.succAbove 1))
  bmb : ∀ p q, p ≠ q →
    (face p).carrier ∩ (face q).carrier ⊆ frontier (face p).carrier
  intersections : ∀ p q, p ≠ q →
    (∃ k l : Fin 3, (face p).carrier ∩ (face q).carrier =
      ((face p).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((face p).boundary k).map '' Icc (0 : ℝ) 1 = ((face q).boundary l).map '' Icc (0 : ℝ) 1) ∨
    ∃ v : Fin 3, (face p).carrier ∩ (face q).carrier ⊆ {coordinates p (basis p v)}
  cover : (⋃ p, (face p).carrier) = K
theorem oGB
    {I : Type*} [Finite I]
    (F : I → Qa Plane d6)
    (b : I → Qh (Fin 3) ℝ Plane)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (aXV : ∀ i j, i ≠ j → aqX (F i) (F j) (b i) (b j))
    {K : Set d6} (hcover : (⋃ i, F i '' convexHull ℝ (range (b i))) = K)
    (marks : Finset d6) (hmarks : (marks : Set d6) ⊆ K) :
    ∃ R : bLO K,
      ∀ q ∈ marks, ∃ v : Euler.ali R.coordinates R.basis, v.1 = q := by
  classical
  obtain ⟨n, G, d, hG, hGi, hGs, hGp, hGc, aas⟩ :=
    uOI F b hF hFi hsource aXV marks
      (hmarks.trans hcover.symm.subset)
  obtain ⟨_, R, lV, hcov⟩ :=
    lfl G d hG hGi hGs hGp
  let Child := (i : Fin n) × (R i).mesh.Triangle
  let _ := Fintype.ofFinite Child
  let index := Fintype.equivFin Child
  let face (p : Fin (Fintype.card Child)) := (R (index.symm p).1).face (index.symm p).2
  let C (p : Fin (Fintype.card Child)) := G (index.symm p).1
  let basis (p : Fin (Fintype.card Child)) :=
    acE (R (index.symm p).1).mesh (index.symm p).2
  have ajC : (⋃ p, (face p).carrier) = K := by
    rw [← hcover, ← hGc, ← hcov]
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index.symm p, hp⟩
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨index p, ?_⟩
      change x ∈ ((R (index.symm (index p)).1).face (index.symm (index p)).2).carrier
      rw [index.symm_apply_apply]
      exact hp
  let triangulation : bLO K :=
    { count := Fintype.card Child
      face := face
      coordinates := C
      basis := basis
      smooth := fun p => hG _
      yF := fun p => hGi _
      source := fun p => (R (index.symm p).1).ayI (index.symm p).2
      carrier := fun p => (R (index.symm p).1).aCZ (index.symm p).2
      boundary := fun p k => (R (index.symm p).1).amf (index.symm p).2 k
      bmb := fun p q hpq => (lV (index.symm p) (index.symm q)
        (fun h => hpq (index.symm.injective h))).2
      intersections := fun p q hpq => (lV (index.symm p) (index.symm q)
        (fun h => hpq (index.symm.injective h))).1
      cover := ajC }
  refine ⟨triangulation, ?_⟩
  intro q hq
  obtain ⟨p, k, hpk⟩ := aas q hq
  obtain ⟨v, hv⟩ := lfd G d R p k
  obtain ⟨⟨s, j⟩, hsj⟩ := v.property
  refine ⟨Euler.crz C basis (index s) j, ?_⟩
  change G (index.symm (index s)).1
    (acE (R (index.symm (index s)).1).mesh (index.symm (index s)).2 j) = q
  rw [index.symm_apply_apply]
  exact hsj.trans (hv.trans hpk)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
theorem uLY
    {I J : Type*} [Finite I] [Finite J]
    (F : I → Qa d6 d6)
    (lo : I → ℝ → ℝ) (a b ua wa ub wb ra rb : I → ℝ)
    (B : ∀ i, ajc (F i) (lo i) (a i) (b i)
      (ua i) (wa i) (ub i) (wb i) (ra i) (rb i))
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hBB : ∀ (p q : (i : I) × (Fin (B i).interface.count × Bool)), p ≠ q →
      aqX
        ((B p.1).adI p.2) ((B q.1).adI q.2)
        ((B p.1).aa5 p.2) ((B q.1).aa5 q.2))
    (ahw : ∀ i (right : Bool), ∃ u v : d6,
      ((B i).ajE right).map '' Icc (0 : ℝ) 1 = segment ℝ u v)
    (G : J → Qa Plane d6)
    (d : J → Qh (Fin 3) ℝ Plane)
    (hG : ∀ j, Qc (𝓡 2) (𝓡 2) ∞ (G j) (G j).source)
    (hGi : ∀ j, Qc (𝓡 2) (𝓡 2) ∞ (G j).symm (G j).target)
    (hsource : ∀ j, convexHull ℝ (range (d j)) ⊆ (G j).source)
    (hGG : ∀ j k, j ≠ k → aqX (G j) (G k) (d j) (d k))
    (k : J → Fin 3) (u v : J → d6)
    (ahd : ∀ j, G j '' affineSegment ℝ (d j ((k j).succAbove 0))
      (d j ((k j).succAbove 1)) = segment ℝ (u j) (v j))
    (o9 : ∀ i j, (B i).carrier ∩ (G j '' convexHull ℝ (range (d j))) ⊆
      (B i).akV ∪ (B i).ajW)
    (hcap : ∀ i j, (B i).carrier ∩ (G j '' convexHull ℝ (range (d j))) ⊆
      G j '' affineSegment ℝ (d j ((k j).succAbove 0)) (d j ((k j).succAbove 1)))
    (T : vE)
    (eN2 : ∀ (t : T.Triangle) j,
      aqX (OpenPartialHomeomorph.refl d6)
        (G j) (acE T t) (d j))
    (fLT : ∀ (t : T.Triangle) i (p : Fin (B i).interface.count × Bool),
      aqX (OpenPartialHomeomorph.refl d6)
        ((B i).adI p) (acE T t) ((B i).aa5 p)) :
    ∃ (m : ℕ) (C : Fin m → Qa Plane d6)
      (c : Fin m → Qh (Fin 3) ℝ Plane),
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p) (C p).source) ∧
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p).symm (C p).target) ∧
      (∀ p, convexHull ℝ (range (c p)) ⊆ (C p).source) ∧
      (∀ p q, p ≠ q → aqX (C p) (C q) (c p) (c q)) ∧
      (⋃ p, C p '' convexHull ℝ (range (c p))) =
        ((⋃ j, G j '' convexHull ℝ (range (d j))) ∪ ⋃ i, (B i).carrier) ∪
          T.tobzA.support ∧
      ∀ j, ∃ p, C p = G j ∧ c p = d j := by
  classical
  choose M hsupport _ kS using fun i =>
    oHi (B i) (ahw i) G d hsource
      k u v ahd (o9 i) (hcap i)
  let K := (i : I) × (Fin (B i).interface.count × Bool)
  let E : K → Qa Plane d6 :=
    fun p => (B p.1).adI p.2
  let e : K → Qh (Fin 3) ℝ Plane := fun p => (B p.1).aa5 p.2
  let mesh : K → vE := fun p => M p.1 p.2
  let Child := (p : K) × (mesh p).Triangle
  have aGe (p : Child) : convexHull ℝ (range (acE (mesh p.1) p.2)) ⊆
      convexHull ℝ (range (e p.1)) := by
    rw [← hsupport p.1.1 p.1.2]
    exact aMZ (mesh p.1) p.2
  have bWQ (p : K) : convexHull ℝ (range (e p)) ⊆ (E p).source :=
    (B p.1).bdy p.2
  obtain ⟨lg4, hcover⟩ := lgO
    E e bWQ hBB mesh (fun p => hsupport p.1 p.2)
  let A := J ⊕ (Child ⊕ T.Triangle)
  let C : A → Qa Plane d6 := Sum.elim G
    (Sum.elim (fun p => E p.1) (fun _ => OpenPartialHomeomorph.refl d6))
  let c : A → Qh (Fin 3) ℝ Plane := Sum.elim d
    (Sum.elim (fun p => acE (mesh p.1) p.2) (acE T))
  have hC (p : A) : Qc (𝓡 2) (𝓡 2) ∞ (C p) (C p).source := by
    rcases p with j | p
    · exact hG j
    · rcases p with p | t
      · exact (B p.1.1).ce5 (hF p.1.1) p.1.2
      · exact contMDiffOn_id
  have hCi (p : A) : Qc (𝓡 2) (𝓡 2) ∞ (C p).symm (C p).target := by
    rcases p with j | p
    · exact hGi j
    · rcases p with p | t
      · exact (B p.1.1).ckO (hFi p.1.1) p.1.2
      · exact contMDiffOn_id
  have bth (p : A) : convexHull ℝ (range (c p)) ⊆ (C p).source := by
    rcases p with j | p
    · exact hsource j
    · rcases p with p | t
      · exact (aGe p).trans (bWQ p.1)
      · exact subset_univ _
  have ibd (t : T.Triangle) (p : Child) :
      aqX (OpenPartialHomeomorph.refl d6)
        (E p.1) (acE T t) (acE (mesh p.1) p.2) :=
    jxR _ _ (acE T t) (e p.1)
      (acE T t) (acE (mesh p.1) p.2)
      (subset_univ _) (bWQ p.1) (Subset.refl _) (aGe p)
      (fLT t p.1.1 p.1.2)
  have aXV (p q : A) (hpq : p ≠ q) :
      aqX (C p) (C q) (c p) (c q) := by
    rcases p with j | p
    · rcases q with l | q
      · exact hGG j l (fun h => hpq (congrArg Sum.inl h))
      · rcases q with q | t
        · exact (kS q.1.1 q.1.2 q.2 j).symm
        · exact (eN2 t j).symm
    · rcases p with p | t
      · rcases q with j | q
        · exact kS p.1.1 p.1.2 p.2 j
        · rcases q with q | s
          · exact lg4 p q (fun h => hpq (congrArg (Sum.inr ∘ Sum.inl) h))
          · exact (ibd s p).symm
      · rcases q with j | q
        · exact eN2 t j
        · rcases q with q | s
          · exact ibd t q
          · exact jys T
              (OpenPartialHomeomorph.refl d6) (subset_univ _) t s
              (fun h => hpq (congrArg (Sum.inr ∘ Sum.inr) h))
  have aQl : (⋃ p : K, E p '' convexHull ℝ (range (e p))) =
      ⋃ i, (B i).carrier := by
    ext x
    simp only [K, E, e, mem_iUnion, Sigma.exists, ← ajc.aLP]
    simp only [ajc.carrier, mem_iUnion]
  have ajC : (⋃ p : A, C p '' convexHull ℝ (range (c p))) =
      ((⋃ j, G j '' convexHull ℝ (range (d j))) ∪ ⋃ i, (B i).carrier) ∪
        T.tobzA.support := by
    simp only [A, C, c, iUnion_sum, Sum.elim_inl, Sum.elim_inr,
      OpenPartialHomeomorph.refl_apply, image_id]
    rw [hcover, aQl, dNN, union_assoc]
  let _ := Fintype.ofFinite A
  let index := Fintype.equivFin A
  refine ⟨Fintype.card A, C ∘ index.symm, c ∘ index.symm,
    fun p => hC _, fun p => hCi _, fun p => bth _, ?_, ?_, ?_⟩
  · intro p q hpq
    exact aXV _ _ (fun h => hpq (index.symm.injective h))
  · rw [← ajC]
    ext x
    constructor
    · rintro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index.symm p, hp⟩
    · rintro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨index p, ?_⟩
      simpa only [Function.comp_apply, index.symm_apply_apply] using hp
  · intro j
    refine ⟨index (Sum.inl j), ?_, ?_⟩
    · simp only [Function.comp_apply, index.symm_apply_apply, C, Sum.elim_inl]
    · simp only [Function.comp_apply, index.symm_apply_apply, c, Sum.elim_inl]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uQc
    {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 d6)
    (F : I → Qa d6 d6)
    (b : I → Qh (Fin 3) ℝ d6)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (cW : ∀ i j, i ≠ j →
      (F i '' convexHull ℝ (range (b i))) ∩ (F j '' convexHull ℝ (range (b j))) ⊆
        frontier (F i '' convexHull ℝ (range (b i))))
    (q : d6) (agu : ∀ i, F i (b i 0) = q)
    {phi : d6 → ℝ} {ell : d6 →L[ℝ] ℝ}
    (jw : HasFDerivAt phi ell q) (hzero : phi q = 0) (hell : ell ≠ 0)
    (wD : ∀ᶠ z in 𝓝 q,
      z ∈ ⋃ i, F i '' convexHull ℝ (range (b i)) ↔ 0 ≤ phi z) :
    (∑ i, au8 g (F i) (b i) 0) = Real.pi := by
  let x (i : I) : d6 := anp (F i) (b i) 0 1
  let y (i : I) : d6 := anp (F i) (b i) 0 2
  have hangle (i : I) : g.agT q (x i) (y i) =
      au8 g (F i) (b i) 0 := by
    change g.agT q (x i) (y i) = g.agT (F i (b i 0)) (x i) (y i)
    exact congrArg (fun p : d6 => g.agT p (x i) (y i)) (agu i).symm
  have hmem (i : I) : q ∈ F i '' convexHull ℝ (range (b i)) :=
    ⟨b i 0, subset_convexHull ℝ _ (mem_range_self 0), agu i⟩
  have hcone (i : I) (w : d6) :
      (∀ k, (b i).coord k ((F i).symm q) = 0 →
        0 < fderiv ℝ (fun z => (b i).coord k ((F i).symm z)) q w) ↔
      ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i := by
    have h := lcG (F i) (b i) (hF i) (hFi i)
      (hsource i) w
    rw [agu] at h
    simpa only [x, y, bzY _ _ (hF i) (hsource i),
      mfderiv_eq_fderiv, TangentSpace] using h
  have asY : ∀ᵐ w : d6, 0 < ell w →
      ∃! i, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i := by
    filter_upwards [uQd F b hF hFi hsource cW
      jw hzero wD] with w hw
    intro ar3
    simpa only [hmem, true_and, hcone] using hw ar3
  have kH (i : I) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
      0 < ell (a • x i + c • y i) :=
    uQe F b hFi hsource jw hzero hell wD
      i (hmem i) _ ((hcone i _).mpr ⟨a, c, ha, hc, rfl⟩)
  have hsum := uIv g q ell hell x y
    (fun i => cPg (F i) (b i) (hF i) (hFi i) (hsource i)
      (by decide : (0 : Fin 3) ≠ 1))
    (fun i => cPg (F i) (b i) (hF i) (hFi i) (hsource i)
      (by decide : (0 : Fin 3) ≠ 2))
    (fun i => by
      rw [hangle]
      exact jlm g (F i) (b i) (hF i) (hFi i) (hsource i) 0)
    kH asY
  simpa only [hangle] using hsum
theorem leR
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qa d6 d6)
    (b : I → Qh (Fin 3) ℝ d6)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (g : RiemannianMetric 2 d6)
    (q : Euler.ali F b)
    {phi : d6 → ℝ} {ell : d6 →L[ℝ] ℝ}
    (jw : HasFDerivAt phi ell q.1) (hzero : phi q.1 = 0) (hell : ell ≠ 0)
    (wD : ∀ᶠ z in 𝓝 q.1, z ∈ ⋃ i, (face i).carrier ↔ 0 ≤ phi z) :
    avo g F b q.1 = Real.pi := by
  classical
  let J := {i : I // q.1 ∈ (face i).carrier}
  have aij (i : J) : ∃! k : Fin 3, F i.1 (b i.1 k) = q.1 :=
    (jlq face F b hsource o7 fq hinj hinter q i.1).mp i.2
  choose k hk ibe using aij
  let c (i : J) := (b i.1).reindex (Equiv.swap 0 (k i))
  have hrange (i : J) : range (c i) = range (b i.1) :=
    (Equiv.swap 0 (k i)).symm.surjective.range_comp (b i.1)
  have agu (i : J) : F i.1 (c i 0) = q.1 := by
    simpa only [c, AffineBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left] using hk i
  have iJ : ∀ᶠ z in 𝓝 q.1, ∀ i, z ∈ (face i).carrier → q.1 ∈ (face i).carrier := by
    rw [eventually_all]
    intro i
    by_cases hi : q.1 ∈ (face i).carrier
    · exact Eventually.of_forall (fun _ _ => hi)
    · filter_upwards [(face i).fF9.isClosed.isOpen_compl.mem_nhds hi] with z hz
      exact fun hm => False.elim (hz hm)
  have ab8 : ∀ᶠ z in 𝓝 q.1,
      z ∈ ⋃ i : J, F i.1 '' convexHull ℝ (range (c i)) ↔ 0 ≤ phi z := by
    filter_upwards [wD, iJ] with z hz dm9
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      apply hz.mp
      refine mem_iUnion.mpr ⟨i.1, ?_⟩
      rwa [hrange, ← o7] at hi
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hz.mpr h)
      refine mem_iUnion.mpr ⟨⟨i, dm9 i hi⟩, ?_⟩
      rwa [hrange, ← o7]
  have hsum := uQc g
    (fun i : J => F i.1) c (fun i => hF i.1) (fun i => hFi i.1)
    (fun i => by rw [hrange]; exact hsource i.1)
    (fun i j hij => by
      rw [hrange, hrange, ← o7, ← o7]
      exact cW i.1 j.1 (fun heq => hij (Subtype.ext heq)))
    q.1 agu jw hzero hell ab8
  let term (i : I) := ∑ v : Fin 3,
    if F i (b i v) = q.1 then au8 g (F i) (b i) v else 0
  have hterm (i : J) : term i.1 = au8 g (F i.1) (c i) 0 := by
    dsimp only [term]
    rw [Finset.sum_eq_single (k i)]
    · rw [if_pos (hk i)]
      simp only [c, jlY, Equiv.symm_swap, Equiv.swap_apply_left]
    · intro v _ hv
      exact if_neg (fun heq => hv (ibe i v heq))
    · simp
  have lg5 (i : {i : I // ¬ q.1 ∈ (face i).carrier}) : term i.1 = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    apply if_neg
    intro heq
    apply i.2
    rw [o7]
    exact ⟨b i.1 v, subset_convexHull ℝ _ (mem_range_self v), heq⟩
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : I => q.1 ∈ (face i).carrier) term
  have hs0 : (∑ i : {i : I // ¬ q.1 ∈ (face i).carrier}, term i.1) = 0 :=
    Finset.sum_eq_zero (fun i _ => lg5 i)
  rw [hs0, add_zero] at hsplit
  have lg6 : (∑ i : J, term i.1) = Real.pi := by
    simpa only [hterm] using hsum
  have ae8 : avo g F b q.1 = ∑ i, term i := by
    unfold avo
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> rfl
  exact ae8.trans (hsplit.symm.trans lg6)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT
theorem uQH
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    (hind : LinearIndependent ℝ
      (![deriv gamma 0, -deriv gamma T] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) (hcompact : Qe (closure U))
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • Poincare.Topology.Plane.Curves.ajJ (deriv gamma t) ∈ U) :
    ∃ (m : ℕ) (C : Fin m → Qa Plane d6)
      (b : Fin m → Qh (Fin 3) ℝ Plane),
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p) (C p).source) ∧
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p).symm (C p).target) ∧
      (∀ p, convexHull ℝ (range (b p)) ⊆ (C p).source) ∧
      (∀ p q, p ≠ q → aqX (C p) (C q) (b p) (b q)) ∧
      (⋃ p, C p '' convexHull ℝ (range (b p))) = closure U := by
  classical
  obtain ⟨H, r, F, positive, d, hr, aSD, _, _, _, _, mJ, aEv, cQ, hF,
    a1D, aBf, uQI, n, c, L, G, f, ell, _, hc, fO, hlast, _,
    B, hB, hsep, hadj, b5G, hcover⟩ :=
    uFY hg hT j6 hinj l7 hind
      hU hV hdisj hfU hfV acX
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let caps (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  let A := ⋃ i, ⋃ (_ : occupied i), caps i
  let R := A ∪ ⋃ i, (B i).carrier
  have hrT : r < T := by linarith
  have j8 (j : Fin (n + 1)) : c j ∈ Icc r (T - r) :=
    ⟨by simpa only [fO] using hc.monotone (Fin.zero_le j),
      by simpa only [hlast] using hc.monotone (Fin.le_last j)⟩
  have jG (i : Fin n) : (B i).akz ⊆ gamma '' Icc 0 T := by
    rw [(hB i).1]
    exact image_mono (Icc_subset_Icc (hr.le.trans (j8 i.castSucc).1)
      ((j8 i.succ).2.trans (sub_le_self T hr.le)))
  have hlocal : ∀ p ∈ closure U ∩ gamma '' Icc 0 T, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ R := by
    rintro p ⟨_, t, ht, rfl⟩
    exact hcover t ht
  choose face n8 hzero hone htwo Q b hQ hQi hsource o7 fq using
    fun i : Bool × Bool => d61 (F i)
      hr (hF i).1 (hF i).2.2.1 (hF i).2.2.2.1
  have iaM : (⋃ i, ⋃ (_ : occupied i), (face i).carrier) = A := by
    simp only [n8]
    rfl
  have aus (i : Bool × Bool) : (face i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) := by
    rw [n8]
    exact (hF i).2.2.2.2.2.2.2.1
  have kJ (i : Bool × Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((face i).boundary 1).map t = H (aey 0 i (0, t * r)) := by
    rw [hone]
    exact (hF i).2.2.2.2.2.1 _ ⟨mul_nonneg ht.1 hr.le,
      mul_le_of_le_one_left hr.le ht.2⟩
  have fL1 (i : Bool × Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((face i).boundary 2).map t = H (aey 0 i (t * r, 0)) := by
    rw [htwo]
    exact (hF i).2.2.2.2.1 _ ⟨mul_nonneg ht.1 hr.le,
      mul_le_of_le_one_left hr.le ht.2⟩
  have ahd (i : Bool × Bool) (t : ℝ) : ((face i).boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)) := by
    rw [hzero, (hF i).2.2.2.2.2.2.1,
      (hF i).2.2.2.2.1 r ⟨hr.le, le_rfl⟩,
      (hF i).2.2.2.2.2.1 r ⟨hr.le, le_rfl⟩]
  have aM4 (i : Bool × Bool) :
      ∃ (C : Qa d6 d6)
        (basis : Qh (Fin 3) ℝ d6),
        Qc (𝓡 2) (𝓡 2) ∞ C C.source ∧
        Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
        convexHull ℝ (range basis) ⊆ C.source ∧
        (face i).carrier = C '' convexHull ℝ (range basis) ∧
        ∀ k, ((face i).boundary k).map = C ∘
          adz (basis (k.succAbove 0)) (basis (k.succAbove 1)) :=
    ⟨Q i, b i, hQ i, hQi i, hsource i, o7 i, fq i⟩
  have hCC := jxN H hr face Q b o7
    fq aus (fun i => by rw [n8]; exact (hF i).2.2.2.2.2.2.2.2)
    cQ kJ fL1
  have uQJ := uQK hr hrT.le
    H F positive mJ aEv (fun i => (hF i).1) (fun i => (hF i).2.2.1)
      (fun i => (hF i).2.2.2.1) (fun i => (hF i).2.2.2.2.1)
      (fun i => (hF i).2.2.2.2.2.1) (fun i => (hF i).2.2.2.2.2.2.1)
      (fun i => (hF i).2.2.2.2.2.2.2.1)
  obtain ⟨_, _, iaS, lfQ, cQ4⟩ := uQJ
  let pieces : Option (Fin n) → Set d6
    | none => A
    | some i => (B i).carrier
  have aiE : (⋃ i, pieces i) = R := by
    ext z
    simp only [pieces, R, mem_iUnion, Option.exists, mem_union]
  have hclosed (i : Option (Fin n)) : IsClosed (pieces i) := by
    cases i with
    | none => exact a1D.isClosed
    | some i => exact (isCompact_iUnion (fun j => ((B i).face j).fF9)).isClosed
  have hsub (i : Option (Fin n)) : pieces i ⊆ closure U := by
    cases i with
    | none => exact aBf
    | some i => exact (hB i).2.2.2.1
  have lfR (i : Option (Fin n)) :
      ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
        (∀ l ∈ lines, Function.Surjective l) ∧
        frontier (pieces i) \ gamma '' Icc 0 T ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
    cases i with
    | none => exact ⟨iaS, lfQ, fun z hz => (cQ4 hz.1).resolve_left hz.2⟩
    | some i =>
      obtain ⟨lines, aRR, cW⟩ := iaw (L i).symm (B i)
      exact ⟨lines, aRR, fun z hz => (cW hz.1).resolve_left
        (fun h => hz.2 (jG i h))⟩
  obtain ⟨lines, aRR, lfS⟩ := Poincare.Topology.Plane.gvZ
    (fun i => frontier (pieces i) \ gamma '' Icc 0 T) lfR
  have cW (i : Option (Fin n)) : frontier (pieces i) ⊆ gamma '' Icc 0 T ∪
      (chartAt d6 (0 : d6)) ⁻¹'
        (⋃ l ∈ lines, {z | l z = 0}) := by
    intro z hz
    by_cases htrace : z ∈ gamma '' Icc 0 T
    · exact Or.inl htrace
    · right
      simpa using lfS (mem_iUnion.mpr ⟨i, hz, htrace⟩)
  obtain ⟨core, lP, _, _, _, dlS, _, _⟩ :=
    iaA (0 : d6)
      hU hcompact (by intro z _; simp) pieces hclosed hsub (subset_of_eq hfU)
      lines aRR cW (by simpa only [aiE] using hlocal)
  have cte : core.tobzA.support = closure (U \ R) := by
    simpa only [aiE, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, image_id] using lP
  have lfT : closure U = R ∪ core.tobzA.support := by
    simpa [aiE] using dlS
  have aQm : (fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
      (fun t : ℝ => H (t * r, 0)) '' Icc 0 1 ⊆ gamma '' Icc 0 T := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · dsimp only
      rw [aEv]
      refine ⟨T - t * r, ?_, rfl⟩
      constructor <;> nlinarith [ht.1, ht.2]
    · dsimp only
      rw [mJ]
      exact ⟨t * r, ⟨mul_nonneg ht.1 hr.le,
        (mul_le_of_le_one_left hr.le ht.2).trans hrT.le⟩, rfl⟩
  obtain ⟨mesh, aIG, _, lfX, lfY⟩ :=
    oG4 H r face positive Q b hQ hQi
      hsource o7 fq aus kJ fL1 ahd
      (fun i => m8.trans (L i).symm) f _ _ _ _ _ _ _ _ B
      aQm (by rw [iaM]; exact subset_union_left)
      (fun i => fun _ hz => Or.inr (mem_iUnion.mpr ⟨i, hz⟩)) jG hlocal core cte
  let cut (j : Fin (n + 1)) := segment ℝ (gamma (c j)) (gamma (c j) + ell • d (c j))
  have hBB := jxL _ _ _ _ _ _ _ _ _ _ B cut
    (fun i => (hB i).2.1) (fun i => (hB i).2.2.1) hsep hadj
  have ahw (i : Fin n) (right : Bool) : ∃ u v : d6,
      ((B i).ajE right).map '' Icc (0 : ℝ) 1 = segment ℝ u v := by
    rw [(B i).aVu]
    cases right
    · exact ⟨_, _, (hB i).2.1⟩
    · exact ⟨_, _, (hB i).2.2.1⟩
  have o9 (i : Fin n) : A ∩ (B i).carrier ⊆ (B i).akV ∪ (B i).ajW := by
    rw [b5G i]
    split_ifs <;> simp
  have uQL : Disjoint U (gamma '' Icc 0 T) := by
    rw [← hfU]
    exact (disjoint_frontier_iff_isOpen.mpr hU).symm
  have lfZ (i : Fin n) (j : Bool × Bool) (hj : occupied j) :
      (face j).carrier ∩ (B i).carrier ⊆ ((face j).boundary 0).map '' Icc (0 : ℝ) 1 := by
    apply uPf H hr hrT face positive
      (by simpa [awP] using cQ (true, true) r ⟨hr.le, le_rfl⟩)
      aus kJ fL1 ahd aM4 j6 hinj mJ aEv (B i)
      uQL ?_ (hB i).2.2.2.2 ?_ ?_ j hj
    · rw [(hB i).1]
      exact image_mono (Icc_subset_Icc (j8 i.castSucc).1 (j8 i.succ).2)
    · simpa only [n8] using uQI.subset
    · simpa only [n8] using o9 i
  let J := {j : Bool × Bool // occupied j}
  have lf0 (j : J) : Q j '' affineSegment ℝ (b j ((0 : Fin 3).succAbove 0))
      (b j ((0 : Fin 3).succAbove 1)) = segment ℝ
        (H (aey 0 j (r, 0))) (H (aey 0 j (0, r))) := by
    rw [← Euler.b9v, ← image_comp, ← fq]
    rw [segment_eq_image]
    apply image_congr
    intro t _
    exact ahd j t
  obtain ⟨m, C, bases, hC, hCi, hCs, hCp, lf1⟩ :=
    lfI _ _ _ _ _ _ _ _ _ _ B
      (fun i => contMDiffOn_iff_contDiffOn.mpr
        (m8.trans (L i).symm).contDiff.contDiffOn)
      (fun i => contMDiffOn_iff_contDiffOn.mpr
        (m8.trans (L i).symm).symm.contDiff.contDiffOn)
      hBB ahw (fun j : J => Q j) (fun j => b j) (fun j => hQ j)
      (fun j => hQi j) (fun j => hsource j)
      (fun j k h => hCC j k (fun he => h (Subtype.ext he)))
      (fun _ => 0) (fun j => H (aey 0 j (r, 0)))
      (fun j => H (aey 0 j (0, r))) lf0
      (by
        intro i j z hz
        apply o9 i
        rw [← o7] at hz
        have bCD : z ∈ caps j := by simpa only [caps, ← n8] using hz.2
        exact ⟨mem_iUnion.mpr ⟨j.1, mem_iUnion.mpr ⟨j.2, bCD⟩⟩, hz.1⟩)
      (by
        intro i j z hz
        rw [← Euler.b9v, ← image_comp, ← fq]
        apply lfZ i j j.2
        exact ⟨(o7 j).symm ▸ hz.2, hz.1⟩)
      mesh (fun t j => lfX j j.2 t) (fun t i p => lfY i t p)
  refine ⟨m, C, bases, hC, hCi, hCs, hCp, ?_⟩
  have aOl : (⋃ j : J, Q j '' convexHull ℝ (range (b j))) = A := by
    ext z
    simp only [J, A, caps, mem_iUnion, Subtype.exists, ← o7, n8]
  rw [lf1, aOl, aIG]
  exact lfT.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT.bWM
open Classical in
theorem lfE
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
    {C : bFA gamma sigma T S U}
    (D : bWM C b)
    (hU : IsOpen U) (hcompact : Qe (closure U))
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) :
    ∃ (A : gv0 C) (original core : vE),
      original.tobzA.support = closure (U \ D.carrier) ∧
      core.tobzA.support = original.tobzA.support ∧
      core.tobzA.caI original.tobzA ∧
      core.tobzA.support ⊆ U ∧
      closure U = D.carrier ∪ core.tobzA.support ∧
      (∀ e i, (if C.positive e then i = (true, true) else i ≠ (true, true)) →
        ∀ t : core.Triangle, aqX
          (OpenPartialHomeomorph.refl d6) (A.coordinates e i)
          (acE core t) (A.basis e i)) ∧
      (∀ i (t : core.Triangle) (j : Fin (D.awF i).rE.interface.count × Bool),
        aqX (OpenPartialHomeomorph.refl d6)
          ((D.awF i).rE.adI j) (acE core t)
          ((D.awF i).rE.aa5 j)) ∧
      ∃ (basis : Qh (Fin 3) ℝ Plane) (cuts : List (Plane →ᵃ[ℝ] ℝ))
        (P : Finset ((vE.single basis basis.ind).ac7 cuts).Vertex → Prop),
        original = ((vE.single basis basis.ind).ac7 cuts).amV P ∧
        original.tobzA.support ⊆ interior (convexHull ℝ (range basis)) := by
  obtain ⟨A⟩ := C.lfz
  obtain ⟨_, original, _, _, bon, lU, dlS, _, fLO⟩ :=
    D.lfo hU hcompact cW
  have hcap (e : Bool) : C.carrier e ⊆ D.carrier := by
    intro p hp
    apply Or.inl
    apply Or.inl
    cases e
    · exact Or.inl hp
    · exact Or.inr hp
  obtain ⟨core, lP, iaI, adJ, aQl⟩ :=
    oGD C.chart C.radius A.face C.positive
      A.coordinates A.basis A.smooth A.yF A.source A.carrier A.boundary
      A.ab0 A.second A.first A.chord
      (fun i => m8.trans (D.awF i).frame)
      (fun i => (D.awF i).graph) (fun i => (D.awF i).left)
      (fun i => (D.awF i).right) (fun i => (D.awF i).left_direction.1)
      (fun i => (D.awF i).left_direction.2) (fun i => (D.awF i).right_direction.1)
      (fun i => (D.awF i).right_direction.2) (fun i => (D.awF i).cfV)
      (fun i => (D.awF i).cfW) (fun i => (D.awF i).rE)
      C.fLM (fun e => by rw [A.fLS]; exact hcap e)
      D.iav (D.iax cW)
      (fun p hp => D.iaz cW p hp.2) original bon
  exact ⟨A, original, core, bon, lP, iaI,
    lP.subset.trans lU, dlS.trans (congrArg (D.carrier ∪ ·) lP.symm),
    adJ, aQl, fLO⟩
end PoincareMT.bWM
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open PoincareMT.Topology.Surface
namespace PoincareMT.b0U
theorem lfu
    {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
    {C : dQC base alpha beta D A B U} (P : b0U C)
    (p q : (i : P.bPf) × (Fin (P.awF i).rE.interface.count × Bool))
    (hpq : p ≠ q) :
    aqX ((P.awF p.1).rE.adI p.2)
      ((P.awF q.1).rE.adI q.2) ((P.awF p.1).rE.aa5 p.2)
      ((P.awF q.1).rE.aa5 q.2) := by
  have h01 (i : Fin P.bWN.chain.count) (j : Fin P.a7B.chain.count) :
      Disjoint (P.bWN.chain.rE i).carrier (P.a7B.chain.rE j).carrier :=
    P.oHF.mono (fun _ hp => mem_iUnion.mpr ⟨i, hp⟩)
      (fun _ hp => mem_iUnion.mpr ⟨j, hp⟩)
  have h02 (i : Fin P.bWN.chain.count) (j : Fin P.a7C.chain.count) :
      Disjoint (P.bWN.chain.rE i).carrier (P.a7C.chain.rE j).carrier :=
    P.oHG.mono (fun _ hp => mem_iUnion.mpr ⟨i, hp⟩)
      (fun _ hp => mem_iUnion.mpr ⟨j, hp⟩)
  have h12 (i : Fin P.a7B.chain.count) (j : Fin P.a7C.chain.count) :
      Disjoint (P.a7B.chain.rE i).carrier (P.a7C.chain.rE j).carrier :=
    P.oHH.mono (fun _ hp => mem_iUnion.mpr ⟨i, hp⟩)
      (fun _ hp => mem_iUnion.mpr ⟨j, hp⟩)
  rcases p with ⟨i | (i | i), p⟩
  · rcases q with ⟨j | (j | j), q⟩
    · exact P.bWN.chain.fLP ⟨i, p⟩ ⟨j, q⟩
        (fun h => hpq (by cases h; rfl))
    · exact bWH.dAS
        (.bx6 P.bWN.chain i) (.bx6 P.a7B.chain j) (h01 i j) p q
    · exact bWH.dAS
        (.bx6 P.bWN.chain i) (.bx6 P.a7C.chain j) (h02 i j) p q
  · rcases q with ⟨j | (j | j), q⟩
    · exact bWH.dAS
        (.bx6 P.a7B.chain i) (.bx6 P.bWN.chain j) (h01 j i).symm p q
    · exact P.a7B.chain.fLP ⟨i, p⟩ ⟨j, q⟩
        (fun h => hpq (by cases h; rfl))
    · exact bWH.dAS
        (.bx6 P.a7B.chain i) (.bx6 P.a7C.chain j) (h12 i j) p q
  · rcases q with ⟨j | (j | j), q⟩
    · exact bWH.dAS
        (.bx6 P.a7C.chain i) (.bx6 P.bWN.chain j) (h02 j i).symm p q
    · exact bWH.dAS
        (.bx6 P.a7C.chain i) (.bx6 P.a7B.chain j) (h12 j i).symm p q
    · exact P.a7C.chain.fLP ⟨i, p⟩ ⟨j, q⟩
        (fun h => hpq (by cases h; rfl))
end PoincareMT.b0U
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology Manifold
open PoincareMT.Topology.Surface aeO
namespace PoincareMT.b0U
variable {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
  {C : dQC base alpha beta D A B U} (P : b0U C)
theorem dQg (j : Fin 3) (i : P.bPf) :
    C.carrier j ∩ (P.awF i).rE.carrier ⊆
      (P.awF i).rE.akV ∪ (P.awF i).rE.ajW := by
  rcases i with i | (i | i)
  · fin_cases j
    · exact P.bWN.dQg 0 (Or.inl rfl) i
    · exact P.bWN.dQg 1 (Or.inr rfl) i
    · intro p hp
      exact (disjoint_left.mp P.lgy (mem_iUnion.mpr ⟨i, hp.2⟩) hp.1).elim
  · fin_cases j
    · exact P.a7B.dQg 0 (Or.inl rfl) i
    · intro p hp
      exact (disjoint_left.mp P.lgz (mem_iUnion.mpr ⟨i, hp.2⟩) hp.1).elim
    · exact P.a7B.dQg 2 (Or.inr rfl) i
  · fin_cases j
    · intro p hp
      exact (disjoint_left.mp P.lgA (mem_iUnion.mpr ⟨i, hp.2⟩) hp.1).elim
    · exact P.a7C.dQg 1 (Or.inl rfl) i
    · exact P.a7C.dQg 2 (Or.inr rfl) i
theorem eNC (j : Fin 3) (i : P.bPf) :
    C.carrier j ∩ (P.awF i).rE.akz ⊆
      {C.chart j (C.radius j, 0), C.chart j (0, C.radius j)} := by
  have hbase (e : Bool) : base (if e then D - C.radius 1 else C.radius 0) ∈
      ({C.chart (if e then 1 else 0) (C.radius (if e then 1 else 0), 0),
        C.chart (if e then 1 else 0) (0, C.radius (if e then 1 else 0))} :
          Set d6) := by
    cases e
    · exact Or.inl (C.c0e 0 (C.radius 0)).symm
    · exact Or.inl (C.c0e 1 (C.radius 1)).symm
  have aal (e : Bool) : alpha (if e then A - C.radius 2 else C.radius 0) ∈
      ({C.chart (if e then 2 else 0) (C.radius (if e then 2 else 0), 0),
        C.chart (if e then 2 else 0) (0, C.radius (if e then 2 else 0))} :
          Set d6) := by
    cases e
    · exact Or.inr (C.c0f 0 (C.radius 0)).symm
    · exact Or.inl (C.c0e 2 (C.radius 2)).symm
  have aam (e : Bool) : beta (if e then B - C.radius 2 else C.radius 1) ∈
      ({C.chart (if e then 2 else 1) (C.radius (if e then 2 else 1), 0),
        C.chart (if e then 2 else 1) (0, C.radius (if e then 2 else 1))} :
          Set d6) := by
    cases e
    · exact Or.inr (C.c0f 1 (C.radius 1)).symm
    · exact Or.inr (C.c0f 2 (C.radius 2)).symm
  have aYT (j : Fin 3) (hj : j = 0 ∨ j = 1) (i : Fin P.bWN.chain.count) :=
    P.bWN.eNC (by
      intro e
      cases e
      · exact hbase false
      · exact hbase true) j hj i
  have kMD (j : Fin 3) (hj : j = 0 ∨ j = 2) (i : Fin P.a7B.chain.count) :=
    P.a7B.eNC (by
      intro e
      cases e
      · exact aal false
      · exact aal true) j hj i
  have oHI (j : Fin 3) (hj : j = 1 ∨ j = 2) (i : Fin P.a7C.chain.count) :=
    P.a7C.eNC (by
      intro e
      cases e
      · exact aam false
      · exact aam true) j hj i
  have jG (i : P.bPf) : (P.awF i).rE.akz ⊆ (P.awF i).rE.carrier :=
    fun _ hp => (P.awF i).rE.aoL.frontier_subset
      ((P.awF i).rE.b9t (Or.inl (Or.inl (Or.inl hp))))
  rcases i with i | (i | i)
  · fin_cases j
    · exact aYT 0 (Or.inl rfl) i
    · exact aYT 1 (Or.inr rfl) i
    · intro p hp
      exact (disjoint_left.mp P.lgy
        (mem_iUnion.mpr ⟨i, jG (.inl i) hp.2⟩) hp.1).elim
  · fin_cases j
    · exact kMD 0 (Or.inl rfl) i
    · intro p hp
      exact (disjoint_left.mp P.lgz
        (mem_iUnion.mpr ⟨i, jG (.inr (.inl i)) hp.2⟩) hp.1).elim
    · exact kMD 2 (Or.inr rfl) i
  · fin_cases j
    · intro p hp
      exact (disjoint_left.mp P.lgA
        (mem_iUnion.mpr ⟨i, jG (.inr (.inr i)) hp.2⟩) hp.1).elim
    · exact oHI 1 (Or.inl rfl) i
    · exact oHI 2 (Or.inr rfl) i
theorem lfG (i : P.bPf) :
    (P.awF i).rE.carrier \ (P.awF i).rE.akz ⊆ U := by
  rcases i with i | (i | i)
  · exact P.bWN.chain.cQP i
  · exact P.a7B.chain.cQP i
  · exact P.a7C.chain.cQP i
theorem lfH (hU : IsOpen U) (F : gwa C)
    (e : Fin 3) (j : Bool × Bool)
    (hj : if C.positive e then j = (true, true) else j ≠ (true, true)) (i : P.bPf) :
    (F.face e j).carrier ∩ (P.awF i).rE.carrier ⊆
      ((F.face e j).boundary 0).map '' Icc (0 : ℝ) 1 := by
  apply lcE (C.chart e) (C.radius_pos e)
    (F.face e) (C.positive e) ?_ (F.ab0 e) (F.second e) (F.first e) (F.chord e)
    (fun j => ⟨F.coordinates e j, F.basis e j, F.smooth e j, F.yF e j,
      F.source e j, F.carrier e j, F.boundary e j⟩)
    (P.awF i).rE (disjoint_frontier_iff_isOpen.mpr hU).symm (P.lfG i)
    (C.fLM e) ?_ ?_ j hj
  · simpa only [awP, if_true, Prod.fst_zero, Prod.snd_zero, add_zero] using
      C.d7g e (true, true) (C.radius e) ⟨(C.radius_pos e).le, le_rfl⟩
  · rintro p ⟨(⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩), hp⟩
    · apply P.eNC e i ⟨?_, hp⟩
      change C.chart e (0, t * C.radius e) ∈ C.carrier e
      rw [C.c0f]
      exact C.jxO e _ ⟨mul_nonneg ht.1 (C.radius_pos e).le,
        mul_le_of_le_one_left (C.radius_pos e).le ht.2⟩
    · apply P.eNC e i ⟨?_, hp⟩
      change C.chart e (t * C.radius e, 0) ∈ C.carrier e
      rw [C.c0e]
      exact C.lfF e _ ⟨mul_nonneg ht.1 (C.radius_pos e).le,
        mul_le_of_le_one_left (C.radius_pos e).le ht.2⟩
  · rw [F.fLS]
    exact P.dQg e i
end PoincareMT.b0U
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT.b0U
open Classical in
theorem lfE
    {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
    {C : dQC base alpha beta D A B U} (P : b0U C)
    (hU : IsOpen U) (hcompact : Qe (closure U))
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B)) :
    ∃ (F : gwa C) (original core : vE),
      original.tobzA.support = closure (U \ P.carrier) ∧
      core.tobzA.support = original.tobzA.support ∧
      core.tobzA.caI original.tobzA ∧
      core.tobzA.support ⊆ U ∧
      closure U = P.carrier ∪ core.tobzA.support ∧
      (∀ e i, (if C.positive e then i = (true, true) else i ≠ (true, true)) →
        ∀ t : core.Triangle, aqX
          (OpenPartialHomeomorph.refl d6) (F.coordinates e i)
          (acE core t) (F.basis e i)) ∧
      (∀ i (t : core.Triangle) (j : Fin (P.awF i).rE.interface.count × Bool),
        aqX (OpenPartialHomeomorph.refl d6)
          ((P.awF i).rE.adI j) (acE core t)
          ((P.awF i).rE.aa5 j)) ∧
      ∃ (basis : Qh (Fin 3) ℝ Plane) (cuts : List (Plane →ᵃ[ℝ] ℝ))
        (Q : Finset ((vE.single basis basis.ind).ac7 cuts).Vertex → Prop),
        original = ((vE.single basis basis.ind).ac7 cuts).amV Q ∧
        original.tobzA.support ⊆ interior (convexHull ℝ (range basis)) := by
  obtain ⟨F⟩ := C.lfz
  obtain ⟨_, original, _, _, bon, lU, aMW, _, fLO⟩ :=
    P.lfo hU hcompact cW
  have hcap (e : Fin 3) : C.carrier e ⊆ P.carrier :=
    (subset_iUnion (fun j => C.carrier j) e).trans subset_union_left
  obtain ⟨core, lP, iaI, adJ, aQl⟩ :=
    oGD C.chart C.radius F.face C.positive
      F.coordinates F.basis F.smooth F.yF F.source F.carrier F.boundary
      F.ab0 F.second F.first F.chord
      (fun i => m8.trans (P.awF i).frame)
      (fun i => (P.awF i).graph) (fun i => (P.awF i).left)
      (fun i => (P.awF i).right) (fun i => (P.awF i).left_direction.1)
      (fun i => (P.awF i).left_direction.2) (fun i => (P.awF i).right_direction.1)
      (fun i => (P.awF i).right_direction.2) (fun i => (P.awF i).cfV)
      (fun i => (P.awF i).cfW) (fun i => (P.awF i).rE)
      C.fLM (fun e => by rw [F.fLS]; exact hcap e)
      P.iav (P.iax cW)
      (fun p hp => P.iaz cW p hp.2) original bon
  exact ⟨F, original, core, bon, lP, iaI,
    lP.subset.trans lU, aMW.trans (congrArg (P.carrier ∪ ·) lP.symm),
    adJ, aQl, fLO⟩
end PoincareMT.b0U
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem v52
    (P : aXn.{u})
    (hcompact : ∃ b1O : ℝ, 0 < b1O ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ b1O →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qg (Qd ℝ (Fin 3)) M]
            [Qi (𝓡 3) ∞ M] [Qf M] [Qk M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Ql M],
            ∀ K : oz 3 M, ¬ aWx K →
              Qe (Set.univ : Set M) →
              (∀ t : ℝ, t ≤ 0 → bTx K t) →
                cbz K epsilon C) :
    c1V.{u} := by
  classical
  obtain ⟨ec, hec, hcompact⟩ := hcompact
  obtain ⟨en, hen, amp⟩ := v7D P
  obtain ⟨_, _, hderiv⟩ := lDI P
  apply waJ P
  refine ⟨min ec en, lt_min hec hen, ?_⟩
  intro epsilon hepsilon cQ
  obtain ⟨Cc, hCc, hcompact⟩ :=
    hcompact epsilon hepsilon (cQ.le.trans (min_le_left _ _))
  obtain ⟨Cn, hCn, amp⟩ :=
    amp epsilon hepsilon (cQ.le.trans (min_le_right _ _))
  refine ⟨max Cc Cn, hCc.trans_le (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aLq mo
  obtain ⟨_, _, _, hscalar⟩ := hderiv K
  by_cases hc : Qe (Set.univ : Set M)
  · exact (hcompact K aLq hc mo).bkZ hCc (le_max_left _ _)
      (fun x => (hscalar 0 le_rfl x).1)
  · exact (amp K hc (mo 0 le_rfl)).bkZ hCn (le_max_right _ _)
      (fun x => (hscalar 0 le_rfl x).1)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wbI
    (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qg (Qd ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
            [Qf M] [Qk M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [Ql M]
            (K : oz 3 M),
            ¬ Qe (univ : Set M) → aRm K →
            ∀ p : M, (∃ N : amh K 0 epsilon, N.center = p) ∨
              eSn K epsilon C p := by
  classical
  obtain ⟨bSK, hP, mo⟩ :=
    pcW P.fjP
  refine ⟨min bSK (1 / 400), lt_min hP (by norm_num), min_le_right _ _, ?_⟩
  intro epsilon hepsilon hε
  have cQ : epsilon ≤ 1 / 200 := (hε.trans (min_le_right _ _)).trans (by norm_num)
  have kF : epsilon < 1 / 2 := cQ.trans_lt (by norm_num)
  obtain ⟨lD7, CP, hdP, wbJ, hCP, lD8⟩ :=
    mo epsilon hepsilon (hε.trans (min_le_left _ _))
  obtain ⟨jKT, CT, hdT, lD9, hCT, lEa⟩ :=
    wbK P epsilon hepsilon cQ
  refine ⟨max CP CT, hCP.trans_le (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp hno p
  have inB {delta C : ℝ} (hd : 0 < delta) (hde : delta < epsilon)
      (hC : C ≤ max CP CT) (A : nJ (K.flow.metric 0))
      (hA : A.epsilon = epsilon) (hAC : A.aan = C)
      (hcover : ∀ x : M, x ∉ A.core →
        ∃ N : amh K 0 delta, N.center = x) :
      (∃ N : amh K 0 epsilon, N.center = p) ∨
        eSn K epsilon (max CP CT) p := by
    by_cases hp : p ∈ A.core
    · exact Or.inr ⟨delta, hd, hde, A, hA, hAC.trans_le hC, hp, hcover⟩
    · obtain ⟨N, hN⟩ := hcover p hp
      exact Or.inl ⟨aFB.Positive.jKc N hde.le kF, hN⟩
  rcases P.dDf.gCA K with
      hpos | aaW | bLX | d97
  · obtain ⟨A, hA, hAC, _, _, _, hcover⟩ := lD8 K amp (hpos 0 le_rfl)
    exact inB hdP (by linarith) (le_max_left _ _) A hA hAC hcover
  · obtain ⟨model⟩ := aaW
    exact Or.inl (model.gCD le_rfl hepsilon kF p)
  · exact (hno.imB bLX).elim
  · obtain ⟨model⟩ := d97
    obtain ⟨A, hA, hAC, _, _, _, hcover⟩ := lEa K model 0 le_rfl
    exact inB hdT lD9 (le_max_right _ _) A hA hAC hcover
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wge
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qg (Qd ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
            [Qf M] [Qk M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [Ql M]
            (K : oz 3 M),
            ¬ Qe (univ : Set M) → aRm K →
            ∀ p : M, (∃ N : amh K 0 epsilon, N.center = p) ∨
              eSn K epsilon C p := by
  classical
  obtain ⟨bSK, hP, mo⟩ :=
    pcW P.fjP
  refine ⟨min bSK (1 / 400), lt_min hP (by norm_num), min_le_right _ _, ?_⟩
  intro epsilon hepsilon hε
  have cQ : epsilon ≤ 1 / 200 := (hε.trans (min_le_right _ _)).trans (by norm_num)
  have kF : epsilon < 1 / 2 := cQ.trans_lt (by norm_num)
  obtain ⟨lD7, CP, hdP, wbJ, hCP, lD8⟩ :=
    mo epsilon hepsilon (hε.trans (min_le_left _ _))
  obtain ⟨jKT, CT, hdT, lD9, hCT, lEa⟩ :=
    wgd P epsilon hepsilon cQ
  refine ⟨max CP CT, hCP.trans_le (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp hno p
  have inB {delta C : ℝ} (hd : 0 < delta) (hde : delta < epsilon)
      (hC : C ≤ max CP CT) (A : nJ (K.flow.metric 0))
      (hA : A.epsilon = epsilon) (hAC : A.aan = C)
      (hcover : ∀ x : M, x ∉ A.core →
        ∃ N : amh K 0 delta, N.center = x) :
      (∃ N : amh K 0 epsilon, N.center = p) ∨
        eSn K epsilon (max CP CT) p := by
    by_cases hp : p ∈ A.core
    · exact Or.inr ⟨delta, hd, hde, A, hA, hAC.trans_le hC, hp, hcover⟩
    · obtain ⟨N, hN⟩ := hcover p hp
      exact Or.inl ⟨aFB.Positive.jKc N hde.le kF, hN⟩
  rcases lCw P K with hpos | aaW | bLX | d97
  · obtain ⟨A, hA, hAC, _, _, _, hcover⟩ := lD8 K amp (hpos 0 le_rfl)
    exact inB hdP (by linarith) (le_max_left _ _) A hA hAC hcover
  · obtain ⟨model⟩ := aaW
    exact Or.inl (model.gCD le_rfl hepsilon kF p)
  · exact (hno.imB bLX).elim
  · obtain ⟨model⟩ := d97
    obtain ⟨A, hA, hAC, _, _, _, hcover⟩ := lEa K model 0 le_rfl
    exact inB hdT lD9 (le_max_right _ _) A hA hAC hcover
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wdi
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
          ∀ {M : Type u} [Qb M]
            [Qg (Qd ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
            [Qf M] [Qk M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [Ql M]
            (K : oz 3 M),
            ¬ aWx K → Qe (univ : Set M) →
            aRm K →
            (∀ x : M, au4 (K.flow.metric 0) univ <
              D * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)) ∨
            (∀ p : M,
              (∃ N : amh K 0 epsilon, N.center = p) ∨
              (∃ A : nJ (K.flow.metric 0),
                A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core)) := by
  classical
  obtain ⟨l8, hε₀, cQ, eSo⟩ := wgo P
  obtain ⟨kappa, aaS, hnc⟩ := P.boU
  refine ⟨l8, hε₀, cQ, ?_⟩
  intro epsilon hepsilon hε
  obtain ⟨C, D, hC, hD, abo⟩ := eSo epsilon hepsilon hε kappa aaS
  obtain ⟨B, hB, hbound⟩ := peW P hD.le
  refine ⟨C, B, hC, hB, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aLq hcompact hno
  by_cases fj8 : ∃ p : M,
      Real.sqrt ((K.flow.connection 0).aF p) *
        au4 (K.flow.metric 0) univ ≤ D
  · obtain ⟨p, hp⟩ := fj8
    exact Or.inl (hbound K p aLq hcompact hp)
  · exact Or.inr (fun p => abo K p (hnc K aLq) hcompact hno
      (lt_of_not_ge (fun hp => fj8 ⟨p, hp⟩)))
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ql M]
noncomputable def pdv
    (K : oz 3 M) {epsilon C : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) (hC : 0 < C)
    (hcover : ∀ p : M,
      (∃ N : amh K 0 epsilon, N.center = p) ∨
      (∃ A : nJ (K.flow.metric 0),
        A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core)) :
    avV (K.flow.metric 0) where
  epsilon := epsilon
  epsilon_pos := hepsilon
  bIU := 1 / 200
  cgC := by norm_num
  ca8 := le_rfl
  aBZ := cQ
  aan := C
  axN := hC
  X := univ
  bho := isConnected_univ
  vP := range (fun N : amh K 0 epsilon => N.adU)
  caps := {A | A.epsilon = epsilon ∧ A.aan ≤ C}
  cAT := by
    intro p _
    rcases hcover p with ⟨N, hN⟩ | ⟨A, hA, hAC, hp⟩
    · exact Or.inl ⟨N.adU, mem_range_self N, N.bhz.trans hN⟩
    · exact Or.inr ⟨A, ⟨hA, hAC⟩, hp⟩
  aR8 := by
    rintro N ⟨E, rfl⟩
    exact E.aZU
  aPS := fun _ hA => hA.1
  bFU := fun _ hA => hA.2
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Ql M]
theorem fjJ.bkZ
    {K : oz 3 M} {epsilon C C' : ℝ}
    (N : fjJ K epsilon C) (hC : C ≤ C') :
    fjJ K epsilon C' := by
  cases N with
  | iG iG => exact .iG iG
  | capped iG => exact .capped (iG.bkZ hC)
theorem lCn.v6r
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∀ {M : Type u} [Qb M]
          [Qg (Qd ℝ (Fin 3)) M]
          [Qi (𝓡 3) ∞ M] [Qf M] [Qk M]
          [T2Space M] [T3Space M] [SecondCountableTopology M]
          [Ql M],
          ∀ K : oz 3 M,
            ¬ Qe (Set.univ : Set M) →
            bfV K →
            Nonempty (fjJ K epsilon 1) := by
  obtain ⟨l8, hpos, cQ, ap3⟩ :=
    aFB.v6p P
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon hepsilon hle M i1 i2 i3 i4 i5 i6 i7 i8 i9 K amp C
  have kF : epsilon < 1 / 2 := by linarith
  obtain ⟨iG⟩ := ap3 K le_rfl hepsilon hle amp
    (fun x => C.gCD le_rfl hepsilon kF x)
  exact ⟨fjJ.iG iG⟩
theorem lCn
    (P : aJL.{u}) :
    ∃ a9d : ℝ, 0 < a9d ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ a9d →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ {M : Type u} [Qb M]
            [Qg (Qd ℝ (Fin 3)) M]
            [Qi (𝓡 3) ∞ M] [Qf M] [Qk M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Ql M],
            ∀ K : oz 3 M,
              ¬ Qe (Set.univ : Set M) →
              aRm K →
              Nonempty (fjJ K epsilon C₀) := by
  obtain ⟨avU, hS, _, sphere⟩ :=
    lCn.v6r P
  obtain ⟨bSK, hP, positive⟩ := v6s P
  obtain ⟨fLu, hQ, _, twisted⟩ := v6t P
  refine ⟨min avU (min bSK fLu), lt_min hS (lt_min hP hQ), ?_⟩
  intro epsilon hepsilon cQ
  have bu8 : epsilon ≤ avU := cQ.trans (min_le_left _ _)
  have etS : epsilon ≤ bSK :=
    (cQ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have gCE : epsilon ≤ fLu :=
    (cQ.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨CP, hCP, positive⟩ := positive epsilon hepsilon etS
  obtain ⟨CQ, hCQ, twisted⟩ := twisted epsilon hepsilon gCE
  refine ⟨max 1 (max CP CQ), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp bLX
  rcases lCw P K with hpos | aaW | ad7 | d97
  · obtain ⟨iG⟩ := positive K amp (hpos 0 le_rfl)
    exact ⟨.capped (iG.bkZ
      ((le_max_left CP CQ).trans (le_max_right _ _)))⟩
  · obtain ⟨model⟩ := aaW
    obtain ⟨conclusion⟩ := sphere epsilon hepsilon bu8 K amp model
    exact ⟨conclusion.bkZ (le_max_left _ _)⟩
  · exact (bLX.imB ad7).elim
  · obtain ⟨model⟩ := d97
    obtain ⟨iG⟩ := twisted K model
    exact ⟨.capped (iG.bkZ
      ((le_max_right CP CQ).trans (le_max_right _ _)))⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
open PoincareMT.d9
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
private theorem vp8
    (H : adv E) {k : ℕ}
    (T : aqf (H.segment k)) {i : ℤ}
    (_hi : i ∈ (T.chain.shape.active)) :
    T.chain.b9 i = (T.list.node i).2 := by
  rw [T.ePW]
  exact T.list.etE i
private theorem oVF
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) {k : ℕ} {i : ℤ}
    {delta : ℝ}
    (_hi : i ∈ (T k).chain.shape.active)
    {x y : (T k).aeb}
    (hy : y ∈ (H.aAj T k).ball x (delta / 48)) :
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).edist
        x.1 y.1 <
      ENNReal.ofReal
        ((delta / 48) / Real.sqrt
          ((E (k + H.shift)).flow.scalar
            ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩)) := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hball : (H.aAj T k).edist x y < ENNReal.ofReal (delta / 48) := hy
  have aEL : (H.aBk k).edist x.1 y.1 ≤
      (H.aAj T k).edist x y := by
    rw [aAj, a2Z] at hball ⊢
    exact RiemannianMetric.bqQ
      (H.aBk k) (T k).aeb x.1 y.1
  have hnorm : (H.aBk k).edist x.1 y.1 <
      ENNReal.ofReal (delta / 48) := aEL.trans_lt hball
  have hhom := M13.b0d
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    (H.aBk k) (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
    (M13.aNS _ Q hQ) x.1 y.1
  have hprod : ENNReal.ofReal (Real.sqrt Q) *
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).edist x.1 y.1 <
      ENNReal.ofReal (delta / 48) := by
    rw [← hhom]
    exact hnorm
  by_contra hnot
  have hge : ENNReal.ofReal ((delta / 48) / Real.sqrt Q) ≤
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).edist x.1 y.1 :=
    le_of_not_gt hnot
  have hmul := mul_le_mul_left hge (ENNReal.ofReal (Real.sqrt Q))
  have hreal : Real.sqrt Q * ((delta / 48) / Real.sqrt Q) = delta / 48 := by
    field_simp
  have hmul' : ENNReal.ofReal (delta / 48) ≤
      ENNReal.ofReal (Real.sqrt Q) *
        ENNReal.ofReal ((delta / 48) / Real.sqrt Q) := by
    rw [← ENNReal.ofReal_mul (le_of_lt yT), hreal]
  exact (not_lt_of_ge (hmul'.trans (by simpa [mul_comm] using hmul))) hprod
theorem vp0 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 →
        ∀ {A1 delta : ℝ} {k : ℕ}
          (x : H.aJJ T A1 k) {i : ℤ},
          i ∈ (T k).chain.shape.active →
          (x : (T k).aeb).val ∈ ((T k).chain.b9 i).carrier →
          |(((T k).chain.b9 i).dD
              (x : (T k).aeb).val).2| ≤
            3 * ((T k).chain.b9 i).epsilon⁻¹ / 4 →
          0 < delta →
          delta / 48 ≤ H.baG T k i →
          oVE H T (A1 := A1) (delta := delta) k x := by
  obtain ⟨avU, aAO, cAS, hS⟩ :=
    iG.fhs.{u} (delta := 1 / 100) (by norm_num)
  let l8 := min (1 / 200 : ℝ) avU
  refine ⟨l8, lt_min (by norm_num) aAO, min_le_left _ _, ?_⟩
  intro epsilon C A E H T cQ A1 delta k x i hi hx aiw hdelta jg
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  let N := (T k).chain.b9 i
  have hN : N.epsilon = epsilon := by
    dsimp [N]
    exact (T k).chain.aaX i hi
  have aY0 : N.epsilon ≤ avU := by
    rw [hN]
    exact cQ.trans (min_le_right _ _)
  have cak : N = ((T k).list.node i).2 := vp8 H (T k) hi
  have bvy : delta / 48 ≤ Real.sqrt Q * N.scale := by
    simpa only [baG, cak] using jg
  have jDT : |(N.dD (x : (T k).aeb).val).2| ≤
      3 * N.epsilon⁻¹ / 4 := by
    simpa only [N] using aiw
  have hball : (H.aAj T k).ball (x : (T k).aeb) (delta / 48) ⊆
      (Subtype.val : (T k).aeb → _) ⁻¹' N.carrier := by
    intro y hy
    have hxy := oVF H T hi hy
    have hr : 0 < N.epsilon⁻¹ / 8 := by
      exact div_pos (inv_pos.mpr N.epsilon_pos) (by norm_num)
    have aby : N.epsilon⁻¹ / 8 < N.epsilon⁻¹ -
        |(N.dD (x : (T k).aeb).val).2| := by
      have vp9 : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
      have ae3o := jDT
      nlinarith
    have hroot : (1 / 2 : ℝ) < Real.sqrt (1 - N.epsilon) := by
      have hnonneg : 0 ≤ 1 - N.epsilon := by
        have : N.epsilon ≤ (1 / 200 : ℝ) := aY0.trans cAS
        linarith
      have aek : (Real.sqrt (1 - N.epsilon)) ^ 2 = 1 - N.epsilon :=
        Real.sq_sqrt hnonneg
      have hpos : 0 < Real.sqrt (1 - N.epsilon) := Real.sqrt_pos.mpr (by linarith)
      nlinarith
    have xg : 1 < Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ / 8) := by
      have vp9 : 200 ≤ N.epsilon⁻¹ := by
        have vqa : N.epsilon ≤ (1 / 200 : ℝ) := aY0.trans cAS
        have hinv : (1 / 200 : ℝ)⁻¹ ≤ N.epsilon⁻¹ :=
          (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 200) N.epsilon_pos).2 vqa
        norm_num at hinv ⊢
        exact hinv
      nlinarith
    have ap3 : delta / 48 <
        Real.sqrt Q * (N.scale * Real.sqrt (1 - N.epsilon) *
          (N.epsilon⁻¹ / 8)) := by
      have hnonneg : 0 ≤ Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ / 8) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right bvy hnonneg
      have hstrict : delta / 48 < (delta / 48) *
          (Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ / 8)) := by
        nlinarith
      calc
        delta / 48 < (delta / 48) *
            (Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ / 8)) := hstrict
        _ ≤ (Real.sqrt Q * N.scale) *
            (Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ / 8)) := hmul
        _ = Real.sqrt Q * (N.scale * Real.sqrt (1 - N.epsilon) *
            (N.epsilon⁻¹ / 8)) := by ring
    apply vqb N (x := (x : (T k).aeb).val)
      (y := y.val) hx hr aby
    have vqc : 0 ≤ Real.sqrt Q := (Real.sqrt_pos.mpr hQ).le
    have hleft : ENNReal.ofReal (Real.sqrt Q) *
        ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).edist
          (x : (T k).aeb).val y.val <
        ENNReal.ofReal (delta / 48) := by
      have hxy := oVF H T hi hy
      have abK := ENNReal.mul_lt_mul_left
        (a := ENNReal.ofReal (Real.sqrt Q))
        (b := ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).edist
          (x : (T k).aeb).val y.val)
        (c := ENNReal.ofReal ((delta / 48) / Real.sqrt Q))
        (ENNReal.ofReal_pos.mpr yT).ne' ENNReal.ofReal_ne_top hxy
      calc
        ENNReal.ofReal (Real.sqrt Q) *
            ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).edist
              (x : (T k).aeb).val y.val <
            ENNReal.ofReal (Real.sqrt Q) *
              ENNReal.ofReal ((delta / 48) / Real.sqrt Q) := by
          simpa [mul_comm] using abK
        _ = ENNReal.ofReal (delta / 48) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
          field_simp
    have hprod : ENNReal.ofReal (Real.sqrt Q) *
        ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
          (N.epsilon⁻¹ / 8)) > ENNReal.ofReal (delta / 48) := by
      rw [← ENNReal.ofReal_mul vqc]
      have vqd : 0 < N.scale * Real.sqrt (1 - N.epsilon) *
          (N.epsilon⁻¹ / 8) := by
        exact mul_pos (mul_pos N.iO (by linarith [hroot])) hr
      have vqe : 0 < Real.sqrt Q *
          (N.scale * Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ / 8)) :=
        mul_pos yT vqd
      exact (ENNReal.ofReal_lt_ofReal_iff vqe).mpr ap3
    by_contra hnot
    have hge : ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
        (N.epsilon⁻¹ / 8)) ≤
        ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).edist
          (x : (T k).aeb).val y.val := le_of_not_gt hnot
    exact (not_lt_of_ge (by
      simpa [mul_comm] using
        (mul_le_mul_left hge (ENNReal.ofReal (Real.sqrt Q)))))
      (hleft.trans hprod)
  have aHs : ∀ y ∈ (Subtype.val : (T k).aeb → _) ⁻¹' N.carrier,
      |H.baG T k i ^ 2 *
          (H.bCP T k).aF y - 1| < (1 / 100 : ℝ) := by
    intro y hy
    have hyN : y.val ∈ N.carrier := hy
    have h := hS ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
      ((E (k + H.shift)).flow.connection (E (k + H.shift)).time) N aY0
      y.val hyN
    change |N.scale ^ 2 * (E (k + H.shift)).flow.scalar
        ⟨(E (k + H.shift)).time, y.val⟩ - 1| < (1 / 100 : ℝ) at h
    have hscalar := H.etH T k y
    have aiA := H.b57 k y.val
    have lqd : H.baG T k i = Real.sqrt Q * N.scale := by
      simp only [baG, cak, Q]
    rw [lqd, hscalar, aiA]
    change |(Real.sqrt Q * N.scale) ^ 2 *
        ((E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, y.val⟩ / Q) - 1| < (1 / 100 : ℝ)
    have hcancel : (Real.sqrt Q * N.scale) ^ 2 *
        ((E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, y.val⟩ / Q) =
        N.scale ^ 2 * (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, y.val⟩ := by
      rw [mul_pow, Real.sq_sqrt hQ.le]
      field_simp [hQ.ne']
    rw [hcancel]
    exact h
  refine ⟨i, hi, hx, aiw, jg, hball, aHs⟩
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vlB (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (k : ℕ)
    (x y : H.aJJ T A1 k) (r : ℝ)
    (hy : y ∈ (H.apK T A1 k).ball x
      (Real.sqrt ((E (k + H.shift)).flow.scalar
        ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) * r)) :
    y.val.val ∈ ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).ball
      x.val.val r := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have h₁ : (H.aBk k).edist x.val.val y.val.val ≤
      (H.aAj T k).edist x.val y.val := by
    rw [aAj, a2Z]
    exact RiemannianMetric.bqQ _ _ _ _
  have h₂ : (H.aAj T k).edist x.val y.val ≤
      (H.apK T A1 k).edist x y := by
    rw [apK, a2Z]
    exact RiemannianMetric.bqQ _ _ _ _
  have hnormal : y.val.val ∈ (H.aBk k).ball x.val.val
      (Real.sqrt Q * r) := (h₁.trans h₂).trans_lt hy
  have hball := M13.homothety_ball_image
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    (H.aBk k) (Diffeomorph.refl (𝓡 3) _ ∞) Q
    (H.aez k) (M13.aNS _ Q (H.aez k))
    x.val.val r
  have bkM :
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).ball x.val.val r =
        (H.aBk k).ball x.val.val (Real.sqrt Q * r) := by
    simpa using hball
  rwa [← bkM] at hnormal
set_option maxHeartbeats 1600000 in
theorem vlj
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ (A1 : ℝ) (hA1 : 0 < A1) (phi : ℕ → ℕ)
          (G : asG
            (fun k => H.apK T A1 (phi k))
            (fun k => H.aAk T A1 hA1 (phi k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          let i := fun k => phi (G.subsequence k)
          let Q := fun k => (E (i k + H.shift)).flow.scalar
            ⟨(E (i k + H.shift)).time, (E (i k + H.shift)).basepoint⟩
          ∀ (D₀ : aO G.adP) (q : G.f9.carrier),
            ∃ J : ∀ k, zS
                (E (i k + H.shift)).flow (E (i k + H.shift)).time epsilon,
              (∀ k, (J k).center = (G.embedding k q).val.val) ∧
              0 < (D₀.aF q)⁻¹ ∧
              Tendsto (fun k => Q k * (J k).scale ^ 2) atTop
                (𝓝 (D₀.aF q)⁻¹) ∧
              ∃ r : ℝ, 0 < r ∧
                closedBall (extChartAt (𝓡 3) q q) (2 * r) ⊆
                  (extChartAt (𝓡 3) q).target ∧
                ∀ᶠ k in atTop,
                  (D₀.aF q)⁻¹ / 2 ≤ Q k * (J k).scale ^ 2 ∧
                  Q k * (J k).scale ^ 2 ≤ 2 * (D₀.aF q)⁻¹ ∧
                  (extChartAt (𝓡 3) q).symm ''
                    closedBall (extChartAt (𝓡 3) q q) (2 * r) ⊆ G.exhaustion k ∧
                  ∀ z ∈ closedBall (extChartAt (𝓡 3) q q) (2 * r),
                    (G.embedding k ((extChartAt (𝓡 3) q).symm z)).val.val ∈
                      ((E (i k + H.shift)).flow.metric (E (i k + H.shift)).time).ball
                        (J k).center ((J k).scale * (epsilon⁻¹ / 16)) := by
  classical
  obtain ⟨l8, hpos, cQ, aSb⟩ :=
    oUr P
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 phi G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let (k : ℕ) : PreconnectedSpace (H.aJJ T A1 (phi k)) :=
    (H.oTU T A1 hA1 (phi k)).toPreconnectedSpace
  let i := fun k => phi (G.subsequence k)
  let Q := fun k => (E (i k + H.shift)).flow.scalar
    ⟨(E (i k + H.shift)).time, (E (i k + H.shift)).basepoint⟩
  dsimp only
  intro D₀ q
  obtain ⟨J, hcenter, ha, hconv, hbounds⟩ :=
    aSb H T hepsilon A1 hA1 phi G D₀ q
  let a := (D₀.aF q)⁻¹
  have oQ : 0 < epsilon := (J 0).epsilon_pos
  let rho := Real.sqrt (a / 2) * (epsilon⁻¹ / 16)
  have jD : 0 < rho := mul_pos (Real.sqrt_pos.mpr (half_pos ha)) (by positivity)
  obtain ⟨r, hr, htarget, w7⟩ := G.u8N q rho jD
  refine ⟨J, hcenter, ha, hconv, r, hr, htarget, ?_⟩
  filter_upwards [hbounds, w7] with k hk hcap
  refine ⟨hk.1, hk.2, hcap.1, ?_⟩
  intro z hz
  have hQ : 0 < Q k := H.aez (i k)
  have yT : Real.sqrt (a / 2) ≤ Real.sqrt (Q k) * (J k).scale := by
    have hs := Real.sqrt_le_sqrt hk.1
    change Real.sqrt (a / 2) ≤ Real.sqrt (Q k * (J k).scale ^ 2) at hs
    rwa [Real.sqrt_mul hQ.le, Real.sqrt_sq (J k).iO.le] at hs
  have aao : rho ≤ Real.sqrt (Q k) * ((J k).scale * (epsilon⁻¹ / 16)) := by
    simpa only [rho, mul_assoc] using
      mul_le_mul_of_nonneg_right yT (by positivity : 0 ≤ epsilon⁻¹ / 16)
  rw [hcenter k]
  apply H.vlB T A1 (i k) (G.embedding k q)
    (G.embedding k ((extChartAt (𝓡 3) q).symm z)) ((J k).scale * (epsilon⁻¹ / 16))
  exact (hcap.2 z hz).trans_le (ENNReal.ofReal_le_ofReal aao)
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  (H : adv E)
  (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
  (phi : ℕ → ℕ)
  (G : asG
    (fun k => H.apK T A1 (phi k))
    (fun k => H.aAk T A1 hA1 (phi k)))
  {ι : Type*} [Finite ι]
theorem oUA :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : ι → G.f9.carrier) (K : ι → Set (EuclideanSpace ℝ (Fin 3)))
      (j : ℕ), (∀ i, IsCompact (K i)) →
      (∀ i, K i ⊆ (extChartAt (𝓡 3) (q i)).target) →
      (∀ i y, y ∈ K i → (extChartAt (𝓡 3) (q i)).symm y ∈ G.exhaustion j) →
      ∀ m : ℕ, ∃ a b B : ℝ, 0 < a ∧ 0 < b ∧ 1 ≤ B ∧
        ∀ᶠ k in atTop, ∀ i y, y ∈ K i →
          (∀ v : EuclideanSpace ℝ (Fin 3),
            a * ‖v‖ ^ 2 ≤ (H.aBk (phi (G.subsequence k))).c7
              (H.aD8 T A1 hA1 phi G k ∘
                (extChartAt (𝓡 3) (q i)).symm) y v v ∧
            (H.aBk (phi (G.subsequence k))).c7
              (H.aD8 T A1 hA1 phi G k ∘
                (extChartAt (𝓡 3) (q i)).symm) y v v ≤ b * ‖v‖ ^ 2) ∧
          ∀ r ≤ m, ‖iteratedFDeriv ℝ r
            ((H.aBk (phi (G.subsequence k))).c7
              (H.aD8 T A1 hA1 phi G k ∘
                (extChartAt (𝓡 3) (q i)).symm)) y‖ ≤ B := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q K j hK htarget agz m
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  obtain ⟨a, b, B, ha, hb, hB, htail⟩ :=
    G.oPn q K hK htarget m
  refine ⟨a, b, B, ha, hb, hB, ?_⟩
  filter_upwards [htail, eventually_ge_atTop j] with k hk hjk
  intro i y hy
  have heq := H.oUa T A1 hA1 phi G k (q i) y
    (htarget i hy) (hmono hjk (agz i y hy))
  constructor
  · intro v
    rw [heq.eq_of_nhds]
    exact (hk i y hy).1 v
  · intro r hr
    rw [(heq.iteratedFDeriv ℝ r).eq_of_nhds]
    exact (hk i y hy).2 r hr
theorem lp1 :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : ι → G.f9.carrier) (K : ι → Set (EuclideanSpace ℝ (Fin 3)))
      (j : ℕ), (∀ i, IsCompact (K i)) →
      (∀ i, K i ⊆ (extChartAt (𝓡 3) (q i)).target) →
      (∀ i y, y ∈ K i → (extChartAt (𝓡 3) (q i)).symm y ∈ G.exhaustion j) →
      ∀ (m : ℕ) (delta : ℝ), 0 < delta →
        ∀ᶠ k in atTop, ∀ i y, y ∈ K i → ∀ r ≤ m,
          ‖iteratedFDeriv ℝ r
              ((H.aBk (phi (G.subsequence k))).c7
                (H.aD8 T A1 hA1 phi G k ∘
                  (extChartAt (𝓡 3) (q i)).symm)) y -
            iteratedFDeriv ℝ r
              (G.adP.c7 (extChartAt (𝓡 3) (q i)).symm) y‖ ≤ delta := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q K j hK htarget agz m delta hdelta
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  filter_upwards [G.u8t q K hK htarget m delta hdelta,
    eventually_ge_atTop j] with k hk hjk
  intro i y hy r hr
  have heq := H.oUa T A1 hA1 phi G k (q i) y
    (htarget i hy) (hmono hjk (agz i y hy))
  rw [(heq.iteratedFDeriv ℝ r).eq_of_nhds]
  exact hk i y hy r hr
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
theorem vlZ :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ {k : ℕ} {i : ℤ},
          i ∈ (T k).chain.shape.active → ∀ x : (T k).aeb,
          x.val ∈ ((T k).chain.b9 i).carrier →
          |H.baG T k i ^ 2 *
            (H.bCP T k).aF x - 1| < (1 / 100 : ℝ) := by
  obtain ⟨l8, hpos, cQ, aHs⟩ :=
    iG.fhs.{u} (delta := 1 / 100) (by norm_num)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon k i hi x hx
  let N := (T k).chain.b9 i
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have aY0 : N.epsilon ≤ l8 := by
    rw [(T k).chain.aaX i hi]
    exact hepsilon
  have cak : N = ((T k).list.node i).2 := by
    dsimp only [N]
    rw [(T k).ePW]
    exact (T k).list.etE i
  have h := aHs ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    ((E (k + H.shift)).flow.connection (E (k + H.shift)).time) N aY0 x.val hx
  change |N.scale ^ 2 * (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, x.val⟩ - 1| < (1 / 100 : ℝ) at h
  have jg : H.baG T k i = Real.sqrt Q * N.scale := by
    simp only [baG, cak, Q]
  rw [jg, H.etH T k x, H.b57 k x.val]
  change |(Real.sqrt Q * N.scale) ^ 2 *
    ((E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, x.val⟩ / Q) - 1| <
      (1 / 100 : ℝ)
  have hcancel : (Real.sqrt Q * N.scale) ^ 2 *
      ((E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, x.val⟩ / Q) =
      N.scale ^ 2 * (E (k + H.shift)).flow.scalar
        ⟨(E (k + H.shift)).time, x.val⟩ := by
    rw [mul_pow, Real.sq_sqrt hQ.le]
    field_simp [hQ.ne']
  rw [hcancel]
  exact h
theorem vk4 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ {A1 : ℝ},
          (∀ r < A1, iG.cAR
            (fun k x => ((H.aAj T k).edist (H.aGj T k) x).toReal)
            (fun k x => (H.bCP T k).aF x) r) →
          ∀ delta : ℝ, 0 < delta → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
            ∀ x ∈ baB (H.apK T A1 k) delta,
              (H.bCP T k).aF x ≤ K := by
  obtain ⟨dbc, hMpos, oUz, aby⟩ :=
    vlU.{u}
  obtain ⟨avU, aAO, _hSsmall, hscalar⟩ := vlZ.{u}
  refine ⟨min dbc avU, lt_min hMpos aAO,
    (min_le_left _ _).trans oUz, ?_⟩
  intro epsilon C A E H T hepsilon A1 aqb delta hdelta
  have kUS := hepsilon.trans (min_le_left dbc avU)
  have bu8 := hepsilon.trans (min_le_right dbc avU)
  obtain ⟨K, hK⟩ := aqb (A1 - delta / 2) (by linarith)
  refine ⟨max (max K (2328 / delta ^ 2)) 0, le_max_right _ _, ?_⟩
  filter_upwards [hK] with k hk x bpT
  have hx : (x : (T k).aeb).val ∈ (T k).iG.carrier := x.val.property
  rw [(T k).aCZ] at hx
  change (x : (T k).aeb).val ∈
    ⋃ j : {j // j ∈ (T k).chain.shape.active}, ((T k).chain.b9 j.1).carrier at hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  by_cases jg : H.baG T k i.val < delta / 48
  · exact (hk x (aby H T kUS k x hdelta bpT i.property hxi jg)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (vl0 hdelta (le_of_not_gt jg)
      (hscalar H T bu8 i.property x hxi)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF
namespace aqf
variable {epsilon C A D0 D : ℝ}
  {E : amR.{u} epsilon C A D0 D}
  {S : a70 E}
theorem vjV (T : aqf S)
    (cQ : epsilon ≤ (1 / 10000 : ℝ)) (f : aZ → ℝ)
    (hf : Qm f) (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    (N : d9 (E.flow.metric E.time)) (oQ : N.epsilon = epsilon)
    (jg : N.scale ≤ (101 / 100 : ℝ) * (T.list.node 0).2.scale)
    (yP : Disjoint N.carrier
      (closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)))
    (b p x : T.aeb) (hx : x.val ∈ N.carrier)
    (ju : |(N.dD x.val).2| ≤ 3 * epsilon⁻¹ / 4)
    (hp : p.val ∉ N.carrier)
    (kH : ∀ y ∈ N.lK, y ∉ (T.list.node 0).2.avK f)
    (height : T.aeb → ℝ) (hcont : Qm height)
    (hzero : ∀ y : T.aeb, height y = 0 ↔ y.val ∈ N.lK)
    (bl4 : height b < 0) (hppos : 0 < height p) :
    (ag0 (E.flow.metric E.time) T.aeb).edist b x +
      ENNReal.ofReal (N.scale * epsilon⁻¹ / 8) ≤
        (ag0 (E.flow.metric E.time) T.aeb).edist b p := by
  have aYS : 0 < epsilon := oQ ▸ N.epsilon_pos
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr aYS
  have hN := N.iO
  have hroot : (999 / 1000 : ℝ) ≤ Real.sqrt (1 - epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - epsilon)]
  apply (ag0 (E.flow.metric E.time) T.aeb).vjW
    (S := {y : T.aeb | y.val ∈ N.lK})
    (c := ENNReal.ofReal ((151 / 200 : ℝ) * N.scale * epsilon⁻¹))
    (e := ENNReal.ofReal ((998001 / 1000000 : ℝ) * N.scale * epsilon⁻¹))
    ENNReal.ofReal_ne_top
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_pos hN hA]
  · intro gamma h0 h1 kN
    obtain ⟨t, ht, hmem⟩ := gyF
      (U := univ) hcont.continuousOn (fun y _ => hzero y) zero_le_one
      kN.continuousOn (mapsTo_univ _ _) (by rwa [h0]) (by rwa [h1])
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, hmem⟩
  · intro y hy
    let w : ℝ := (999 / 1000 : ℝ) * epsilon⁻¹
    have hw : 0 < w := mul_pos (by norm_num) hA
    have hwA : w < N.epsilon⁻¹ := by rw [oQ]; dsimp only [w]; linarith
    have hnot : p.val ∉ N.region (-w) w := fun hmem => hp hmem.1
    have aEL := N.gyG hw hwA hy hnot
    rw [oQ] at aEL
    have aUe : (998001 / 1000000 : ℝ) * N.scale * epsilon⁻¹ ≤
        (N.scale * Real.sqrt (1 - epsilon)) * w := by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hroot hN.le) hw.le
      dsimp only [w] at hh ⊢
      nlinarith only [hh]
    rw [a2Z]
    exact ((ENNReal.ofReal_le_ofReal aUe).trans aEL).trans
      (RiemannianMetric.bqQ (E.flow.metric E.time)
        (T.aeb : Set _) y.val p.val)
  · intro y hy
    obtain ⟨gamma, h0, h1, kN, _, jC4, uj⟩ :=
      T.lpC cQ f hf hbound N oQ jg
        hy y.property (kH y.val hy) yP hx ju
    have hd := bIS (E.flow.metric E.time)
      zero_le_one kN jC4
    rw [h0, h1] at hd
    rw [a2Z]
    exact (hd.trans_lt uj).le
end aqf
namespace adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vjX
    (H : adv E) (T : ∀ k, aqf (H.segment k))
    (k : ℕ) (cQ : epsilon ≤ (1 / 10000 : ℝ)) (f : aZ → ℝ)
    (hf : Qm f) (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (oQ : N.epsilon = epsilon)
    (jg : N.scale ≤ (101 / 100 : ℝ) * ((T k).list.node 0).2.scale)
    (yP : Disjoint N.carrier
      (closure (((T k).list.node (((T k).list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)))
    (p x : (T k).aeb) (hx : x.val ∈ N.carrier)
    (ju : |(N.dD x.val).2| ≤ 3 * epsilon⁻¹ / 4)
    (hp : p.val ∉ N.carrier)
    (kH : ∀ y ∈ N.lK, y ∉ ((T k).list.node 0).2.avK f)
    (height : (T k).aeb → ℝ) (hcont : Qm height)
    (hzero : ∀ y : (T k).aeb, height y = 0 ↔ y.val ∈ N.lK)
    (bl4 : height (H.aGj T k) < 0) (hppos : 0 < height p) :
    (H.aAj T k).edist (H.aGj T k) x +
      ENNReal.ofReal (Real.sqrt ((E (k + H.shift)).flow.scalar
        ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) *
          N.scale * epsilon⁻¹ / 8) ≤
        (H.aAj T k).edist (H.aGj T k) p := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hh := (T k).vjV
    cQ f hf hbound N oQ jg yP (H.aGj T k) p x hx ju
    hp kH height hcont hzero bl4 hppos
  rw [a2Z, a2Z] at hh
  rw [aAj, a2Z, a2Z,
    H.ifS, H.ifS]
  have xg : ENNReal.ofReal (Real.sqrt Q * N.scale * epsilon⁻¹ / 8) =
      ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal (N.scale * epsilon⁻¹ / 8) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
    congr 1
    ring
  change ENNReal.ofReal (Real.sqrt Q) * _ +
    ENNReal.ofReal (Real.sqrt Q * N.scale * epsilon⁻¹ / 8) ≤
      ENNReal.ofReal (Real.sqrt Q) * _
  rw [xg, ← mul_add]
  exact mul_le_mul_right hh _
end adv
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF
namespace aqf
variable {epsilon C A D0 D : ℝ}
  {E : amR.{u} epsilon C A D0 D}
  {S : a70 E}
theorem vjE (T : aqf S)
    (cQ : epsilon ≤ (1 / 10000 : ℝ)) (f : aZ → ℝ)
    (hf : Qm f) (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    (N : d9 (E.flow.metric E.time)) (oQ : N.epsilon = epsilon)
    (jg : N.scale ≤ (101 / 100 : ℝ) * (T.list.node 0).2.scale)
    (yP : Disjoint N.carrier
      (closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)))
    (nZ : (range (fun q => (T.list.node 0).2.cO (q, f q)) ∩
      N.lK).Nonempty)
    {x : (E.flow.slice E.time).carrier} (hx : x ∈ N.carrier)
    (ju : |(N.dD x).2| ≤ 3 * epsilon⁻¹ / 4) :
    adk (E.flow.metric E.time) (T.aeb : Set _)
      (S.path S.lower) x < ENNReal.ofReal
        ((151 / 200 : ℝ) * ((T.list.node 0).2.scale + N.scale) * epsilon⁻¹) := by
  let N0 := (T.list.node 0).2
  have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
  have bfj : N0.epsilon = epsilon := T.list.cgy (by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega)
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr (oQ ▸ N.epsilon_pos)
  have hNT : N0.carrier ⊆ (T.aeb : Set _) := by
    intro y hy
    rw [T.etD]
    exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hlen, hy⟩
  have hdom (q : aZ) : f q ∈ Ioo (-N0.epsilon⁻¹) N0.epsilon⁻¹ := by
    rw [bfj]
    have hh := abs_lt.mp (hbound q)
    constructor <;> linarith [hh.1, hh.2]
  obtain ⟨y, lpB, ifR⟩ := nZ
  obtain ⟨hy0, bL5⟩ := (N0.dBX f hdom).mp lpB
  have vjF : y ∉ N0.avK f := by
    intro hy
    exact (ne_of_lt hy.2) bL5
  have vjG : |(N0.dD y).2| ≤ 3 * N0.epsilon⁻¹ / 4 := by
    rw [bL5, bfj]
    linarith [hbound (N0.dD y).1]
  have hleft : adk (E.flow.metric E.time) (T.aeb : Set _)
      (S.path S.lower) y < ENNReal.ofReal ((151 / 200 : ℝ) * N0.scale * epsilon⁻¹) := by
    rw [← T.dnR.2.2]
    have hh := (dnx hNT).trans_lt
      (N0.oTP (by rwa [bfj])
        N0.aay hy0 vjG)
    simpa only [bfj] using hh
  obtain ⟨gamma, h0, h1, kN, _, jC4, uj⟩ :=
    T.lpC cQ f hf hbound N oQ jg
      ifR (hNT hy0) vjF yP hx ju
  have hright : adk (E.flow.metric E.time) (T.aeb : Set _) y x <
      ENNReal.ofReal ((151 / 200 : ℝ) * N.scale * epsilon⁻¹) := by
    have hh := bIS (E.flow.metric E.time)
      zero_le_one kN jC4
    rw [h0, h1] at hh
    exact hh.trans_lt uj
  have hxT : x ∈ (T.aeb : Set _) := by
    simpa only [h1] using jC4 (right_mem_Icc.mpr zero_le_one)
  have cmb := N0.iO
  have ePv := N.iO
  calc
    _ ≤ adk (E.flow.metric E.time) (T.aeb : Set _)
        (S.path S.lower) y +
          adk (E.flow.metric E.time) (T.aeb : Set _) y x :=
      vjH (E.flow.metric E.time) T.aeb
        (T.cmc (left_mem_Icc.mpr S.lower_lt_upper.le)) (hNT hy0) hxT
    _ < ENNReal.ofReal ((151 / 200 : ℝ) * N0.scale * epsilon⁻¹) +
        ENNReal.ofReal ((151 / 200 : ℝ) * N.scale * epsilon⁻¹) :=
      ENNReal.add_lt_add hleft hright
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [N0]
      ring
end aqf
namespace adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vjI
    (H : adv E) (T : ∀ k, aqf (H.segment k))
    (k : ℕ) (cQ : epsilon ≤ (1 / 10000 : ℝ)) (f : aZ → ℝ)
    (hf : Qm f) (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (oQ : N.epsilon = epsilon)
    (jg : N.scale ≤ (101 / 100 : ℝ) * ((T k).list.node 0).2.scale)
    (yP : Disjoint N.carrier
      (closure (((T k).list.node (((T k).list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)))
    (nZ : (range (fun q => ((T k).list.node 0).2.cO (q, f q)) ∩
      N.lK).Nonempty)
    (x : (T k).aeb) (hx : x.val ∈ N.carrier)
    (ju : |(N.dD x.val).2| ≤ 3 * epsilon⁻¹ / 4) :
    (H.aAj T k).edist (H.aGj T k) x <
      ENNReal.ofReal ((13 / 8 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹) := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  let s0 : ℝ := (4 * max C 2)⁻¹
  have hQ : 0 < Q := H.aez k
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr (oQ ▸ N.epsilon_pos)
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have hs0 : 0 < s0 := by dsimp only [s0]; positivity
  have hzero : Real.sqrt Q * ((T k).list.node 0).2.scale = s0 :=
    H.fhq k _ (T k).dnR.2.2
  have hsum : Real.sqrt Q * (((T k).list.node 0).2.scale + N.scale) ≤
      (201 / 100 : ℝ) * s0 := by
    have hh := mul_le_mul_of_nonneg_left jg hroot.le
    nlinarith only [hh, hzero]
  have aiA : Real.sqrt Q * ((151 / 200 : ℝ) *
      (((T k).list.node 0).2.scale + N.scale) * epsilon⁻¹) <
        (13 / 8 : ℝ) * s0 * epsilon⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 151 / 200)) hA.le
    nlinarith only [hh, mul_pos hs0 hA]
  have z8 := (T k).vjE
    cQ f hf hbound N oQ jg yP nZ hx ju
  rw [aAj, a2Z, H.ifS]
  change ENNReal.ofReal (Real.sqrt Q) * _ < ENNReal.ofReal ((13 / 8 : ℝ) * s0 * _)
  apply (ENNReal.mul_right_strictMono
    (ENNReal.ofReal_pos.mpr hroot).ne' ENNReal.ofReal_ne_top z8).trans
  dsimp only
  rw [← ENNReal.ofReal_mul hroot.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr aiA
end adv
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem vkS
    (P : kD.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E) (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ oB → ∀ A1 r B : ℝ, 0 < r → r < A1 → 0 < B →
          ∃ delta : ℝ, 0 < delta ∧ ∀ᶠ k in atTop,
            ∀ (f : aZ → ℝ), Qm f →
              (∀ q, |f q| < epsilon⁻¹ / 32) →
              ∀ x : H.aJJ T A1 k,
                x.val ∈ (H.aAj T k).ball (H.aGj T k) r →
                (H.bCQ k).aF x.val.val ≤ B →
                x.val.val ∉ ((T k).list.node 0).2.avK f →
                x ∈ baB (H.apK T A1 k) delta := by
  obtain ⟨b1j, aF8, _, ifT⟩ :=
    jC6 P
  obtain ⟨avU, aAO, _, jg⟩ := oTY.{u}
  obtain ⟨byq, aIi, _, yP⟩ := oT0.{u}
  obtain ⟨aLY, aja, _, hratio⟩ := iG.cIg.{u}
  refine ⟨min (1 / 10000) (min b1j (min avU (min byq aLY))),
    lt_min (by norm_num) (lt_min aF8 (lt_min aAO (lt_min aIi aja))),
    min_le_left _ _, ?_⟩
  intro epsilon C A E H T hepsilon A1 r B hr hrA hB
  have cQ : epsilon ≤ (1 / 10000 : ℝ) := hepsilon.trans (min_le_left _ _)
  have hN : epsilon ≤ b1j :=
    hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hS : epsilon ≤ avU :=
    hepsilon.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hT : epsilon ≤ byq :=
    hepsilon.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hR : epsilon ≤ aLY :=
    hepsilon.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have oQ : 0 < epsilon := (T 0).aaX ▸ (T 0).iG.epsilon_pos
  have kF : epsilon < 1 / 2 := cQ.trans_lt (by norm_num)
  let aSa := (Real.sqrt B)⁻¹
  let aeY := aSa * epsilon⁻¹ / 200
  let delta := min (aeY / 4) ((A1 - r) / 4)
  have bhb : 0 < aSa := inv_pos.mpr (Real.sqrt_pos.mpr hB)
  have aPB : 0 < aeY := by dsimp [aeY]; positivity
  have hdelta : 0 < delta := lt_min (by positivity) (by positivity)
  have aGb : delta ≤ aeY :=
    (min_le_left _ _).trans (by linarith)
  have aby : r + 2 * delta ≤ A1 := by
    have hh : delta ≤ (A1 - r) / 4 := min_le_right _ _
    linarith
  refine ⟨delta, hdelta, ?_⟩
  filter_upwards [yP H T hT (2 * B)] with k hk
  intro f hf hbound x cOc bIW byb
  obtain ⟨J, fOT⟩ := ifT (E (k + H.shift)) (H.segment k)
    (H.aez k) hN (T k) x.val.val x.val.property
  let N := bPt J kF
  have hcenter : N.center = x.val.val := fOT
  have fhu : N.center ∈ (T k).aeb := by
    rw [hcenter]
    exact x.val.property
  have dnT : (H.bCQ k).aF N.center ≤ B := by
    rwa [hcenter]
  have ePv : N.scale ≤ (101 / 100 : ℝ) * ((T k).list.node 0).2.scale := by
    have hs := jg H T hS k N fhu
    have hzero := H.fhq k ((T k).list.node 0).2
      (T k).dnR.2.2
    apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (H.aez k))).mp
    nlinarith only [hs, hzero]
  have bfI : Disjoint N.carrier
      (closure (((T k).list.node (((T k).list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)) := by
    apply Disjoint.closure_right _ N.rO
    apply disjoint_left.mpr
    intro y hyN lrj
    have z8 := hratio _ _
      ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
      N hR y hyN N.center (N.abQ N.aay)
    have aiA : (H.bCQ k).aF y ≤
        2 * (H.bCQ k).aF N.center := by
      rw [H.b57, H.b57, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right z8 (H.aez k).le
    have hy := hk y lrj
    linarith only [hy, aiA, dnT]
  have abC := (T k).oTR cQ f hf hbound N rfl
    ePv fhu (by rwa [hcenter]) bfI
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  let s := Real.sqrt Q * N.scale
  have hQ : 0 < Q := H.aez k
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hQ) N.iO
  have hnorm : s ^ 2 * (H.bCQ k).aF N.center = 1 := by
    rw [H.b57]
    change s ^ 2 * ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, N.center⟩ / Q) = 1
    calc
      _ = N.scale ^ 2 * (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, N.center⟩ := by
        dsimp only [s]
        rw [mul_pow, Real.sq_sqrt hQ.le]
        field_simp
      _ = 1 := iG.c0X N
        ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
  have hsq : 1 ≤ s ^ 2 * B := by
    rw [← hnorm]
    exact mul_le_mul_of_nonneg_left dnT (sq_nonneg s)
  have hprod : 1 ≤ Real.sqrt B * s := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg (Real.sqrt_nonneg B) hs.le)).mp
    rw [mul_pow, Real.sq_sqrt hB.le]
    nlinarith only [hsq]
  have hfloor : aSa ≤ Real.sqrt Q * N.scale := by
    change (Real.sqrt B)⁻¹ ≤ s
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hB)).mpr
    nlinarith only [hprod]
  have hzero : (N.dD N.center).2 = 0 :=
    (N.bqW
      (N.abQ N.aay)).mp N.aay
  obtain ⟨hcompact, hclosure⟩ := H.oUG k N aSa bhb
    hfloor (N.abQ N.aay)
    (by rw [hzero, abs_zero]; positivity)
  rw [hcenter] at hcompact hclosure
  have lrm : closure ((H.aBk k).ball x.val.val aeY) ⊆
      ((T k).aeb : Set _) := by
    intro y hy
    have hh := hclosure hy
    exact abC ⟨N.dD y, ⟨mem_univ _, (abs_le.mp hh.2)⟩,
      N.aif hh.1⟩
  have vpD : Qe (closure ((H.aAj T k).ball x.val aeY)) :=
    jBm (H.aBk k)
      (T k).aeb x.val hcompact lrm
  have vpE : IsCompact (closure ((H.aAj T k).ball x.val delta)) := by
    apply vpD.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal aGb)
  have hball : (H.aAj T k).ball x.val (2 * delta) ⊆
      (H.aJJ T A1 k : Set (T k).aeb) :=
    idK (H.aAj T k) hr.le (by positivity) cOc aby
  exact u87 (H.aAj T k)
    (H.aJJ T A1 k) x hdelta vpE hball
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.je
theorem xx9
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    Nonempty (bMu p (Classical.choice (N.induction p hp))) := by
  classical
  by_contra hno
  obtain ⟨kappa, aaS, r, F, O, t, W, history, ht, x, al4, alf,
    data, b6Z, rho, jD, hdec, controls, ⟨G⟩⟩ :=
    xx6 P S B N p hp hno
  let V := aDa F W history t ht x al4 alf
  let D := bJA V rho jD
  choose old hBase awX axr ecj hbad z9 aGp using data
  have awR (k : ℕ) : (F k).n5 = S.setup.n5 := by
    rw [(old k).alW, hp.ayk]
  have bli (k : ℕ) : (F k).parameters.epsilon = S.setup.epsilon ∧
      (F k).parameters.C = S.setup.C := by
    constructor
    · rw [(old k).aaX, hp.ayk]
    · rw [(old k).C_eq, hp.ayk]
  by_cases htop : cTm D = ⊤
  · exact Proofs.je.xx0 P S
      F W history t ht x al4 alf rho jD (htop ▸ controls)
      (by norm_num : (0 : ℝ) < 1 / 128) aaS
      (fun k => (hBase k).1) bli (Filter.Eventually.of_forall z9) hbad
  · obtain ⟨theta, lX, T, hT, abo, abC⟩ :=
      xya
        (fun k => F (rho k)) (fun k => W (rho k)) (fun k => history (rho k))
        (t ∘ rho) (fun k => ht (rho k)) (fun k => x (rho k))
        (fun k => al4 (rho k)) (alf.comp jD.tendsto_atTop) G
        (fun k => hbad (rho k))
        (b6Z (rho ∘ G.subsequence) (jD.comp G.ahP))
        P S B controls (fun _ => p) (fun k => O (rho k)) htop
        (fun k => awR (rho k)) (fun k => (old (rho k)).aZ0)
        (fun k => bli (rho k)) (fun k => hBase (rho k))
        (fun k => awX (rho k)) (r ∘ rho) (fun k => ecj (rho k))
        (fun k => axr (rho k)) (fun k => aGp (rho k))
    have hH : cTm D < ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr abo
    exact xyb hdec lX hH abC
theorem xlg
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S) :
    Nonempty (a0R S N) := by
  let PA : ecb.{u} := {
    acO := P.m04.acO 3
    azp := P.m04.azp 3
    ay4 := P.m04.ay4 3
    bfE := P.m04.bfE 3
    aj0 := P.m04.aj0 3 }
  obtain ⟨B⟩ := lVK P PA S.setup.C S.setup.eca
  exact ⟨{ induction := fun p hp => xx9 P S B N p hp }⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem ycN (Q : arM H)
    (A : aKf.{u}) (hA : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (Y : aKh (Q.extension.extended.metric T))
    {X : Set (Q.extension.extended.slice T).carrier}
    (hX : IsClosed X) (cW : Qe (frontier X)) (hXY : X ⊆ Y.carrier)
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X)
    (N : d9 (Q.extension.extended.metric T))
    (hepsilon : N.epsilon ≤ 1 / 200) (hNU : N.carrier ⊆ Y.iG.carrier)
    (rho : ℝ) (jD : 0 < rho) (eyg : rho < H.r₀) (hconstant : 8 ≤ H.constant)
    (iAD : ∀ x ∈ N.lK, Q.arD x < 2 * rho⁻¹ ^ 2)
    (nW : ∃ x ∈ K.component, Q.arD x ≤ rho⁻¹ ^ 2) :
    ∃ horn : apt Q.extension (anJ * H.epsilon),
      horn.carrier ⊆ K.component ∧
      (∃ k : ℕ, Subtype.val '' e.tail k ⊆ horn.carrier) ∧
      Disjoint horn.carrier {x | Q.arD x ≤ rho⁻¹ ^ 2} ∧
      (∀ x ∈ horn.aa4, Q.arD x < 32 * H.constant * rho⁻¹ ^ 2) ∧
      cJ9 horn (rho / (2 * H.constant)) := by
  have hqpos : 0 < rho⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr jD)
  obtain ⟨k, Z, b4N, _, hZK, dVi, _, _, _, _, cAi, iAE⟩ :=
    Q.ycO K e Y hX cW hXY n htail N hepsilon hNU
      (rho⁻¹ ^ 2) hqpos iAD nW
  let iG : auu (Q.extension.extended.metric T) Z :=
    { Y.iG with aCA := iAE }
  have hid : (rho / 2)⁻¹ ^ 2 = 4 * rho⁻¹ ^ 2 := by
    rw [inv_div, div_eq_mul_inv]
    ring
  have bRW : ∃ x ∈ K.component, Q.arD x ≤ (rho / 2)⁻¹ ^ 2 := by
    obtain ⟨x, hx, h⟩ := nW
    refine ⟨x, hx, ?_⟩
    rw [hid]
    linarith
  obtain ⟨horn, iz5, iz6, iz7, aj7, _⟩ :=
    Q.l7C A hA K e Z iG (rho / 2)
      (by linarith) (by linarith) (by linarith) b4N hZK
      (fun x hx => (cAi x hx).trans hid.symm) k dVi bRW
  have pWH : ∀ x ∈ horn.aa4,
      Q.arD x < 32 * H.constant * rho⁻¹ ^ 2 := by
    intro x hx
    have h := aj7 x hx
    rw [hid] at h
    nlinarith
  refine ⟨horn, iz5, iz6, ?_, pWH, ?_⟩
  · apply disjoint_left.mpr
    intro x hx ycP
    apply disjoint_left.mp iz7 hx
    change Q.arD x ≤ (rho / 2)⁻¹ ^ 2
    rw [hid]
    have afls : Q.arD x ≤ rho⁻¹ ^ 2 := ycP
    linarith
  · intro x hx
    have h := pWH x hx
    have cSy : 8 * H.constant ≤ H.constant ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hconstant) H.an2.le]
    have hmul := mul_le_mul_of_nonneg_right cSy hqpos.le
    have jg : (rho / (2 * H.constant))⁻¹ ^ 2 =
        4 * H.constant ^ 2 * rho⁻¹ ^ 2 := by
      rw [inv_div, div_eq_mul_inv]
      ring
    rw [← Q.bcI, jg]
    linarith
theorem x9G
    (Q : arM H)
    (A : aKf.{u}) (hA : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (Y : aKh (Q.extension.extended.metric T))
    {X : Set (Q.extension.extended.slice T).carrier}
    (hX : IsClosed X) (cW : Qe (frontier X)) (hXY : X ⊆ Y.carrier)
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X)
    (rho : ℝ) (jD : 0 < rho) (eyg : rho < H.r₀) (hconstant : 8 ≤ H.constant)
    {p : (Q.extension.extended.slice T).carrier}
    (hp : p ∈ Y.iG.carrier) (hpK : p ∈ K.component)
    (dAR : Q.arD p ≤ rho⁻¹ ^ 2) :
    ∃ horn : apt Q.extension (anJ * H.epsilon),
      horn.carrier ⊆ K.component ∧
      (∃ k : ℕ, Subtype.val '' e.tail k ⊆ horn.carrier) ∧
      Disjoint horn.carrier {x | Q.arD x ≤ rho⁻¹ ^ 2} ∧
      (∀ x ∈ horn.aa4, Q.arD x < 32 * H.constant * rho⁻¹ ^ 2) ∧
      cJ9 horn (rho / (2 * H.constant)) := by
  rw [Y.iG.aCZ_chain_union] at hp
  obtain ⟨⟨i, hi⟩, hpi⟩ := mem_iUnion.mp hp
  have hepsilon : (Y.iG.chain.b9 i).epsilon ≤ 1 / 200 :=
    (Y.iG.chain.aaX i hi).trans_le Y.iG.aBZ
  have hNU : (Y.iG.chain.b9 i).carrier ⊆ Y.iG.carrier := by
    intro x hx
    rw [Y.iG.aCZ_chain_union]
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  apply Q.ycN A hA K e Y hX cW hXY
    n htail (Y.iG.chain.b9 i) hepsilon hNU rho jD eyg hconstant
    (nW := ⟨p, hpK, dAR⟩)
  intro x hx
  have h := (Y.iG.chain.b9 i).gJO
    (Q.extension.extended.connection T) hepsilon
    ((Y.iG.chain.b9 i).abQ hx) hpi
  rw [← Q.bcI] at h
  linarith
end PoincareMT.arM
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qf M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem x9E (Q : arM H)
    (A : aKf.{u}) (hA : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (rho : ℝ) (jD : 0 < rho) (eyg : rho < H.r₀)
    (hconstant : 2 ≤ H.constant)
    (nW : ∃ x ∈ K.component, Q.arD x ≤ rho⁻¹ ^ 2) :
    (∃ horn : apt Q.extension (anJ * H.epsilon),
      horn.carrier ⊆ K.component ∧
      (∃ n : ℕ, Subtype.val '' e.tail n ⊆ horn.carrier) ∧
      Disjoint horn.carrier {x | Q.arD x ≤ rho⁻¹ ^ 2} ∧
      (∀ x ∈ horn.aa4, Q.arD x < 8 * H.constant * rho⁻¹ ^ 2) ∧
      cJ9 horn (rho / (2 * H.constant))) ∨
    ∃ (n : ℕ) (X : Set (Q.extension.extended.slice T).carrier)
      (Y : aKh (Q.extension.extended.metric T)),
      IsClosed X ∧ IsConnected X ∧ X ⊆ K.component ∧
      Subtype.val '' e.tail n ⊆ X ∧ ¬ Qe X ∧
      (∀ x ∈ X, rho⁻¹ ^ 2 ≤ Q.arD x) ∧
      (∃ x ∈ X, Q.arD x = rho⁻¹ ^ 2) ∧
      Qe (frontier X) ∧
      (∀ x ∈ frontier X, Q.arD x = rho⁻¹ ^ 2) ∧
      X ⊆ Y.carrier ∧ Y.cap.epsilon = anJ * H.epsilon ∧
      Y.iG.epsilon = anJ * H.epsilon ∧ Y.cap.aan ≤ 2 * H.constant ∧
      (X ∩ Y.cap.carrier).Nonempty := by
  have hq : H.r₀⁻¹ ^ 2 < rho⁻¹ ^ 2 := by
    have hinv := (inv_lt_inv₀ H.cnQ jD).mpr eyg
    nlinarith [inv_pos.mpr H.cnQ, inv_pos.mpr jD]
  obtain ⟨n, X, hclosed, hconnected, xO, htail, amp,
    hbound, cka, yb9, cW⟩ :=
    Q.pWl K e (rho⁻¹ ^ 2) nW
  let C := Q.pV7 A hA K e X hconnected xO
    (fun x hx => hq.trans_le (hbound x hx))
  obtain ⟨R⟩ := A.a21 (Q.extension.extended.metric T) C hA
  rcases Q.ybU C R hclosed amp with
    ⟨iG, _⟩ | ⟨Y, hXY, l6K, l6L, daI⟩
  · exact Or.inl (Q.l7C A hA K e X iG
      rho jD eyg hconstant hclosed xO cW n htail nW)
  · by_cases nZ : (X ∩ Y.cap.carrier).Nonempty
    · exact Or.inr ⟨n, X, Y, hclosed, hconnected, xO, htail, amp,
        hbound, cka, yb9, cW, hXY, l6K, l6L, daI, nZ⟩
    · have yca : X ⊆ Y.iG.carrier := by
        intro x hx
        have hy := hXY hx
        rw [Y.aCZ_union] at hy
        exact hy.resolve_left (fun hcap => nZ ⟨x, hx, hcap⟩)
      let iG : auu (Q.extension.extended.metric T) X :=
        { Y.iG with aCA := yca }
      exact Or.inl (Q.l7C A hA K e X iG
        rho jD eyg hconstant hclosed xO cW n htail nW)
end PoincareMT.arM
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qf M] [Qk M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B in
theorem pUU (P : eyc.{u})
    (dFJ : I.bjz.Nonempty)
    (yhw : ∀ K : aRs N.limit.extension,
      (K.component ∩ {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K,
        ∃ horn : apt N.limit.extension (anJ * H.epsilon),
          cJ9 horn (I.rho / (2 * H.constant)) ∧
          (∀ x ∈ horn.aa4,
            (N.limit.extension.extended.connection T).aF x <
              32 * H.constant * I.rho⁻¹ ^ 2) ∧
          horn.carrier ⊆ K.component ∧
          Disjoint horn.carrier
            {x | (N.limit.extension.extended.connection T).aF x ≤ I.rho⁻¹ ^ 2} ∧
          ∃ n, Subtype.val '' e.tail n ⊆ horn.carrier) :
    Nonempty (cKg I) := by
  classical
  let ι := Σ K : {K : aRs N.limit.extension //
      (K.component ∩ {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2}).Nonempty},
    av6 K.val
  have dmx := fun i : ι => yhw i.1.val i.1.property i.2
  choose horn fq aj7 xO nW n hn using dmx
  have yhx := fun i : ι => B.ybV (horn i) (fq i)
  choose ν hcenter o7 hscalar foE cuts htail using yhx
  have lP (i : ι) : (ν i).center ∈
      boZ (N.limit.extension.extended.connection T) I.rho := by
    obtain ⟨p, hp, dAR⟩ := i.1.property
    refine ⟨p, ?_, ?_⟩
    · simpa only [mem_setOf_eq, N.limit.bcI] using dAR
    · have hc := xO i (hcenter i)
      rw [i.1.val.arX] at hp hc
      exact (connectedComponent_eq hp) ▸ hc
  have hcover : ∀ K : aRs N.limit.extension,
      (K.component ∩ {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ i n, Subtype.val '' e.tail n ⊆ (cuts i).tail := by
    intro K hK e
    let i : ι := ⟨⟨K, hK⟩, e⟩
    obtain ⟨m, _, hm⟩ := e.pV5 (foE i) (n i) (hn i)
    exact ⟨i, m, (htail i).symm ▸ hm⟩
  have hδ : F.parameters.delta T ≤ 1 / 200 :=
    (I.gJG.trans_lt F.aj5.eUB).le
  have hhC : F.parameters.h T ≤ I.rho / (2 * H.constant) := by
    rw [B.pU9]
    exact I.pU3
  obtain ⟨s, gGT, yhy, _, eKX⟩ := N.limit.yei
    ν horn hδ I.jXu foE cuts htail I.rho_pos B.l6P
    (F.parameters.h_pos T I.a6V.le) I.l6O hhC
    hscalar aj7 o7 lP nW hcover
  let J : s → aPV F.aj5 (N.limit.extension.extended.metric T) :=
    fun i => I.ybC N.limit.extension (ν i.val) (hscalar i.val)
      (alE.Terminal.pVT H N.limit)
  let R : ∀ i : s, aCQ F.n5 (J i) :=
    fun i => Classical.choice (B.pVa (J i))
  have ach : Pairwise (fun i j : s => Disjoint (J i).b9.carrier (J j).b9.carrier) :=
    fun i j hij => gGT i.property j.property (fun h => hij (Subtype.ext h))
  have cuC : Pairwise (fun i j : s => Disjoint (cuts i.val).tail (cuts j.val).tail) :=
    fun i j hij => yhy i.property j.property (fun h => hij (Subtype.ext h))
  have l8W (i : s) : Disjoint (cuts i.val).tail
      {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} := by
    rw [htail i.val]
    simpa only [N.limit.bcI] using (foE i.val).ddK
  have l8X (i : s) : Disjoint (J i).b9.lK
      {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} := by
    change Disjoint (ν i.val).lK
      {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2}
    have hd := (I.ybL (ν i.val) (hscalar i.val)).mono_left
      (ν i.val).abQ
    simpa only [N.limit.bcI] using hd
  have asK : ∀ K : aRs N.limit.extension,
      (K.component ∩ {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ i : s, ∃ m, Subtype.val '' e.tail m ⊆ (cuts i.val).tail := by
    intro K hK e
    obtain ⟨i, hi, m, hm⟩ := eKX K hK e
    exact ⟨⟨i, hi⟩, m, hm⟩
  exact B.yhz P J R (fun i => cuts i.val) ach cuC
    (fun i => lP i.val) l8W l8X asK (fun _ => rfl) (fun _ => rfl)
    (fun i => I.ybK (ν i.val) (hscalar i.val)) dFJ
    (fun i => ν i.val) (fun _ => rfl)
end PoincareMT.aGO
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
theorem xap
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (hsec : D.ahW) (hcomplete : mC g)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hfloor : ∀ r ∈ Icc a b,
      c ≤ D.aF (r • EuclideanSpace.single (2 : Fin 3) 1)) :
    arC g a ^ 2 ≤ 4 / c ∨
      c * arC g a * (acJ g b - acJ g a) ≤ 8 := by
  by_cases cQ : arC g a ^ 2 ≤ 4 / c
  · exact Or.inl cQ
  right
  have abo : 4 < c * arC g a ^ 2 := by
    have h := (div_lt_iff₀ hc).mp (lt_of_not_ge cQ)
    nlinarith
  have kJ (u : ℝ) (hu : u ∈ Icc a b) :
      bGi g u ≤ -(c * arC g a / 8) := by
    have hu0 : 0 < u := ha.trans_le hu.1
    have hupos := cnw g hu0
    have hfu := lSY D nY hsec hcomplete ha hu0 hu.1
    have hscalar := hfloor u hu
    rw [itB D nY hu0] at hscalar
    have bFM : c ≤
        2 * (1 - aCS g u ^ 2) / arC g u ^ 2 -
          4 * bGi g u / arC g u := by
      calc
        c ≤ _ := hscalar
        _ = _ := by
          rw [show 2 * cB5 g u / aEZ g u =
              2 * (cB5 g u / aEZ g u) by ring,
            show 4 * a0W g u / ai8 g u =
              4 * (a0W g u / ai8 g u) by ring,
            fWd g hu0,
            gGl g hu0]
          ring
    have abK := mul_le_mul_of_nonneg_right bFM
      (sq_nonneg (arC g u))
    have heq :
        (2 * (1 - aCS g u ^ 2) / arC g u ^ 2 -
          4 * bGi g u / arC g u) *
            arC g u ^ 2 =
          2 * (1 - aCS g u ^ 2) -
            4 * bGi g u * arC g u := by
      field_simp [hupos.ne']
    rw [heq] at abK
    have bVN : 4 * bGi g u ≤
        2 / arC g u - c * arC g u := by
      apply le_of_mul_le_mul_right (a := arC g u) _ hupos
      have hcancel : 2 / arC g u * arC g u = 2 :=
        div_mul_cancel₀ _ hupos.ne'
      nlinarith [sq_nonneg (aCS g u)]
    have hinv : 2 / arC g u ≤ 2 / arC g a :=
      div_le_div_of_nonneg_left (by norm_num) (cnw g ha) hfu
    have hmul : c * arC g a ≤ c * arC g u :=
      mul_le_mul_of_nonneg_left hfu hc.le
    have kF : 2 / arC g a ≤ c * arC g a / 2 := by
      apply (div_le_iff₀ (cnw g ha)).mpr
      nlinarith
    linarith
  let K := c * arC g a / 8
  let F (u : ℝ) := aCS g u + K * acJ g u
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      Qj F (aUO g u * (bGi g u + K)) u := by
    convert! (fme g (ha.trans_le hu.1)).add
      ((bGj g u).const_mul K) using 1
    dsimp only [aUO]
    ring
  have hanti : AntitoneOn F (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => mul_nonpos_of_nonneg_of_nonpos (cTf g u).le
        (by dsimp only [K]; linarith [kJ u (interior_subset hu)]))
  have h := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [F, K] at h
  have hb := ebQ D nY hsec hcomplete (ha.trans_le hab)
  have ha' := itG D nY hsec ha
  nlinarith
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem iuc (g : RiemannianMetric 3 cZ)
    (Q : ℝ) (hQ : 0 < Q) (r : ℝ) :
    arC (M13.ado g Q hQ) r =
      Real.sqrt Q * arC g r := by
  unfold arC aEZ
  rw [M13.bHZ, Real.sqrt_mul hQ.le]
  ring
theorem pA0 (g : RiemannianMetric 3 cZ)
    (Q : ℝ) (hQ : 0 < Q) (r : ℝ) :
    aUO (M13.ado g Q hQ) r =
      Real.sqrt Q * aUO g r := by
  unfold aUO ai8
  rw [M13.bHZ, Real.sqrt_mul hQ.le]
theorem pAg (g : RiemannianMetric 3 cZ)
    (Q : ℝ) (hQ : 0 < Q) {r : ℝ} (hr : 0 < r) :
    aCS (M13.ado g Q hQ) r = aCS g r := by
  have abK := ewC (M13.ado g Q hQ) hr
  have heq : arC (M13.ado g Q hQ) =
      fun s => Real.sqrt Q * arC g s :=
    funext (iuc g Q hQ)
  rw [heq] at abK
  have h := abK.unique ((ewC g hr).const_mul (Real.sqrt Q))
  rw [pA0] at h
  have xg : Real.sqrt Q * aUO g r ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hQ).ne' (cTf g r).ne'
  apply mul_left_cancel₀ xg
  simpa only [mul_assoc] using h
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Filter Set
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ :=
  EuclideanSpace.single i 1
private theorem extend_const (x v y : cZ) :
    FiberBundle.extend cZ (E := TangentSpace (𝓡 3))
      (x := x) v y = v := by
  simp only [FiberBundle.extend, trivializationAt_model_space_apply]
  have h := (trivializationAt cZ (TangentSpace (𝓡 3)) x).symmL_apply
    (R := ℝ) (b := y) (by change y ∈ univ; trivial) (y := v)
  simp only [TangentBundle.symmL_model_space] at h
  exact h.symm
private theorem xdt
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (x u a b c d : cZ) :
    D.j7 D.wX x ![u, a, b, c, d] =
      fderiv ℝ (fun y => D.jW y a b c d) x u -
        (D.jW x (D.aeZ u a x) b c d +
          D.jW x a (D.aeZ u b x) c d +
          D.jW x a b (D.aeZ u c x) d +
          D.jW x a b c (D.aeZ u d x)) := by
  have he (v : cZ) :
      FiberBundle.extend cZ (E := TangentSpace (𝓡 3))
        (x := x) v = fun _ => v := funext (extend_const x v)
  rw [D.e9f]
  dsimp only
  rw [he, he, he, he]
  rw [mvfderiv, mfderiv_eq_fderiv]
  rfl
theorem xdu
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (hD : D.adt) (x u a b c d : cZ) :
    |D.j7 D.wX x ![u, a, b, c, d]| ≤
      D.aah 1 x * g.cV x u * g.cV x a *
        g.cV x b * g.cV x c * g.cV x d := by
  obtain ⟨A, hA⟩ := (hD.2.2.1 _ _ hD.1).1 x
  simpa only [aO.aah,
    aO.aaC, Fin.prod_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero,
    mul_one, one_mul, mul_assoc] using
    bSa g
      (D.j7 D.wX) x A hA ![u, a, b, c, d]
variable {g : RiemannianMetric 3 cZ} (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
include D nY
theorem pyn {r : ℝ} (hr : 0 < r) :
    D.aeZ (e 2) (e 0) (r • e 2) =
      (r * bP5 g r) • e 0 := by
  have hx : (r • e 2 : cZ) ≠ 0 := by
    intro h
    have h' := congrArg (fun v : cZ => v 2) h
    exact hr.ne' (by simpa [e] using h')
  have hn : ‖r • e 2‖ = r := by
    simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h := itz D nY hx (e 2) (e 0)
  change D.aeZ (e 2) (e 0) (r • e 2) = _ at h
  rw [h, hn]
  ext i
  fin_cases i <;> simp [e, EuclideanSpace.inner_single_right]
  ring
theorem pyp {r : ℝ} (hr : 0 < r) :
    D.aeZ (e 2) (e 2) (r • e 2) =
      (r * (2 * bP5 g r + cB6 g r +
        cTe g r * r ^ 2)) • e 2 := by
  have hx : (r • e 2 : cZ) ≠ 0 := by
    intro h
    have h' := congrArg (fun v : cZ => v 2) h
    exact hr.ne' (by simpa [e] using h')
  have hn : ‖r • e 2‖ = r := by
    simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h := itz D nY hx (e 2) (e 2)
  change D.aeZ (e 2) (e 2) (r • e 2) = _ at h
  rw [h, hn]
  ext i
  fin_cases i <;> simp [e, EuclideanSpace.inner_single_right]
  ring
theorem pAX {r : ℝ} (hr : 0 < r) :
    Qj (fun s => a0W g s / ai8 g s)
      (D.j7 D.wX (r • e 2)
        ![e 2, e 0, e 2, e 0, e 2] /
          (aEZ g r * ai8 g r)) r := by
  let H (s : ℝ) := D.jW (s • e 2) (e 0) (e 2) (e 0) (e 2)
  let A := bP5 g r
  let B := 2 * bP5 g r + cB6 g r +
    cTe g r * r ^ 2
  let C := D.j7 D.wX (r • e 2)
    ![e 2, e 0, e 2, e 0, e 2]
  have hcov := xdt D (r • e 2) (e 2) (e 0) (e 2) (e 0) (e 2)
  rw [pyn D nY hr, pyp D nY hr,
    D.bnX, D.bxr,
    D.bN8, D.bst] at hcov
  have hH : Qj H (C + 2 * r * (A + B) * H r) r := by
    have hd := ((itW D (r • e 2)
      (e 0) (e 2) (e 0) (e 2)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).smul_const (e 2))
    have heq : fderiv ℝ (fun y => D.jW y (e 0) (e 2) (e 0) (e 2))
        (r • e 2) (e 2) = C + 2 * r * (A + B) * H r := by
      dsimp only [C, A, B, H]
      linarith
    convert! hd using 1
    simpa only [one_smul] using heq.symm
  have ha := ((dEG g).differentiable (by simp) r).hasDerivAt
  have hb := ((b2l g).differentiable (by simp) r).hasDerivAt
  rw [jQU g hr] at ha
  rw [jQV g hr] at hb
  have hab := ha.mul hb
  have habne : aEZ g r * ai8 g r ≠ 0 :=
    mul_ne_zero (a1W g r).ne' (az8 g r).ne'
  have hquot := hH.div hab habne
  have icY : Qj (fun s => H s /
      (aEZ g s * ai8 g s))
      (C / (aEZ g r * ai8 g r)) r := by
    convert! hquot using 1
    dsimp only [A, B, Pi.mul_apply]
    field_simp [(a1W g r).ne',
      (az8 g r).ne']
    ring
  have heq : (fun s => H s / (aEZ g s * ai8 g s))
      =ᶠ[𝓝 r] (fun s => a0W g s / ai8 g s) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    dsimp only [H]
    rw [(eUj D nY hs).2.1]
    field_simp [(a1W g s).ne', (az8 g s).ne']
  exact icY.congr_of_eventuallyEq heq.symm
theorem xdv
    (hD : D.adt) {r : ℝ} (hr : 0 < r) :
    |deriv (fun s => a0W g s / ai8 g s) r| ≤
      D.aah 1 (r • e 2) * aUO g r := by
  rw [(pAX D nY hr).deriv]
  have h0 : g.cV (r • e 2) (e 0) =
      Real.sqrt (aEZ g r) := by
    unfold RiemannianMetric.cV
    rw [eUk g nY]
    simp [e]
  have h2 : g.cV (r • e 2) (e 2) =
      Real.sqrt (ai8 g r) := by
    unfold RiemannianMetric.cV
    rw [eUk g nY]
    simp [e]
  have hnorm := xdu D hD
    (r • e 2) (e 2) (e 0) (e 2) (e 0) (e 2)
  rw [h0, h2] at hnorm
  have hden : 0 < aEZ g r * ai8 g r :=
    mul_pos (a1W g r) (az8 g r)
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ _ := hnorm
    _ = D.aah 1 (r • e 2) *
        Real.sqrt (ai8 g r) *
        Real.sqrt (aEZ g r) ^ 2 *
        Real.sqrt (ai8 g r) ^ 2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt (a1W g r).le,
        Real.sq_sqrt (az8 g r).le]
      dsimp only [aUO]
      ring
theorem w9w
    (hD : D.adt) {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbound : ∀ r ∈ Icc a b, D.aah 1 (r • e 2) ≤ L) :
    |a0W g b / ai8 g b -
      a0W g a / ai8 g a| ≤
        L * (acJ g b - acJ g a) := by
  let K (r : ℝ) := a0W g r / ai8 g r
  have hd (r : ℝ) (hr : r ∈ Icc a b) : Qj K (deriv K r) r :=
    (pAX D nY (ha.trans_le hr.1)).differentiableAt.hasDerivAt
  have hK (r : ℝ) (hr : r ∈ Icc a b) : |deriv K r| ≤ L * aUO g r :=
    (xdv D nY hD (ha.trans_le hr.1)).trans
      (mul_le_mul_of_nonneg_right (hbound r hr) (cTf g r).le)
  have hup : AntitoneOn (fun r => K r - L * acJ g r) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    · intro r hr
      exact ((hd r hr).sub
        ((bGj g r).const_mul L)).continuousAt.continuousWithinAt
    · intro r hr
      exact ((hd r (interior_subset hr)).sub
        ((bGj g r).const_mul L)).hasDerivWithinAt
    · intro r hr
      have h := (abs_le.mp (hK r (interior_subset hr))).2
      dsimp only [aUO] at h
      linarith
  have hlo : MonotoneOn (fun r => K r + L * acJ g r) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    · intro r hr
      exact ((hd r hr).add
        ((bGj g r).const_mul L)).continuousAt.continuousWithinAt
    · intro r hr
      exact ((hd r (interior_subset hr)).add
        ((bGj g r).const_mul L)).hasDerivWithinAt
    · intro r hr
      have h := (abs_le.mp (hK r (interior_subset hr))).1
      dsimp only [aUO] at h
      linarith
  apply abs_le.mpr
  constructor
  · have h := hlo ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    dsimp only [K] at h
    linarith
  · have h := hup ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    dsimp only [K] at h
    linarith
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w9Q
    (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ {g₀ : k5}
      (E : agj g₀)
      (NC : cSS E.flow)
      (t : ℕ → ℝ) (x : ℕ → cZ)
      (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
      (_htone : Tendsto t atTop (𝓝 1))
      (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
      (L : ab9 (afJ P E t x ht hR)
        (acV ⊤)) (j : ℕ),
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ N : nJ (L.limit.flow.metric 0), N.epsilon ≤ delta →
      N.connection = L.limit.flow.connection 0 →
      IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
      (∀ᶠ k in atTop,
        let f : L.limit.carrier.carrier → cZ := fun z =>
          ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        acF N.epsilon 0 (fun z v w =>
          (E.flow.connection (t (L.subsequence k))).aF (f N.j9.center) *
            oP (E.flow.metric (t (L.subsequence k)))
              (f ∘ N.j9.cO) z v w) ∧
        acF N.epsilon 0 (fun z v w =>
          (E.flow.connection (t (L.subsequence k))).aF (f N.tZ.center) *
            oP (E.flow.metric (t (L.subsequence k)))
              (f ∘ N.tZ.cO) z v w)) →
      ∀ᶠ k in atTop,
        let f : L.limit.carrier.carrier → cZ := fun z =>
          ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        ∃ C : nJ (E.flow.metric (t (L.subsequence k))),
          C.epsilon = N.epsilon ∧
          C.aan = 8 * N.aan + 16 / NC.kappa ∧
          C.connection = E.flow.connection (t (L.subsequence k)) ∧
          C.carrier = f '' N.carrier ∧ C.core = f '' N.core ∧
          C.vQ = f '' N.vQ ∧ C.aa4 = f '' N.aa4 ∧
          C.aqJ = N.aqJ := by
  obtain ⟨delta, hdelta, bLB⟩ := w9R P
  refine ⟨delta, hdelta, ?_⟩
  intro g₀ E NC t x ht htone hR L j
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro N cQH aeS hcompact hU aHH
  have ahJ := bLB E t x ht hR L j N cQH aeS hcompact hU
  have idr := w9S
    P E NC t x ht htone hR L j N aeS hcompact hU
  obtain ⟨w9T, _, hsize⟩ :=
    w7w P E t x ht hR L j N aeS hcompact hU
  obtain ⟨_, _, B, _, _, _, hB, w9U, _, hratio⟩ :=
    pzt P E t x ht hR L j N aeS hcompact hU
  obtain ⟨w9V, _, it9⟩ :=
    w7o P E t x ht hR L j N aeS hcompact hU
  have fWw : N.core ⊆ N.carrier := by
    rw [N.ar6]
    intro y hy
    exact (N.al8 ▸ interior_subset hy).1
  filter_upwards [aHH, ahJ, idr, eventually_ge_atTop j,
    eventually_ge_atTop w9T, eventually_ge_atTop w9U,
    eventually_ge_atTop w9V] with k jRG w9W w9X hj hks hkr hko
  dsimp only
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  let phi := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero htime
  have hsource : closure N.carrier ⊆ phi.source :=
    hU.trans (L.exhaustion.avu hj)
  apply N.w9Y (E.flow.metric (t (L.subsequence k)))
    (E.flow.connection (t (L.subsequence k))) phi hsource NC.kappa NC.aqS
  · intro p _
    exact E.ahx (ht (L.subsequence k)) p
  · exact jRG.1
  · exact jRG.2
  · exact (hsize k hks).1
  · refine ⟨B, hB, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact (hratio k hkr).2 y (subset_closure hy) z (subset_closure hz)
  · exact (hsize k hks).2
  · rintro _ ⟨y, hy, rfl⟩
    exact w9W y (N.ar6 ▸ hy |> interior_subset)
  · rintro _ ⟨y, hy, rfl⟩ r hr jg
    exact w9X y (subset_closure (fWw hy)) r hr jg
  · rintro _ ⟨y, hy, rfl⟩
    exact (it9 k hko y (subset_closure hy)).1.le
  · rintro _ ⟨y, hy, rfl⟩
    exact (it9 k hko y (subset_closure hy)).2.le
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
include nY in
theorem px0 :
    aEZ g 0 = ai8 g 0 := by
  let e (i : Fin 3) : cZ := EuclideanSpace.single i 1
  obtain ⟨A, hA⟩ := fmm (e 0)
  have hnorm : ‖e 0‖ = 1 := by simp [e]
  rw [hnorm, one_smul] at hA
  change aav A (e 2) = e 0 at hA
  have hz : aav A (0 : cZ) = 0 :=
    map_zero (Matrix.toEuclideanLin A.1)
  have h := nY A 0 (e 2) (e 2)
  rw [cJG] at h
  change g.jd (aav A 0)
    (aav A (e 2)) (aav A (e 2)) =
      g.jd 0 (e 2) (e 2) at h
  change g.jd (0 • e 2) (e 0) (e 0) =
    g.jd (0 • e 2) (e 2) (e 2)
  simpa only [hz, hA, zero_smul] using h
theorem pyh : ContDiff ℝ ∞ (arC g) :=
  contDiff_id.mul ((dEG g).sqrt
    (fun r => (a1W g r).ne'))
variable (hcomplete : mC g)
noncomputable def avv (s : ℝ) : ℝ :=
  arC g ((aAl g nY hcomplete).symm s)
theorem cbY :
    ContDiff ℝ ∞ (avv g nY hcomplete) :=
  (pyh g).comp
    (ebT g nY hcomplete)
theorem itI : avv g nY hcomplete 0 = 0 := by
  simp only [avv, ddc,
    arC, zero_mul]
theorem px9 :
    Function.Odd (avv g nY hcomplete) := by
  intro s
  simp only [avv, arC]
  rw [lRA g nY hcomplete s,
    w4s g nY]
  ring
theorem chC {s : ℝ} (hs : 0 < s) :
    0 < (aAl g nY hcomplete).symm s := by
  have h := (aAl g nY hcomplete).symm.strictMono hs
  rwa [ddc] at h
theorem cTg {s : ℝ} (hs : 0 < s) :
    0 < avv g nY hcomplete s :=
  cnw g (chC g nY hcomplete hs)
theorem eUp {s : ℝ} (hs : 0 < s) :
    Qj (avv g nY hcomplete)
      (aCS g ((aAl g nY hcomplete).symm s)) s := by
  let r := (aAl g nY hcomplete).symm s
  have hr : 0 < r := chC g nY hcomplete hs
  have hd := (ewC g hr).comp s
    (eUo g nY hcomplete s)
  convert! hd using 1
  change aCS g r = Real.sqrt (ai8 g r) *
    aCS g r * (Real.sqrt (ai8 g r))⁻¹
  field_simp [(Real.sqrt_pos.mpr (az8 g r)).ne']
theorem fWe {s : ℝ} (hs : 0 < s) :
    Qj (deriv (avv g nY hcomplete))
      (bGi g ((aAl g nY hcomplete).symm s)) s := by
  let q := (aAl g nY hcomplete).symm
  have hr : 0 < q s := chC g nY hcomplete hs
  have hd : Qj (fun a => aCS g (q a))
      (bGi g (q s)) s := by
    convert! (fme g hr).comp s
      (eUo g nY hcomplete s) using 1
    change bGi g (q s) = Real.sqrt (ai8 g (q s)) *
      bGi g (q s) * (Real.sqrt (ai8 g (q s)))⁻¹
    field_simp [(Real.sqrt_pos.mpr (az8 g (q s))).ne']
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with a ha
  exact (eUp g nY hcomplete ha).deriv
theorem jQ1 :
    Qj (avv g nY hcomplete) 1 0 := by
  have ha := ((dEG g).differentiable (by simp) 0).hasDerivAt
  have hd : Qj (arC g) (Real.sqrt (aEZ g 0)) 0 := by
    convert! (hasDerivAt_id (0 : ℝ)).mul (ha.sqrt (a1W g 0).ne') using 1
    simp only [id_eq, one_mul, zero_mul, add_zero]
  have hd' : Qj (arC g) (Real.sqrt (aEZ g 0))
      ((aAl g nY hcomplete).symm 0) := by
    rwa [ddc]
  have hc := hd'.comp 0 (eUo g nY hcomplete 0)
  rw [ddc, px0 g nY,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (az8 g 0)).ne'] at hc
  exact hc
theorem px7 (D : aO g)
    {s : ℝ} (hs : 0 < s) :
    D.aF ((aAl g nY hcomplete).symm s •
      EuclideanSpace.single (2 : Fin 3) 1) =
      2 * (1 - deriv (avv g nY hcomplete) s ^ 2) /
          avv g nY hcomplete s ^ 2 -
        4 * deriv (deriv (avv g nY hcomplete)) s /
          avv g nY hcomplete s := by
  let r := (aAl g nY hcomplete).symm s
  have hr : 0 < r := chC g nY hcomplete hs
  rw [(eUp g nY hcomplete hs).deriv,
    (fWe g nY hcomplete hs).deriv,
    itB D nY hr]
  change _ = 2 * (1 - aCS g r ^ 2) / arC g r ^ 2 -
    4 * bGi g r / arC g r
  calc
    _ = 2 * (cB5 g r / aEZ g r) +
        4 * (a0W g r / ai8 g r) := by ring
    _ = _ := by
      rw [fWd g hr,
        gGl g hr]
      ring
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem advX (g9 : kD.{u}) :
    ∀ A : aKf.{u},
      ∃ l8 : ℝ, 0 < l8 ∧ anJ * l8 ≤ A.l8 ∧
        ∀ {M : Type u} [Qb M]
          [Qg (Qd ℝ (Fin 3)) M]
          [Qi (𝓡 3) ∞ M] [Qf M] [Qk M]
          [T2Space M] [T3Space M] [SecondCountableTopology M]
          {F : uO.{u}} {T : ℝ},
          ∀ H : zX F T M,
            H.epsilon ≤ l8 →
              Nonempty (bjx H) :=
  (x6Z g9).limit
theorem pBk : eVw.{u} := by
  exact ⟨advX aXQ⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.abv1
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S T : Set X} {j : V2 → X}
    (P : uY e R j) (he : j3 e R)
    (fwO : ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-v) v))))
    {F : (V2 × ℝ) → X} (hF : e5 e F (Rim ×ˢ I))
    (hFi : InjOn F (Rim ×ˢ I)) (cW : MapsTo F (Rim ×ˢ I) (frontier R))
    (hcenter : ∀ z ∈ Rim, F (z, 0) = j z)
    (duP : IsOpen ((Subtype.val : frontier R → X) ⁻¹'
      (F '' (Rim ×ˢ Ioo (-1 : ℝ) 1))))
    (hS : IsClosed S) (hT : IsClosed T) (hcover : frontier R ⊆ S ∪ T)
    {U : Set Rim} (hU : IsOpen U) (ajN : ∀ z : Rim, j z ∈ S ∩ T → z ∈ U)
    {r : ℝ} (hr : 0 < r)
    (hlocal : ∀ z ∈ U, ∀ t ∈ I, |t| ≤ r →
      (F ((z : V2), t) ∈ S ∩ T ↔ j z ∈ S ∩ T)) :
    ∃ P' : uY e R j,
      P'.map '' (Disk ×ˢ I) ⊆ P.map '' (Disk ×ˢ I) ∧
      (∀ z ∈ Rim, ∀ t ∈ I,
        (P'.map (z, t) ∈ S ↔ j z ∈ S) ∧ (P'.map (z, t) ∈ T ↔ j z ∈ T)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P'.map '' (Disk ×ˢ Ioo (-v) v))) := by
  let f : Rim × I → X := fun p => F (p.1, p.2)
  have hf : Qm f := hF.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, p.2.property⟩)
  let : CompactSpace Rim := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V2) 1)
  have hc (z : Rim) : f (z, ⟨0, by norm_num⟩) = j z := hcenter z z.property
  obtain ⟨δ, hδ, aqC, _, hmarked⟩ :=
    abv3 hf hS hT
      (fun p => hcover (cW ⟨p.1.property, p.2.property⟩)) hU
      (fun z hz => ajN z ((hc z) ▸ hz)) hr (by
        intro z hz t ht
        simpa only [hc z] using hlocal z hz t t.property ht)
  obtain ⟨hG, hGi, bpx, hGc, hGo⟩ :=
    reh hF hFi cW hcenter duP hδ (by linarith)
  obtain ⟨a, ha, a8q, P', himage, fq, hopen⟩ :=
    P.rei he fwO (F ∘ bzp δ) hG hGi bpx hGc hGo
  refine ⟨P', himage, ?_, hopen⟩
  intro z hz t ht
  rw [fq z hz t ht]
  have habs : |a * t| ≤ 1 := abs_le.mpr ⟨by nlinarith [ht.1, ht.2],
    by nlinarith [ht.1, ht.2]⟩
  have abK : |δ * (a * t)| ≤ δ := by
    rw [abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left habs hδ.le).trans_eq (mul_one δ)
  have hI : δ * (a * t) ∈ I := by
    obtain ⟨hl, hu⟩ := abs_le.mp abK
    exact ⟨by linarith, by linarith⟩
  simpa only [f, hc, Function.comp_apply, gbn] using
    hmarked ⟨z, hz⟩ ⟨δ * (a * t), hI⟩ abK
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
set_option maxHeartbeats 4000000 in
theorem ank.aaAt
    {E X κ : Type u} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] [MetricSpace X] [Fintype κ] [DecidableEq κ]
    {e : ι → Qa X V3} {f : X → E}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    {R : Set X} (hR : Qe R) (aZc : j3 e R)
    (hKR : g '' K.space ⊆ R)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hSR : ∀ i, S i ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (u6 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (O₀ : κ → Set X) (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (hQ₀ : Qe (R \ ⋃ i, O₀ i)) (aVX : j3 e (R \ ⋃ i, O₀ i))
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ j, oG e (B₀ j))
    (a3r : Pairwise fun j k => Disjoint (B₀ j) (B₀ k))
    (a7b : ∀ j, B₀ j ⊆ closure (O₀ j.1))
    (aJg : frontier (R \ ⋃ i, O₀ i) = frontier R ∪ ⋃ j, B₀ j)
    (hno : ank e f (R \ ⋃ i, O₀ i))
    (J : SimplicialComplex ℝ E) (hJK : J ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (hmark : ∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ J.space)
    (hfc : Qm f) (hRc : IsConnected R) :
    Fintype.card κ + 1 ≤ Module.finrank (ZMod 2) (a3x.homology R 1) +
      4 * Nat.card (K.acf 3) + J.vertices.ncard := by
  classical
  have hcover := aZc.cover
  have kdZ : ∀ z ∈ K.space, g z ∈ (interior R)ᶜ ↔ z ∈ J.space := by
    intro z hz
    constructor
    · intro hn
      exact (hmark z hz).mp ⟨subset_closure (hKR ⟨z,hz,rfl⟩),hn⟩
    · intro hj
      exact ((hmark z hz).mpr hj).2
  have hSZ : Disjoint (⋃ i,S i) (interior R)ᶜ :=
    disjoint_left.mpr (fun x hx hn => hn (iUnion_subset hSR hx))
  obtain ⟨F₁,_,_,_,_,_,_,⟨s₁⟩,kd1,bPu,kd0,aaA2,_,hpos₁,
      sB₁,W₁,_,_,gRW,mH7,mH8,hO₁,fsT,mH9,_,mIa,b1p,etv,
      mIb,mIc,ctT,mIe⟩ :=
    aatz S sS hdis hcover aZc.compatible
      K J hK hJK g hg.continuousOn hgi isOpen_interior.isClosed_compl kdZ
      hSZ kO alO u6 Q hQ A hmap hA O₀ W₀ rfl hQ₀ aVX hO₀ aYm
      a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg f hf hg hreal hno subset_rfl
  have hunion : (⋃ i,F₁ '' S i) = F₁ '' (⋃ i,S i) := image_iUnion.symm
  obtain ⟨S₂,s₂,aaA3,_,qRd,in3,aaA4,aaA5,_,_,hpos₂,
      O₂,W₂,B₂,sB₂,hO₂,hCC₂,aaA8,kJc,hSC₂,aaBa,aaBb,hno₂,aaBd,aaBe,aaBf⟩ :=
    aawe (Z := (interior R)ᶜ)
      (fun i => F₁ '' S i) s₁ kd1
      K J hK hJK g hg hgi hKR hR aZc (fun i => (etv i).trans (fsT i))
      (fun _ hx => hx.2) isOpen_interior.isClosed_compl kdZ hf hreal
      (fun i => F₁ '' O₀ i) W₁ gRW mH7 mH8 hO₁ fsT mH9 mIa b1p etv
      (fun i => F₁ '' B₀ i) sB₁ mIb mIc ctT mIe
      (by simpa only [hunion] using bPu.mono_right subset_union_left)
      (by simpa only [hunion] using bPu.mono_right subset_union_right)
      (by simpa only [hunion] using kd0) aaA2 aZc.compatible hcover Q hQ A hmap hA
      (by simpa only [hunion] using hpos₁)
  have hS₂ : ∀ i, S₂ i ⊆ g '' K.space := by
    intro i x hx
    have hh := hreal x (interior_subset (qRd i hx))
    exact ⟨f x,hh.1,hh.2⟩
  exact hno₂.aaAj K hK g hg hgi Q hQ A hmap hA
    hR aZc hKR hf hreal S₂ s₂ hS₂ qRd aaA3 in3 aaA5 aaA4 hpos₂
    O₂ W₂ aaBa aaBb (fun i => (hO₂ i).1) (fun i => (hO₂ i).2) hCC₂ aaA8 kJc
    hSC₂ B₂ sB₂ aaBd aaBe aaBf J hJK hpure hmark hfc hRc
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab5R
    {E ι κ : Type*} [Qb E] [Zero E]
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {alpha beta : ℝ} (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < p)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p alpha beta))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p alpha beta) =
      rG phi ⁻¹' {(alpha : C0), (beta : C0)})
    (hI : ∀ side : Bool, alo e (rG phi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)))
    (hinj : ∀ side : Bool, ∀ x : (rG phi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X0)) x))
    (K : Bool → Set E) (hK : ∀ s, Qe (K s))
    {rho : ℝ} (jD : 0 < rho) (c : Bool → E × ℝ → X0)
    (hi : ∀ s, IsEmbedding (fun z : (K s ×ˢ Icc (-rho) rho : Set (E × ℝ)) => c s z))
    (hopen : ∀ s eps, 0 < eps → eps ≤ rho → IsOpen (c s '' (K s ×ˢ Ioo (-eps) eps)))
    (H : ∀ s, K s ≃ₜ
      (rG phi ⁻¹' {if s then (beta : C0) else (alpha : C0)} : Set X0))
    (hzero : ∀ s (x : K s), c s (x, 0) = H s x)
    (g : ∀ s, C(K s, C0 × C0)) (hg : ∀ s, IsCoveringMap (g s))
    (ad7 : ∀ s (x : K s) t, t ∈ Icc (-rho) rho →
      Q0 (q5 phi (c s (x, t))) =
        (g s x, (if s then (beta : C0) else (alpha : C0)) +
          (((if s then -1 else 1) * t : ℝ) : C0))) :
    (∃ f : H0 ≃ₜ H0,
      bbz e d (bjS (Fin 0) (Fin 3) L0 f) ∧
      Nonempty (phi.HomotopyRel ⟨f, f.continuous⟩ B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel ⟨f, f.continuous⟩ B0)) ∨
    ∃ side : Bool, c5Z e
      (rG phi ⁻¹' AddCircle.nV p
        (if side then beta else alpha) (if side then alpha + p else beta)) phi := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  obtain ⟨r, hr, _, alternatives⟩ := ab2o
    e d hd phi jw F ha hab hb he cW hI hinj K hK jD c hi hopen H hzero g hg ad7
  by_cases cs0 : ∃ side : Bool, c5Z e
      (rG phi ⁻¹' AddCircle.nV p
        (if side then beta else alpha) (if side then alpha + p else beta)) phi
  · exact Or.inr cs0
  left
  apply ab5S hd phi F ha hab hb he cW
  intro side
  obtain ⟨collar, cover, hB, _, hc, hci, _, cSI, _, hcover, kpN, alternative⟩ :=
    alternatives side
  have data := alternative.resolve_right (fun h => cs0 ⟨side, h⟩)
  have horder : (if side then beta else alpha) < (if side then alpha + p else beta) := by
    cases side <;> dsimp <;> linarith
  have oT : (if side then alpha + p else beta) < (if side then beta else alpha) + p := by
    cases side <;> dsimp <;> linarith
  obtain ⟨f, hf, hlocal, fO, ⟨G⟩⟩ := data.ab5T
    hd horder oT hB hr.le collar hc hci cSI cover hcover
      (fun x => kpN x 0 ⟨by linarith, hr.le⟩)
  have hcomp := ejM p (rG phi) ha hab hb cW
  have hR : rG phi ⁻¹' AddCircle.nV p
      (if side then beta else alpha) (if side then alpha + p else beta) =
      (if side then (interior (rG phi ⁻¹'
        AddCircle.nV p alpha beta))ᶜ
      else rG phi ⁻¹' AddCircle.nV p alpha beta) := by
    cases side
    · rfl
    · exact hcomp.symm
  refine ⟨bda f, hf.rst, ?_, ?_, ?_⟩
  · rw [bRj, ← hR]
    exact ⟨G⟩
  · intro x hx
    rw [← bw3, bRj]
    exact fO x (hR.symm.subset hx)
  · rw [bRj, ← hR]
    exact hlocal
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem ackf
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R) {r δ t₀ t₁ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hr1 : r < 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (j : Bool) {k : P2 → X}
    (hk : e5 e k (J ×ˢ J))
    (hki : IsEmbedding (fun p : J ×ˢ J => k p))
    (hkQ : MapsTo k (J ×ˢ J) (R \ U.map '' akT r))
    (aRx : ∀ p ∈ J ×ˢ J,
      k p ∈ frontier (R \ U.map '' akT r) ↔ p ∈ frontier (J ×ˢ J))
    (himage : k '' (J ×ˢ J) = (if j then f₁ '' T else f₀ '' S) ∩ (R \ U.map '' akT r))
    (hleft : ∀ t ∈ J, k (0,t) = a2n U r (true,if j then false else true)
      (0,(1-t)*t₀+t*t₁))
    (hright : ∀ t ∈ J, k (1,t) = a2n U r (false,if j then true else false)
      (0,(1-t)*t₀+t*t₁)) :
    ∃ (orientation : Bool → Bool) (ρ : ℝ) (F : E → X), 0 < ρ ∧ ρ < r ∧
      e5 e F (Rim ×ˢ I) ∧ InjOn F (Rim ×ˢ I) ∧
      MapsTo F (Rim ×ˢ I) (frontier (R \ U.map '' akT r)) ∧
      (∀ z ∈ Rim, F (z,0)=(k ∘ aBM.toRectangle) z) ∧
      IsOpen ((Subtype.val : frontier (R \ U.map '' akT r) → X) ⁻¹'
        (F '' (Rim ×ˢ Ioo (-1 : ℝ) 1))) ∧
      (∀ b t, t ∈ J → ∀ s ∈ I,
        F (a2l b t,s)=aIW U r ρ t₀ t₁ j b (sign (orientation b)*s,t)) ∧
      (∀ z ∈ Rim, ∀ s ∈ I,
        F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ J, z=a2l b t) := by
  obtain ⟨o,v,F,hv,hF,hi,hQ,hc,ho,amI⟩ := acjY
    U hR he hδ hδr hr1 horder j hk hki hkQ aRx himage hleft hright
  have hcenter (z : V2) (hz : z ∈ Rim) :
      F (z,0) ∈ (if j then f₁ '' T else f₀ '' S) := by
    rw [hc z hz]
    exact (himage.subset ⟨aBM.toRectangle z,
      aBM.toRectangle_bijOn.1 (sphere_subset_closedBall hz),rfl⟩).1
  obtain ⟨a,ha,a8q,_,asY,harm⟩ := acj1
    U hδ hδr hr1.le horder j hv hF.continuousOn hi hcenter amI
  obtain ⟨hG,hGi,hGQ,hGc,hGo⟩ := reh hF hi hQ hc ho ha (by linarith)
  refine ⟨o,δ*a/2,F ∘ bzp a,div_pos (mul_pos hδ ha) (by norm_num),
    by nlinarith,hG,hGi,hGQ,hGc,hGo,?_,?_⟩
  · intro b t ht s hs
    have abK : a*s ∈ Icc (-a) a := by constructor <;> nlinarith [hs.1,hs.2]
    change F (a2l b t,a*s)=_
    rw [harm b t ht _ abK,acka]
  · intro z hz s hs
    exact asY z hz (a*s) (by constructor <;> nlinarith [hs.1,hs.2])
end PoincareMT.aY.dO.Annuli.aqN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem ndH (o : Bool) :
    Function.Involutive (bzp (sign o)) := by
  intro p
  simp only [gbn, ejX]
theorem gYY (o : Bool) (B : Set V2) (a : ℝ) (p : E) :
    bzp (sign o) p ∈ B ×ˢ Icc (-a) a ↔ p ∈ B ×ˢ Icc (-a) a := by
  cases o <;> simp [sign, gbn, neg_le, and_comm]
theorem rxt (o : Bool) (B : Set V2) (a : ℝ) (p : E) :
    bzp (sign o) p ∈ B ×ˢ Ioo (-a) a ↔ p ∈ B ×ˢ Ioo (-a) a := by
  cases o <;> simp [sign, gbn, neg_lt, and_comm]
theorem ackg (o : Bool) (B : Set V2) (a : ℝ) :
    bzp (sign o) '' (B ×ˢ Icc (-a) a) = B ×ˢ Icc (-a) a := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (gYY o B a q).mpr hq
  · intro hp
    exact ⟨_, (gYY o B a p).mpr hp,
      ndH o p⟩
theorem ackh (o : Bool) (B : Set V2) (a : ℝ) :
    bzp (sign o) '' (B ×ˢ Ioo (-a) a) = B ×ˢ Ioo (-a) a := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (rxt o B a q).mpr hq
  · intro hp
    exact ⟨_, (rxt o B a p).mpr hp,
      ndH o p⟩
theorem acjP
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    {F : E → X} {r ρ t₀ t₁ : ℝ} {side : Bool} (o : Bool → Bool)
    (i13 : o false = o true)
    (amI : ∀ b t, t ∈ J → ∀ s ∈ I,
      F (a2l b t, s) = aIW U r ρ t₀ t₁ side b (sign (o b) * s, t)) :
    ∀ b t, t ∈ J → ∀ s ∈ I,
      (F ∘ bzp (sign (o false))) (a2l b t, s) =
        aIW U r ρ t₀ t₁ side b (s, t) := by
  have ayt (b : Bool) : o b = o false := by
    cases b
    · rfl
    · exact i13.symm
  intro b t ht s hs
  have bj3 : sign (o false) * s ∈ I := by
    have h := (gYY (o false) univ 1 ((0 : V2), s)).mpr ⟨trivial, hs⟩
    exact h.2
  change F (a2l b t, sign (o false) * s) = _
  rw [amI b t ht _ bj3, ayt b, ejX]
theorem acjQ
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    {F : E → X} {r : ℝ} (o : Bool)
    (ahi : ∀ z ∈ Rim, ∀ s ∈ I,
      F (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ J, z = a2l b t) :
    ∀ z ∈ Rim, ∀ s ∈ I,
      (F ∘ bzp (sign o)) (z, s) ∈ U.map '' arn r ↔
        ∃ b : Bool, ∃ t ∈ J, z = a2l b t := by
  intro z hz s hs
  exact ahi z hz (sign o * s)
    ((gYY o Rim 1 (z, s)).mpr ⟨hz, hs⟩).2
theorem acjO
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (o : Bool) :
    ∃ Q : uY e R j,
      Q.map = P.map ∘ bzp (sign o) ∧
      (∀ a : ℝ, Q.map '' (Disk ×ˢ Icc (-a) a) = P.map '' (Disk ×ˢ Icc (-a) a)) ∧
      ∀ a : ℝ, Q.map '' (Disk ×ˢ Ioo (-a) a) = P.map '' (Disk ×ˢ Ioo (-a) a) := by
  have hmap : MapsTo (bzp (sign o)) (Disk ×ˢ I) (Disk ×ˢ I) :=
    fun p hp => (gYY o Disk 1 p).mpr hp
  have hball := (arl (ι := Fin 2)).prod
    (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have jg : fF (bzp (sign o)) K.space :=
    ⟨K, hK, rfl, K.wY _⟩
  have hPL : e5 e (P.map ∘ bzp (sign o)) (Disk ×ˢ I) := by
    have h := P.polyhedral.afH K hK jg
      (fun _ hp => hmap (hKs.subset hp))
    exact hKs ▸ h
  have hi : InjOn (P.map ∘ bzp (sign o)) (Disk ×ˢ I) := by
    intro x hx y hy hxy
    exact (ndH o).injective (P.injective (hmap hx) (hmap hy) hxy)
  let : CompactSpace (Disk ×ˢ I : Set E) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
  let Q : uY e R j := {
    map := P.map ∘ bzp (sign o)
    polyhedral := hPL
    injective := hi
    embedding := hPL.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hi x.property y.property hxy))
    inside := P.inside.comp hmap
    central := by
      intro z hz
      simpa using P.central z hz
    proper := fun x hx => P.proper (bzp (sign o) x) (hmap hx) }
  refine ⟨Q, rfl, ?_, ?_⟩
  · intro a
    exact (image_comp P.map (bzp (sign o)) _).trans
      (congrArg (image P.map) (ackg o Disk a))
  · intro a
    exact (image_comp P.map (bzp (sign o)) _).trans
      (congrArg (image P.map) (ackh o Disk a))
end PoincareMT.aY.dO.Annuli.aqN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acke
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R W Q : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : V2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (P : uY e Q j) (F : V2 × ℝ → X)
    (r : ℝ) (side : Bool) (o : Bool → Bool)
    {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hwρ : w / ρ ≤ 1)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z, s) = F (z, (w / ρ) * s))
    (amI : ∀ b t, t ∈ I → ∀ s ∈ J,
      F (a2l b t, s) = aIW U r ρ 0 1 side b (sign (o b) * s, t)) :
    ∀ b t, t ∈ I → ∀ s ∈ J,
      P.map (a2l b t, s) = aIW U r w 0 1 side b (sign (o b) * s, t) := by
  intro b t ht s hs
  have ha : 0 < w / ρ := div_pos hw hρ
  have has : (w / ρ) * s ∈ J := by
    constructor <;> nlinarith [hs.1, hs.2]
  rw [hmark _ (i1Y ht) s hs, amI b t ht _ has]
  simp only [aIW, Function.comp_apply, cM5]
  apply congrArg (a2n U r (b, if side then !b else b))
  apply Prod.ext
  · dsimp
    calc
      ρ * (sign b * (sign (o b) * (w / ρ * s))) =
          (ρ * (w / ρ)) * (sign b * (sign (o b) * s)) := by ring
      _ = w * (sign b * (sign (o b) * s)) := by rw [mul_div_cancel₀ _ hρ.ne']
  · rfl
end PoincareMT.aY.dO.Annuli.aqN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.cqa
open aht aht.aAr aqN aef
open bgt bsa b8i
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "DiskV" => closedBall (0 : V2) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acoa
    {X ι E₀ E₁ : Type} [Qb X] [T2Space X]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (hI : alo e R) (hconn : IsPreconnected R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r < 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (DiskV ×ˢ J)) ((P true).map '' (DiskV ×ˢ J)))
    (hopen : ∀ b, ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P b).map '' (DiskV ×ˢ Ioo (-v) v))))
    {g₀ : E₀ → X} {g₁ : E₁ → X} {c₀ q₀ : Set E₀} {c₁ q₁ : Set E₁}
    (hc₀ : c8 P2 c₀ q₀) (hc₁ : c8 P2 c₁ q₁)
    (hg₀ : e5 e g₀ c₀) (hg₁ : e5 e g₁ c₁)
    (hi₀ : InjOn g₀ c₀) (hi₁ : InjOn g₁ c₁)
    (cL5 : (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {0})) = g₀ '' q₀)
    (c59 : (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {1})) = g₁ '' q₁)
    (aWG : ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∩ (g₀ '' c₀) = g₀ '' q₀)
    (a4L : ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∩ (g₁ '' c₁) = g₁ '' q₁)
    (eCB : Disjoint (g₀ '' c₀) (g₁ '' c₁))
    (e5r : g₀ '' c₀ ⊆ frontier R \
      (U.map '' akT r ∪ (P false).acw ∪ (P true).acw))
    (e5s : g₁ '' c₁ ⊆ frontier R \
      (U.map '' akT r ∪ (P false).acw ∪ (P true).acw)) :
    ∃ H : (((⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀ : Set X) × I) ≃ₜ R,
      (∀ x, (H (x, ⟨0, by norm_num⟩) : X) = x) ∧
      range (fun x => (H (x, ⟨1, by norm_num⟩) : X)) =
        (⋃ i, range (fun z => a0g U P r i (z, ⟨1, by norm_num⟩))) ∪
          g₁ '' c₁ ∧
      (∀ i z t, (H (⟨a4Z U P r i z,
        Or.inl (mem_iUnion.mpr ⟨i, mem_range_self z⟩)⟩, t) : X) =
          a0g U P r i (z, t)) ∧
      (∃ (k : P2 × ℝ → X)
        (q : Disk → ((⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀ : Set X)),
        e5 e k (Disk ×ˢ I) ∧ InjOn k (Disk ×ˢ I) ∧
        (∀ z, (q z : X) = k (z, 0)) ∧ range (fun z => (q z : X)) = g₀ '' c₀ ∧
        ∀ z t, (H (q z, t) : X) = k (z, t)) ∧
      (∀ x t, (H (x, t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      (∀ (x : ((⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀ : Set X)),
        connectedComponentIn (frontier R) (x : X) =
          ((⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀) ∧
        connectedComponentIn (frontier R) (H (x, ⟨1, by norm_num⟩) : X) =
          (⋃ i, range (fun z => a0g U P r i (z, ⟨1, by norm_num⟩))) ∪ g₁ '' c₁) ∧
      ∃ (a : Finset R) (G : X → (a → ℝ × V3))
        (HG : ((G '' ((⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀)) ×ˢ I) ≃ₜ (G '' R)),
        Qm G ∧
        (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
        (∀ x ∈ R, ∀ y : X, G x = G y → x = y) ∧
        HG.f8 ∧ HG.symm.f8 ∧
        (∀ (x : ((⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀ : Set X)) (t : I),
          (HG ⟨(G x, t), ⟨mem_image_of_mem G x.property, t.property⟩⟩ :
          a → ℝ × V3) = G (H (x, t))) ∧
        ∀ x ∈ R, ∃ (i : ι) (V : Set X) (b : (a → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ G) (e i) V := by
  classical
  obtain ⟨Q, hmap, _, hQc, _, bd0, ⟨ball⟩⟩ :=
    acob U hR hI hconn hw hr1 P F ρ
      hρ hρr hwρ hmark amI ahi hdis hopen hc₀ hc₁ hg₀ hg₁ hi₀ hi₁
      cL5 c59 aWG a4L eCB e5r e5s
  have hclosed (b : Bool) : (P b).wR ⊆ (P b).map '' (DiskV ×ˢ J) := by
    apply image_mono
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have fwf := hdis.mono (hclosed false) (hclosed true)
  have bYP : Disjoint (P false).wR Q.wR := by
    simpa only [uY.wR, hmap] using fwf
  have aEU : IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
      (P false).acw) := hopen false (1/2) (by norm_num) (by norm_num)
  have bkR : IsOpen ((Subtype.val : (P false).vY → X) ⁻¹' Q.acw) := by
    have hinc : Qm (Set.inclusion
        (show (P false).vY ⊆ R \ U.map '' akT r from sdiff_subset)) :=
      continuous_inclusion _
    rw [uY.acw, hmap]
    exact (hopen true (1/2) (by norm_num) (by norm_num)).preimage hinc
  obtain ⟨b, hb, hbi, hinter, hcover, ha, hai, aM5, p8, neo⟩ :=
    acn4 U hR hI.1 hw hr1.le P F ρ hρ hρr hwρ
      hmark amI ahi Q hmap bYP aEU bkR
  have ow := nec U hR hI.1 hw hr1.le P F ρ
    hρ hρr hwρ hmark amI ahi Q hmap bYP aEU bkR
  have krS : dii b '' ((sphere (0 : P2) 1) ×ˢ I) =
      (⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
        ((P false).agy ∪ (P true).agy) := by
    rw [aM5, i2q U P]
    exact ow.1
  have hball : adW e Q.vY
      (dii b '' ((sphere (0 : P2) 1) ×ˢ I) ∪ (g₀ '' c₀ ∪ g₁ '' c₁)) := by
    rw [krS]
    exact ball
  obtain ⟨HB₀, k, bhZ, hkv, hki, aMM, aT9, acR, i2v, fOX⟩ :=
    acoc hI.1.compatible hc₀ hc₁ ha hai
      hg₀ hg₁ hi₀ hi₁ ((neo 0 (by norm_num)).trans cL5)
      (c59.symm.trans (neo 1 (by norm_num)).symm)
      (by rw [krS, inter_comm]; exact aWG)
      (by rw [krS, inter_comm]; exact a4L) eCB.symm hball
  obtain ⟨HN, gY9, c9f, _⟩ := ry3 U hR hI.1 hw
    hr1.le P F ρ hρ hρr hwρ hmark amI ahi fwf
  have hr : 0 < r := (hρ false).trans (hρr false)
  let : CompactSpace (⋃ i, range (a4Z U P r i)) :=
    isCompact_iff_compactSpace.mp (acn0 U P hr hr1.le)
  have hwr : w / 2 < r := by
    have h := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  obtain ⟨HB, hHB, e5t, rzf, rzg⟩ :=
    acod U hw hwr P gY9 hbi p8
      hkv aT9 hinter
  have acoe : range (fun x => (HN (x, ⟨0, by norm_num⟩) : X)) =
      (⋃ i, range (a4Z U P r i)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change (HN (y, ⟨0, by norm_num⟩) : X) ∈ _
      rw [c9f]
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, c9f _⟩
  have aO8 : range (fun y => (HB (y, ⟨0, by norm_num⟩) : X)) = g₀ '' c₀ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change (HB (y, ⟨0, by norm_num⟩) : X) ∈ _
      rw [hHB]
      exact acR.subset ⟨(y, 0), ⟨y.property, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, hzx⟩ := acR.symm.subset hx
      have ht' : t = 0 := ht
      subst t
      exact ⟨⟨z, hz⟩, (hHB _ _).trans hzx⟩
  have hbase := congrArg₂ (fun A B : Set X => A ∪ B) acoe aO8
  let H := ((Homeomorph.setCongr hbase.symm).prodCongr (Homeomorph.refl I)).trans
    (e5t.trans (Homeomorph.setCongr hcover))
  have sO (t : I) : range (fun x => (H (x, t) : X)) =
      range (fun x => (HN (x, t) : X)) ∪ range (fun z => (HB (z, t) : X)) := by
    rw [← bRq.acnZ _ _ (fun p => (HN p : X)) (fun p => (HB p : X))
      (fun p => (e5t p : X)) rzf rzg t]
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨⟨y, hbase.symm.subset y.property⟩, hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨y, hbase.subset y.property⟩, hy⟩
  have acof (t : I) : range (fun x => (HN (x, t) : X)) =
      ⋃ i, range (fun z => a0g U P r i (z, t)) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      rcases mem_iUnion.mp hy with ⟨i, z, rfl⟩
      exact mem_iUnion.mpr ⟨i, z, (gY9 i z t).symm⟩
    · intro hx
      rcases mem_iUnion.mp hx with ⟨i, z, rfl⟩
      exact ⟨⟨a4Z U P r i z, mem_iUnion.mpr ⟨i, mem_range_self z⟩⟩,
        gY9 i z t⟩
  have dxS : range (fun y => (HB (y, ⟨1, by norm_num⟩) : X)) = g₁ '' c₁ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change (HB (z, ⟨1, by norm_num⟩) : X) ∈ _
      rw [hHB]
      exact (i2v _ ⟨z.property, by norm_num⟩).mpr rfl
    · intro hx
      have hxB : x ∈ Q.vY := hball.aoY (Or.inr (Or.inr hx))
      obtain ⟨⟨z, t⟩, hp, hzx⟩ := aMM.symm.subset hxB
      have ht : t = 1 := (i2v _ hp).mp (hzx.symm ▸ hx)
      subst t
      exact ⟨⟨z, hp.1⟩, (hHB _ _).trans hzx⟩
  have hHN (x : (⋃ i, range (a4Z U P r i))) (t : I) :
      (H (⟨x, Or.inl x.property⟩, t) : X) = HN (x, t) := by
    change (e5t (⟨x, _⟩, t) : X) = HN (x, t)
    have hx : (⟨x, hbase.symm.subset (Or.inl x.property)⟩ :
        ↥(range (fun y => (HN (y, ⟨0, by norm_num⟩) : X)) ∪
          range (fun y => (HB (y, ⟨0, by norm_num⟩) : X)))) =
        ⟨(HN (x, ⟨0, by norm_num⟩) : X), Or.inl (mem_range_self x)⟩ :=
      Subtype.ext        (c9f x).symm
    rw [hx, rzf]
  let q : Disk → ((⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀ : Set X) :=
    fun z => ⟨(HB (z, ⟨0, by norm_num⟩) : X),
      Or.inr (aO8.subset (mem_range_self z))⟩
  have hq (z : Disk) (t : I) : (H (q z, t) : X) = k (z, t) :=
    (rzg z t).trans (hHB z t)
  have krT : InjOn k (Disk ×ˢ I) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hki.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have rzh := krO U hR hI.1 hw hr1.le P F ρ
    hρ hρr hwρ hmark amI ahi
  have acog : ∀ z ∈ sphere (0 : P2) 1, ∀ t ∈ I,
      dii b (z, t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
    intro z hz t ht
    have hx := (neo t ht).subset (mem_image_of_mem (dii b)
      (show (z, t) ∈ sphere (0 : P2) 1 ×ˢ {t} from ⟨hz, rfl⟩))
    rcases mem_iUnion.mp hx with ⟨i, ⟨u, v⟩, ⟨hu, hv⟩, heq⟩
    have hv' : v = t := hv
    subst v
    obtain ⟨l, p, hp, hpoint⟩ := i2j U P hw hwr i hu
    rw [← heq, hpoint t]
    exact rzh l hp ht
  have acoh {z : P2} (hz : z ∈ Disk) {t : ℝ} (ht : t ∈ I) :
      k (z, t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
    apply acn9 hQc.isClosed
      (fun _ hx => hcover.subset (Or.inr hx)) krT aMM aT9 acR i2v fOX
      _ (e5r.trans sdiff_subset) (e5s.trans sdiff_subset) acog hz ht
    rw [krS]
    exact bd0
  have bDZ : ∀ x t, (H (x, t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
    intro x t
    rcases x.property with hx | hx
    · rcases mem_iUnion.mp hx with ⟨i, z, hz⟩
      have hxz : x = ⟨a4Z U P r i z,
          Or.inl (mem_iUnion.mpr ⟨i, mem_range_self z⟩)⟩ := Subtype.ext hz.symm
      have hv := (hHN ⟨a4Z U P r i z, mem_iUnion.mpr ⟨i, mem_range_self z⟩⟩ t).trans
        (gY9 i z t)
      rw [hxz, hv]
      exact rzh i z.property t.property
    · obtain ⟨z, hz⟩ := aO8.symm.subset hx
      have hxq : x = q z := Subtype.ext hz.symm
      rw [hxq, hq]
      exact acoh z.property t.property
  have hzero : ∀ x, (H (x, ⟨0, by norm_num⟩) : X) = x := by
    intro x
    rcases x.property with hx | hx
    · exact (hHN ⟨x, hx⟩ ⟨0, by norm_num⟩).trans (c9f _)
    · obtain ⟨z, hz⟩ := aO8.symm.subset hx
      have hxq : x = q z := Subtype.ext hz.symm
      rw [hxq, hq]
      exact (hHB z ⟨0, by norm_num⟩).symm
  have rzi : range (fun x => (H (x, ⟨1, by norm_num⟩) : X)) =
      (⋃ i, range (fun z => a0g U P r i (z, ⟨1, by norm_num⟩))) ∪ g₁ '' c₁ := by
    rw [sO, acof, dxS]
  have oL := bRq.acnJ hR hconn H bDZ
  choose K hK hKs using fun i => acn2 hr i
  have acoi (i) : e5 e (e5q U P k i) ((K i).space ×ˢ I) := by
    rw [hKs]
    exact (rzc U P hr hr1.le bhZ krT i).1
  have acoj (i) : InjOn (e5q U P k i) ((K i).space ×ˢ I) := by
    rw [hKs]
    exact (rzc U P hr hr1.le bhZ krT i).2
  have ner : (⋃ i, e5q U P k i '' ((K i).space ×ˢ {0})) =
      (⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀ := by
    simp_rw [hKs]
    rw [acn3, acR]
  have acok : ∀ i (x : (K i).space) (t : I),
      (H (⟨e5q U P k i (x, 0), ner ▸ mem_iUnion.mpr
        ⟨i, ⟨(x, 0), ⟨x.property, rfl⟩, rfl⟩⟩⟩, t) : X) =
        e5q U P k i (x, t) := by
    intro i x t
    cases i with
    | none =>
      let z : Disk := ⟨x, (hKs none).subset x.property⟩
      have hxq : (⟨k (x, 0), ner ▸ mem_iUnion.mpr
          ⟨none, ⟨(x, 0), ⟨x.property, rfl⟩, rfl⟩⟩⟩ :
          ↥((⋃ i, range (a4Z U P r i)) ∪ g₀ '' c₀)) = q z :=
        Subtype.ext (hHB z ⟨0, by norm_num⟩).symm
      change (H (⟨k (x, 0), _⟩, t) : X) = k (x, t)
      rw [hxq]
      exact hq z t
    | some i =>
      let z : bRp r i := ⟨x, (hKs (some i)).subset x.property⟩
      exact (hHN ⟨a4Z U P r i z, mem_iUnion.mpr ⟨i, mem_range_self z⟩⟩ t).trans
        (gY9 i z t)
  have r7 := bRq.acnK hI.1 hR K hK
    (e5q U P k) acoi acoj ner H acok
  refine ⟨H, hzero, rzi, ?_,
    ⟨k, q, bhZ, krT, fun z => hHB z ⟨0, by norm_num⟩, aO8, hq⟩,
    bDZ, ?_, r7⟩
  · intro i z t
    exact (hHN ⟨a4Z U P r i z, mem_iUnion.mpr ⟨i, mem_range_self z⟩⟩ t).trans
      (gY9 i z t)
  · intro x
    refine ⟨?_, (oL.2.2.2 x).trans rzi⟩
    simpa only [hzero, Subtype.range_coe] using oL.2.2.1 x
end PoincareMT.aY.dO.Annuli.cqa
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped PoincareMT.qEt
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem rawLocalSurgeryTopology : ljP.{u} :=
  ⟨M38.exists_raw_local_surgery_topology_data⟩
end PoincareMT
end
