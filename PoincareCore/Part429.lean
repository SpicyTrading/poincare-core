/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Int.Interval
import PoincareCore.Part425
import PoincareCore.Part426
import PoincareCore.Part427
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => ContMDiff
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => Diffeomorph
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => IsManifold
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vyy (q : G.Point)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal q))
    (hb : ∀ i j, G.e9.q8.inner q (b i) (b j) = if i = j then 1 else 0)
    (A : G.Horizontal q) :
    (∑ i, (G.e9.q8.inner q A (b i)) ^ 2) =
      G.e9.q8.inner q A A := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have hbo : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  have h := (b.toOrthonormalBasis hbo).sum_sq_inner_left A
  change (∑ i, (inner ℝ A (b i)) ^ 2) = inner ℝ A A
  simpa only [Module.Basis.coe_toOrthonormalBasis, real_inner_self_eq_norm_sq] using h
theorem iig
    {T τ₁ : ℝ} (x q : G.Point) (b : Module.Basis (Fin n) ℝ (G.Horizontal q))
    (hb : ∀ i j, G.e9.q8.inner q (b i) (b j) = if i = j then 1 else 0)
    (A : G.Horizontal q) (c : ℝ)
    (hd : ∀ V : G.Horizontal q,
      mvfderiv (gI n) (azw G T τ₁ x) q V.val =
        G.e9.q8.inner q A V / c) :
    dCk (T := T) (τ₁ := τ₁) G x q b =
      G.e9.q8.inner q A A / c ^ 2 := by
  unfold dCk
  simp_rw [hd, div_pow]
  rw [← Finset.sum_div, vyy q b hb A]
private theorem eQC {q r : G.Point} (h : q = r) (A : G.Horizontal q) :
    G.e9.q8.inner r (h ▸ A) (h ▸ A) =
      G.e9.q8.inner q A A := by
  cases h
  rfl
theorem vyz
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T : ℝ} {x : G.Point} (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal (E.gamma Z s)))
    (hb : ∀ i j, G.e9.q8.inner (E.gamma Z s) (b i) (b j) =
      if i = j then 1 else 0) :
    dCk (T := T) (τ₁ := 0) G x (E.gamma Z s) b =
      G.e9.q8.inner ((E.adZ Z s hs hpos).curve s)
        ((E.adZ Z s hs hpos).zP s)
        ((E.adZ Z s hs hpos).zP s) / (4 * s ^ 2) := by
  rw [iig x (E.gamma Z s) b hb
    (hpoint ▸ (E.adZ Z s hs hpos).zP s) (2 * s)
    (jEI v8 jo j5 E hs hpos hz hpoint),
    eQC hpoint]
  congr 1
  ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace d9
variable {M : Type*} [Qb M]
  [Qf (Qd ℝ (Fin 3)) M] [Ql (𝓡 3) ∞ M]
  [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pWC (N : d9 g)
    (hN : N.IsSeparating) {T V : Set M} (hT : IsPreconnected T) (hV : IsPreconnected V)
    {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) 0)
    (foB : Disjoint T (range (fun q : aZ => N.cO (q, s))))
    (fZU : Disjoint V (range (fun q : aZ => N.cO (q, s))))
    (hneg : N.region (-N.epsilon⁻¹) s ⊆ V)
    (hpos : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ T) : Disjoint T V := by
  apply disjoint_left.mpr
  intro x hxT hxV
  have hi := inv_pos.mpr N.epsilon_pos
  have g0Z : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨hs.1, hs.2.trans hi⟩
  obtain ⟨r, hr, hrN, hbound⟩ := N.bPw (fun _ => s)
    continuous_const (fun _ => g0Z)
  let e := N.bv1 hr hrN (fun _ => s) continuous_const hbound
  let W := e.symm '' (T ∪ V)
  have hW : IsPreconnected W :=
    (hT.union x hxT hxV hV).image e.symm e.symm.continuous.continuousOn
  have fr0 : Disjoint W N.lK := by
    apply disjoint_left.mpr
    rintro y ⟨z, hz, heq⟩ hy
    have ia7 : z ∈ range (fun q : aZ => N.cO (q, s)) := by
      rw [← N.b1S hr hrN (fun _ => s)
        continuous_const hbound]
      refine ⟨y, hy, ?_⟩
      rw [← heq, e.apply_symm_apply]
    exact disjoint_left.mp (disjoint_union_left.mpr ⟨foB, fZU⟩) hz ia7
  have nT (t : ℝ) (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
      (hout : t < -r ∨ r < t) (q : aZ) :
      e (N.cO (q, t)) = N.cO (q, t) := by
    apply N.bXx hr hrN (fun _ => s) continuous_const hbound
    intro hk
    have jU := ((N.bPx (neg_lt_neg hrN) hrN).mp hk).2
    rw [N.aib ⟨mem_univ _, ht⟩] at jU
    exact hout.elim (fun h => (not_le_of_gt h) jU.1)
      (fun h => (not_le_of_gt h) jU.2)
  let q := (N.dD N.center).1
  let tpos := (max r (N.epsilon⁻¹ / 2) + N.epsilon⁻¹) / 2
  have qgx : max r (N.epsilon⁻¹ / 2) < N.epsilon⁻¹ := max_lt hrN (by linarith)
  have htpos : tpos ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    dsimp [tpos]
    constructor <;> linarith [le_max_right r (N.epsilon⁻¹ / 2)]
  have aduI : r < tpos := by dsimp [tpos]; linarith [le_max_left r (N.epsilon⁻¹ / 2)]
  have aduJ : N.epsilon⁻¹ / 2 < tpos := by
    dsimp [tpos]; linarith [le_max_right r (N.epsilon⁻¹ / 2)]
  let eFp := -(max r (-s) + N.epsilon⁻¹) / 2
  have afDh : max r (-s) < N.epsilon⁻¹ := max_lt hrN (by linarith [hs.1])
  have aOw : eFp ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    dsimp [eFp]
    constructor <;> linarith [le_max_left r (-s)]
  have aduK : eFp < -r := by dsimp [eFp]; linarith [le_max_left r (-s)]
  have aduL : eFp < s := by dsimp [eFp]; linarith [le_max_right r (-s)]
  have hzpos : N.cO (q, tpos) ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
    refine ⟨N.acj ⟨mem_univ _, htpos⟩, ?_⟩
    rw [N.aib ⟨mem_univ _, htpos⟩]
    exact ⟨aduJ, htpos.2⟩
  have bLR : N.cO (q, eFp) ∈ N.region (-N.epsilon⁻¹) s := by
    refine ⟨N.acj ⟨mem_univ _, aOw⟩, ?_⟩
    rw [N.aib ⟨mem_univ _, aOw⟩]
    exact ⟨aOw.1, aduL⟩
  have rWS : N.cO (q, tpos) ∈ W := by
    refine ⟨N.cO (q, tpos), Or.inl (hpos hzpos), ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, nT tpos htpos (Or.inr aduI)]
  have aduM : N.cO (q, eFp) ∈ W := by
    refine ⟨N.cO (q, eFp), Or.inr (hneg bLR), ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, nT eFp aOw (Or.inl aduK)]
  have xO : W ⊆ connectedComponent N.center := by
    rw [connectedComponent_eq (N.bhJ hzpos.1)]
    exact hW.subset_connectedComponent rWS
  apply N.fnR hN hW xO fr0
  exact ⟨⟨_, aduM, bLR.1, bLR.2.1, bLR.2.2.trans hs.2⟩,
    ⟨_, rWS, hzpos.1, by linarith [hzpos.2.1], hzpos.2.2⟩⟩
end d9
namespace aaz
theorem aduN :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qd ℝ (Fin 3)) M] [Ql (𝓡 3) ∞ M]
        [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
        (P : d9 g), ε ≤ ε₀ → P.epsilon = ε →
        ∀ a ∈ C.shape.active, (C.b9 a).IsSeparating →
        (C.b9 a).region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ P.carrier →
        P.carrier ∩ (C.b9 a).carrier ⊆
          P.region (-ε⁻¹ / 2) ε⁻¹ ∩ (C.b9 a).region (-ε⁻¹) (ε⁻¹ / 2) →
        ∀ j ∈ C.shape.active, a ≤ j →
          Disjoint (C.b9 j).carrier (P.region (-ε⁻¹) (-ε⁻¹ / 2)) := by
  obtain ⟨ε₀, hε₀, cQ, r7⟩ := d9.gDf.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C P hε heP a ha hsep hneg ars j hj haj
  have heA := C.aaX a ha
  have aqp : 0 < ε := heA ▸ (C.b9 a).epsilon_pos
  have hi := inv_pos.mpr aqp
  rcases eq_or_lt_of_le haj with rfl | haj
  · apply disjoint_left.mpr
    intro x hxA hxP
    exact (not_lt_of_ge (ars ⟨hxP.1, hxA⟩).1.2.1.le) hxP.2.2
  have aaD : Ioc a j ⊆ C.shape.active :=
    fun i hi => C.shape.cIw.out ha hj ⟨hi.1.le, hi.2⟩
  let T : Set M := ⋃ i ∈ Ioc a j, (C.b9 i).carrier
  have hT : IsPreconnected T := (C.jXE
    (show (Ioc a j).Nonempty from ⟨j, haj, le_rfl⟩) inferInstance aaD).2
  obtain ⟨c, hc, kO⟩ := C.fhQ ha (Finset.Ioc a j)
    (fun i hi => ⟨aaD (Finset.mem_Ioc.mp hi), (Finset.mem_Ioc.mp hi).1⟩)
    (b := -ε⁻¹ / 2) (by linarith)
  obtain ⟨s, bkN, hsc⟩ := exists_between hc.1
  have hs : s ∈ Ioo (-(C.b9 a).epsilon⁻¹) (C.b9 a).epsilon⁻¹ := by
    rw [heA]
    exact ⟨bkN, by linarith [hc.2]⟩
  have hsq : s < -(C.b9 a).epsilon⁻¹ / 2 := by rw [heA]; exact hsc.trans hc.2
  have aRG (q : aZ) : (C.b9 a).cO (q, s) ∈ P.carrier := by
    apply hneg
    refine ⟨(C.b9 a).acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [(C.b9 a).aib ⟨mem_univ _, hs⟩]
    exact ⟨bkN, hsc.trans hc.2⟩
  obtain ⟨f, hf, hdom, hrange, _⟩ := r7 P (C.b9 a)
    (heP.symm ▸ hε) (heA.symm ▸ hε) hs aRG
  have l7M : P.carrier ∩ (C.b9 a).carrier ⊆
      P.region (-P.epsilon⁻¹ / 2) P.epsilon⁻¹ ∩
        (C.b9 a).region (-(C.b9 a).epsilon⁻¹) ((C.b9 a).epsilon⁻¹ / 2) := by
    simpa only [heP, heA] using ars
  have hdisj := P.l7N (C.b9 a) f hf.continuous hdom
    hs hrange l7M
  have jG := P.l7O (C.b9 a) f hf.continuous hdom
    s hs hsq hrange.symm (by simpa only [heA] using hneg) hdisj
  have foB : Disjoint T
      (range (fun q : aZ => (C.b9 a).cO (q, s))) := by
    apply disjoint_left.mpr
    rintro x hx ⟨q, rfl⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    apply disjoint_left.mp (kO i (Finset.mem_Ioc.mpr hi)) hxi
    refine ⟨(C.b9 a).acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [(C.b9 a).aib ⟨mem_univ _, hs⟩]
    exact ⟨bkN, hsc⟩
  have fZU : Disjoint (P.bUg f)
      (range (fun q : aZ => (C.b9 a).cO (q, s))) := by
    rw [hrange]
    apply disjoint_left.mpr
    intro x hx bTk
    exact (ne_of_lt hx.2) ((P.dcq f hdom).mp bTk).2
  have hpos : (C.b9 a).region ((C.b9 a).epsilon⁻¹ / 2) (C.b9 a).epsilon⁻¹ ⊆ T := by
    rw [heA]
    have hnext : a + 1 ∈ Ioc a j := ⟨by omega, by omega⟩
    intro x hx
    exact mem_iUnion₂.mpr ⟨a + 1, hnext,
      (C.aBY a ha (aaD hnext)).1 hx⟩
  have hTV := (C.b9 a).pWC hsep hT
    (P.l7P f hf.continuous hdom).2
    (show s ∈ Ioo (-(C.b9 a).epsilon⁻¹) 0 from ⟨hs.1, by rw [heA] at hsq; linarith⟩)
    foB fZU jG hpos
  have aiw : P.region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ P.bUg f := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have l7Q : P.cO ((P.dD x).1, f (P.dD x).1) ∈
        (C.b9 a).carrier := by
      have hm : P.cO ((P.dD x).1, f (P.dD x).1) ∈
          range (fun q : aZ => (C.b9 a).cO (q, s)) :=
        hrange.symm ▸ mem_range_self (P.dD x).1
      obtain ⟨q, hq⟩ := hm
      rw [← hq]
      exact (C.b9 a).acj ⟨mem_univ _, hs⟩
    have hz : ((P.dD x).1, f (P.dD x).1) ∈ P.acG :=
      ⟨mem_univ _, hdom _⟩
    have nW := (ars ⟨P.acj hz, l7Q⟩).1.2.1
    rw [P.aib hz] at nW
    exact hx.2.2.trans nW
  exact hTV.mono (fun x hx => mem_iUnion₂.mpr ⟨j, ⟨haj, le_rfl⟩, hx⟩) aiw
theorem aduO :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qd ℝ (Fin 3)) M] [Ql (𝓡 3) ∞ M]
        [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
          Disjoint (C.b9 j).carrier ((C.b9 i).region (-ε⁻¹) (-ε⁻¹ / 2)) := by
  obtain ⟨ε₀, hε₀, cQ, aduP⟩ := aduN.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε hsep i hi j hj hij
  have hnext : i + 1 ∈ C.shape.active :=
    C.shape.cIw.out hi hj ⟨by omega, by omega⟩
  exact aduP C (C.b9 i) hε (C.aaX i hi) (i + 1) hnext (hsep _ hnext)
    (C.aBY i hi hnext).2
    (C.aGi i hi hnext) j hj (by omega)
end aaz
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qf (Qd ℝ (Fin 3)) M]
  [Ql (𝓡 3) ∞ M] [Qg M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem adur (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {γ : ℝ → M}
    (hγ : Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (hstart : ENNReal.ofReal ((0.98 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.edist N.center (γ 0))
    (mJ : (N.dD (γ 1)).2 ≤ -N.epsilon⁻¹ / 2)
    {t : ℝ} (ht : t ∈ Icc 0 1) (mD : γ t ∈ N.lK) :
    ENNReal.ofReal ((1.4 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ 0 1 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := N.iO
  have hi := inv_pos.mpr N.epsilon_pos
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε hi.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hroot : (0.99 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  have abY : γ 1 ∉ N.cO ''
      (univ ×ˢ Icc (-((0.49 : ℝ) * N.epsilon⁻¹)) ((0.49 : ℝ) * N.epsilon⁻¹)) := by
    intro hx
    have h := (N.bPx (by linarith) (by linarith)).mp hx
    linarith [h.2.1]
  have nti : ENNReal.ofReal ((0.48 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.edist N.center (γ 1) := by
    apply le_trans (ENNReal.ofReal_le_ofReal ?_)
      (N.ntg
        (r := (0.49 : ℝ) * N.epsilon⁻¹) ⟨by positivity, by linarith⟩ abY)
    nlinarith [mul_le_mul_of_nonneg_right hroot (mul_nonneg hs.le hi.le)]
  have hdiam := N.bR1
    N.aay mD
  have hleft : ENNReal.ofReal ((0.98 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      ENNReal.ofReal ((2 * Real.pi) * N.scale) + g.pathELength γ 0 t := by
    apply hstart.trans
    calc
      _ ≤ g.edist N.center (γ t) + g.edist (γ t) (γ 0) :=
        Manifold.riemannianEDist_triangle
      _ = g.edist N.center (γ t) + g.edist (γ 0) (γ t) := by
        rw [show g.edist (γ t) (γ 0) = g.edist (γ 0) (γ t) from
          Manifold.riemannianEDist_comm]
      _ ≤ _ := add_le_add hdiam
        (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl ht.1)
  have hright : ENNReal.ofReal ((0.48 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      ENNReal.ofReal ((2 * Real.pi) * N.scale) + g.pathELength γ t 1 :=
    nti.trans (Manifold.riemannianEDist_triangle.trans (add_le_add hdiam
      (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl ht.2)))
  have hsum := add_le_add hleft hright
  have hadd : g.pathELength γ 0 t + g.pathELength γ t 1 = g.pathELength γ 0 1 :=
    Manifold.pathELength_add ht.1 ht.2
  rw [add_add_add_comm, hadd] at hsum
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  by_contra hnot
  have tO := lt_of_not_ge hnot
  have hlt := ENNReal.add_lt_add_left
    (ENNReal.ofReal_ne_top (r := (2 * Real.pi) * N.scale + (2 * Real.pi) * N.scale))
    tO
  have hstrict := hsum.trans_lt hlt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hstrict
  have hnum := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hstrict
  have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four hs.le
  have hlen := mul_le_mul_of_nonneg_left hinv hs.le
  nlinarith
theorem rWQ
    (N N' : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (heq : N'.epsilon = N.epsilon)
    (jg : N'.scale ≤ (1.01 : ℝ) * N.scale)
    (azo : ENNReal.ofReal ((0.98 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.edist N.center N'.center) {x : M}
    (hx : x ∈ N.carrier) (hx' : x ∈ N'.carrier)
    (mJ : (N.dD x).2 ≤ -N.epsilon⁻¹ / 2) :
    x ∈ connectedComponentIn N.lKᶜ N'.center := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := N.iO
  have hi := inv_pos.mpr N.epsilon_pos
  have j4 := N'.kys
    (heq ▸ hε) (subset_closure hx')
  rw [heq] at j4
  have hstrict : g.edist N'.center x <
      ENNReal.ofReal ((1.4 : ℝ) * N.scale * N.epsilon⁻¹) := by
    apply j4.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right jg hi.le, mul_pos hs hi]
  obtain ⟨γ, hγ0, hγ1, hγ, uj, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hstrict
      (show (0 : ℝ) < 1 by norm_num)
  have kO : γ '' Icc 0 1 ⊆ N.lKᶜ := by
    rintro y ⟨t, ht, rfl⟩ mD
    have jG := N.adur hε hγ
      (hγ0 ▸ azo) (hγ1 ▸ mJ) ht mD
    exact not_lt_of_ge jG uj
  have hconnected : IsPreconnected (γ '' Icc 0 1) :=
    isPreconnected_Icc.image γ hγ.continuous.continuousOn
  exact hconnected.subset_connectedComponentIn
    ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩ kO
    ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
theorem adus
    (N N' : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (heq : N'.epsilon = N.epsilon)
    (jg : N'.scale ≤ (1.01 : ℝ) * N.scale)
    (hcenter : N'.center ∉ N.carrier) {x : M}
    (hx : x ∈ N.carrier) (hx' : x ∈ N'.carrier)
    (mJ : (N.dD x).2 ≤ -N.epsilon⁻¹ / 2) :
    x ∈ connectedComponentIn N.lKᶜ N'.center := by
  apply N.rWQ N'
    hε heq jg _ hx hx' mJ
  apply (ENNReal.ofReal_le_ofReal ?_).trans
    (N.dbv hε hcenter)
  have hi := inv_pos.mpr N.epsilon_pos
  nlinarith [mul_pos N.iO hi]
theorem rWR
    (N : d9 g) {p : M}
    (hp : p ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :
    N.region 0 N.epsilon⁻¹ ⊆ connectedComponentIn N.lKᶜ p := by
  have hi := inv_pos.mpr N.epsilon_pos
  have aiw := N.aXh (a := N.epsilon⁻¹ / 2)
    (b := N.epsilon⁻¹) (by linarith) le_rfl (by linarith)
  have mo := N.aXh (a := 0) (b := N.epsilon⁻¹)
    (by linarith) le_rfl hi
  have adut : closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆
      N.lKᶜ := by
    have hsub : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
        (N.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2))ᶜ := by
      intro y hy hz
      exact lt_asymm hy.2.1 hz.2.2
    have hclosure := closure_minimal hsub
      (N.a5F (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2)).isClosed_compl
    intro y hy aaW
    have hs := (N.aDr y).mp aaW
    exact hclosure hy ⟨hs.1, by rw [hs.2]; linarith, by rw [hs.2]; positivity⟩
  have aduu : N.region 0 N.epsilon⁻¹ ⊆ N.lKᶜ := by
    intro y hy aaW
    have hs := (N.aDr y).mp aaW
    linarith [hy.2.1, hs.2]
  obtain ⟨q, hq⟩ := aiw.nonempty
  have lsD : q ∈ N.region 0 N.epsilon⁻¹ :=
    ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩
  have hconnected := mo.isPreconnected.union q lsD
    (subset_closure hq) aiw.isPreconnected.closure
  have hsub := hconnected.subset_connectedComponentIn (Or.inr hp)
    (union_subset aduu adut)
  exact subset_union_left.trans hsub
theorem aduv
    (N N' : d9 g) (hN : N.IsSeparating)
    (hε : N.epsilon ≤ 1 / 1000) (heq : N'.epsilon = N.epsilon)
    (jg : N'.scale ≤ (1.01 : ℝ) * N.scale)
    (azo : ENNReal.ofReal ((0.98 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.edist N.center N'.center)
    (mo : N.region 0 N.epsilon⁻¹ ⊆
      connectedComponentIn N.lKᶜ N'.center) :
    N.carrier ∩ N'.carrier ⊆ N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
  intro x hx
  refine ⟨hx.1, ?_, (N.aa3 x hx.1).2.2⟩
  by_contra hn
  have mJ := le_of_not_gt hn
  let U := connectedComponentIn N.lKᶜ N'.center
  have hxU : x ∈ U := N.rWQ N'
    hε heq jg azo hx.1 hx.2 mJ
  have hU : IsPreconnected U := isPreconnected_connectedComponentIn
  have xO : U ⊆ connectedComponent N.center := by
    rw [connectedComponent_eq (N.bhJ hx.1)]
    exact hU.subset_connectedComponent hxU
  have kO : Disjoint U N.lK := by
    apply disjoint_left.mpr
    intro y hy aaW
    exact connectedComponentIn_subset N.lKᶜ N'.center hy aaW
  have hi := inv_pos.mpr N.epsilon_pos
  obtain ⟨y, hy⟩ := (N.aXh (a := 0) (b := N.epsilon⁻¹)
    (by linarith) le_rfl hi).nonempty
  apply N.fnR hN hU xO kO
  exact ⟨⟨x, hxU, hx.1, (N.aa3 x hx.1).2.1, by linarith⟩,
    ⟨y, mo hy, hy⟩⟩
theorem aduj
    (N N' : d9 g) (hN : N.IsSeparating)
    (hε : N.epsilon ≤ 1 / 1000) (heq : N'.epsilon = N.epsilon)
    (jg : N'.scale ≤ (1.01 : ℝ) * N.scale)
    (hcenter : N'.center ∉ N.carrier)
    (hpos : N'.center ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :
    N.carrier ∩ N'.carrier ⊆ N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
  apply N.aduv N' hN hε heq jg _
    (N.rWR hpos)
  apply (ENNReal.ofReal_le_ofReal ?_).trans
    (N.dbv hε hcenter)
  have hi := inv_pos.mpr N.epsilon_pos
  nlinarith [mul_pos N.iO hi]
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem adrA {x y z : aZ}
    (hx : z ∈ (extChartAt (𝓡 2) x).source)
    (hy : z ∈ (extChartAt (𝓡 2) y).source) :
    Function.Bijective (tangentCoordChange (𝓡 2) x y z) := by
  have hleft : Function.LeftInverse (tangentCoordChange (𝓡 2) y x z)
      (tangentCoordChange (𝓡 2) x y z) := by
    intro v
    rw [tangentCoordChange_comp ⟨⟨hx, hy⟩, hx⟩, tangentCoordChange_self hx]
  have hright : Function.RightInverse (tangentCoordChange (𝓡 2) y x z)
      (tangentCoordChange (𝓡 2) x y z) := by
    intro v
    rw [tangentCoordChange_comp ⟨⟨hy, hx⟩, hy⟩, tangentCoordChange_self hy]
  exact ⟨hleft.injective, hright.surjective⟩
theorem adrB
    (f : e8 → aZ) (p : e8)
    (hf : ContMDiffAt CylModel (𝓡 2) ∞ f p)
    (hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (fun q => f (q, p.2)) p.1)) :
    ∀ᶠ z : e8 in 𝓝 p,
      Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (fun q => f (q, z.2)) z.1) := by
  let a : e8 → aZ → aZ := fun z q => f (q, z.2)
  let D : e8 → Qd ℝ (Fin 2) →L[ℝ]
      Qd ℝ (Fin 2) :=
    fun z : e8 => mfderiv (𝓡 2) (𝓡 2) (a z) z.1
  let A := inTangentCoordinates (𝓡 2) (𝓡 2) Prod.fst f D p
  have ha : ContMDiffAt ((CylModel).prod (𝓡 2)) (𝓡 2) ∞
      (Function.uncurry a) (p, p.1) :=
    hf.comp (p, p.1) (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have hA : ContinuousAt A p := by
    simpa only [A, D, a, Prod.eta] using
      (ha.mfderiv a Prod.fst contMDiffAt_fst (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousAt
  have hAp : A p = D p := by
    dsimp only [A]
    rw [inTangentCoordinates_eq _ _ _ (mem_chart_source _ _) (mem_chart_source _ _)]
    apply ContinuousLinearMap.ext
    intro v
    change tangentCoordChange (𝓡 2) (f p) (f p) (f p)
      (D p (tangentCoordChange (𝓡 2) p.1 p.1 p.1 v)) = D p v
    rw [tangentCoordChange_self (mem_extChartAt_source _),
      tangentCoordChange_self (mem_extChartAt_source _)]
  have hunit : IsUnit (A p) := by
    rw [hAp]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr hbij
  have iJ : ∀ᶠ z in 𝓝 p, IsUnit (A z) :=
    hA.eventually (Units.isOpen.mem_nhds hunit)
  have hx : ∀ᶠ z : e8 in 𝓝 p,
      z.1 ∈ (chartAt (Qd ℝ (Fin 2)) p.1).source :=
    continuousAt_fst.preimage_mem_nhds ((chartAt _ p.1).open_source.mem_nhds
      (mem_chart_source _ _))
  have hy : ∀ᶠ z : e8 in 𝓝 p,
      f z ∈ (chartAt (Qd ℝ (Fin 2)) (f p)).source :=
    hf.continuousAt.preimage_mem_nhds ((chartAt _ (f p)).open_source.mem_nhds
      (mem_chart_source _ _))
  filter_upwards [iJ, hx, hy] with z hz hzx hzy
  have j8O := ContinuousLinearMap.isUnit_iff_bijective.mp hz
  have hright := adrA (x := p.1) (y := z.1)
    (by simpa only [extChartAt_source] using hzx) (mem_extChartAt_source _)
  have jU : A z =
      (tangentCoordChange (𝓡 2) (f z) (f p) (f z)).comp
        ((D z).comp (tangentCoordChange (𝓡 2) p.1 z.1 z.1)) :=
    inTangentCoordinates_eq _ _ _ hzx hzy
  have hinj : Function.Injective (D z) := by
    intro v w hvw
    obtain ⟨v', rfl⟩ := hright.2 v
    obtain ⟨w', rfl⟩ := hright.2 w
    have heq : A z v' = A z w' := by
      rw [jU]
      exact congrArg (tangentCoordChange (𝓡 2) (f z) (f p) (f z)) hvw
    exact congrArg _ (j8O.1 heq)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (D z).toLinearMap)).mp hinj⟩
theorem adrC
    (f : e8 → aZ) (U : Set e8)
    (hU : IsOpen U) (hf : Qi CylModel (𝓡 2) ∞ f U)
    (e : Qj (𝓡 2) (𝓡 2) aZ aZ ∞)
    (b5p : ∀ q : aZ, (q, (0 : ℝ)) ∈ U)
    (hzero : ∀ q : aZ, f (q, 0) = e q)
    (R : ℝ) (hR : 0 < R) :
    ∃ (r : ℝ) (D : Qj CylModel CylModel
        e8 e8 ∞),
      0 < r ∧ r < R ∧
      (∀ p : e8, (D p).2 = p.2) ∧
      (∀ p : e8, |p.2| < r → p ∈ U ∧ D p = (f p, p.2)) ∧
      (∀ p : e8, R ≤ |p.2| → D p = (e p.1, p.2)) := by
  let W : Set e8 :=
    {p | p ∈ U ∧ Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (fun q => f (q, p.2)) p.1)}
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact Filter.inter_mem (hU.mem_nhds hp.1)
      (adrB f p (hf.contMDiffAt (hU.mem_nhds hp.1)) hp.2)
  have aRb : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    refine ⟨b5p q, ?_⟩
    have heq : (fun q => f (q, 0)) = e := funext hzero
    change Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (fun q => f (q, 0)) q)
    rw [heq]
    exact (e.mfderivToContinuousLinearEquiv (by simp) q).bijective
  obtain ⟨u, v, _, hv, hu, hz, huv⟩ := generalized_tube_lemma
    (isCompact_univ : Qc (univ : Set aZ))
    (isCompact_singleton : Qc ({0} : Set ℝ)) hW aRb
  obtain ⟨d, hd, hdv⟩ := Metric.isOpen_iff.mp hv 0 (hz (by simp))
  have hdW (q : aZ) (t : ℝ) (ht : |t| < d) : (q, t) ∈ W :=
    huv ⟨hu (mem_univ q), hdv (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩
  have sO (t : ℝ) (ht : |t| < d) :
      ∃ E : Qj (𝓡 2) (𝓡 2) aZ aZ ∞,
        ∀ q, E q = f (q, t) := by
    have hft : Qh (𝓡 2) (𝓡 2) ∞ (fun q => f (q, t)) := by
      intro q
      exact (hf.contMDiffAt (hU.mem_nhds (hdW q t ht).1)).comp q
        (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    have hlocal := Poincare.cd8
      hft (fun q => (hdW q t ht).2)
    let : SimplyConnectedSpace aZ := Poincare.Topology.dbA 0
    let : LocallyPathConnectedSpace aZ :=
      ChartedSpace.locallyPathConnectedSpace (Qd ℝ (Fin 2)) aZ
    have hcover := isLocalHomeomorph_iff_isCoveringMap.mp hlocal.isLocalHomeomorph
    have hbij := Poincare.Topology.d2q hcover
    exact ⟨hlocal.diffeomorphOfBijective hbij, fun _ => rfl⟩
  let r := min d R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrd : 2 * r < d := by
    have hdR : 0 < min d R := lt_min hd hR
    have := min_le_left d R
    dsimp [r]
    linarith
  have hrR : 2 * r < R := by
    have hdR : 0 < min d R := lt_min hd hR
    have := min_le_right d R
    dsimp [r]
    linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let σ : ℝ → ℝ := fun t => t * b t
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.mul b.contDiff
  have gr1 (t : ℝ) (ht : |t| < r) : σ t = t := by
    have hb : b t = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp only [σ, hb, mul_one]
  have adrD (t : ℝ) (ht : R ≤ |t|) : σ t = 0 := by
    have hb : b t = 0 := b.zero_of_le_dist
      (by simpa [Real.dist_eq] using hrR.le.trans ht)
    simp only [σ, hb, mul_zero]
  have b1y (t : ℝ) : |σ t| < d := by
    by_cases ht : |t| < 2 * r
    · have hle : |t * b t| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := t), abs_nonneg t]
      exact hle.trans_lt (ht.trans hrd)
    · have hb : b t = 0 := b.zero_of_le_dist
        (by simpa [Real.dist_eq] using le_of_not_gt ht)
      simpa only [σ, hb, mul_zero, abs_zero] using hd
  choose E hE using fun t => sO (σ t) (b1y t)
  have jVO : Qh CylModel (𝓡 2) ∞
      (fun p : e8 => E p.2 p.1) := by
    have heq : (fun p : e8 => E p.2 p.1) =
        fun p => f (p.1, σ p.2) := funext fun p => hE p.2 p.1
    rw [heq]
    intro p
    exact (hf.contMDiffAt (hU.mem_nhds (hdW p.1 (σ p.2) (b1y p.2)).1)).comp p
      (contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd)).contMDiffAt
  obtain ⟨D, hD⟩ := igO E jVO
  refine ⟨r, D, hr, by linarith, ?_, ?_, ?_⟩
  · intro p
    rw [hD]
  · intro p hp
    refine ⟨(hdW p.1 p.2 (hp.trans (by linarith))).1, ?_⟩
    rw [hD, hE, gr1 p.2 hp]
  · intro p hp
    rw [hD, hE, adrD p.2 hp, hzero]
theorem adrE
    (h : e8 → ℝ)
    (D : Qj CylModel CylModel e8 e8 ∞)
    (hD : ∀ p : e8, (D p).2 = p.2)
    (hzero : ∀ q : aZ, h (q, 0) = 0) (q : aZ)
    (hh : ContMDiffAt CylModel 𝓘(ℝ, ℝ) ∞ h (D (q, 0))) :
    deriv (fun t : ℝ => h (D (q, t))) 0 =
      deriv (fun t : ℝ => h ((D (q, 0)).1, t)) 0 := by
  have ju : (D (q, 0)).2 = 0 := hD (q, 0)
  have hpartial : (fun z : aZ => h (z, (D (q, 0)).2)) = fun _ => (0 : ℝ) := by
    funext z
    rw [ju, hzero]
  have lLc : mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
      (fun z : aZ => h (z, (D (q, 0)).2)) (D (q, 0)).1 = 0 := by
    rw [hpartial, mfderiv_const]
  have lmj : (mfderiv CylModel CylModel D (q, 0) (0, 1)).2 = 1 := by
    have heq : (fun p : e8 => (D p).2) = Prod.snd := funext hD
    have hc := mfderiv_comp (q, (0 : ℝ)) mdifferentiableAt_snd
      (D.contMDiff.mdifferentiableAt (by simp))
    change mfderiv CylModel 𝓘(ℝ, ℝ) (fun p => (D p).2) (q, 0) = _ at hc
    rw [heq, mfderiv_snd, mfderiv_snd] at hc
    have hv := congrArg (fun L => L (0, (1 : ℝ))) hc
    exact hv.symm
  have hcomp := mfderiv_comp (q, (0 : ℝ)) (hh.mdifferentiableAt (by simp))
    (D.contMDiff.mdifferentiableAt (by simp))
  have hv := congrArg (fun L => L (0, (1 : ℝ))) hcomp
  rw [mfderiv_prod_eq_add_apply
    ((hh.comp (q, (0 : ℝ)) D.contMDiff.contMDiffAt).mdifferentiableAt (by simp))] at hv
  simp only [map_zero, zero_add] at hv
  erw [mfderiv_eq_fderiv] at hv
  change (fderiv ℝ (fun t : ℝ => h (D (q, t))) 0) 1 =
    mfderiv CylModel 𝓘(ℝ, ℝ) h (D (q, 0))
      (mfderiv CylModel CylModel D (q, 0) (0, 1)) at hv
  rw [mfderiv_prod_eq_add_apply (hh.mdifferentiableAt (by simp)), lLc] at hv
  simp only [zero_apply, zero_add, lmj] at hv
  erw [mfderiv_eq_fderiv] at hv
  change (fderiv ℝ (fun t : ℝ => h (D (q, t))) 0) 1 =
    (fderiv ℝ (fun t : ℝ => h ((D (q, 0)).1, t)) (D (q, 0)).2) 1 at hv
  rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, ju] at hv
  exact hv
theorem z1l
    (F : e8 → e8) (U : Set e8)
    (hU : IsOpen U) (hF : Qi CylModel CylModel ∞ F U)
    (e : Qj (𝓡 2) (𝓡 2) aZ aZ ∞)
    (b5p : ∀ q : aZ, (q, (0 : ℝ)) ∈ U)
    (hzero : ∀ q : aZ, F (q, 0) = (e q, 0))
    (hpos : ∀ q : aZ, 0 < deriv (fun t : ℝ => (F (q, t)).2) 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ (r : ℝ) (E : Qj CylModel CylModel
        e8 e8 ∞),
      0 < r ∧ r < R ∧
      (∀ p : e8, |p.2| < r → p ∈ U ∧ E p = F p) ∧
      (∀ p : e8, R ≤ |p.2| → E p = (e p.1, p.2)) := by
  obtain ⟨s, D, hs, hsR, axY, bJd, bDS⟩ :=
    adrC (fun p => (F p).1) U hU
      (contMDiff_fst.comp_contMDiffOn hF) e b5p
      (fun q => congrArg Prod.fst (hzero q)) R hR
  have rV9 (p : e8) : (D.symm p).2 = p.2 := by
    simpa only [D.apply_symm_apply] using (axY (D.symm p)).symm
  have asP (q : aZ) : D (q, 0) = (e q, 0) := by
    rw [(bJd (q, 0) (by simpa using hs)).2, hzero]
  have adrF (q : aZ) : D.symm (q, 0) = (e.symm q, 0) := by
    apply D.injective
    change D (D.symm (q, 0)) = D (e.symm q, 0)
    rw [D.apply_symm_apply, asP, e.apply_symm_apply]
  have rWa (q : aZ) (t : ℝ) (ht : |t| < s) : D.symm (q, t) ∈ U :=
    (bJd (D.symm (q, t)) (by simpa only [rV9] using ht)).1
  let c := s / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hcs : 2 * c < s := by dsimp [c]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨c, 2 * c, hc, by linarith⟩
  let σ : ℝ → ℝ := fun t => t * b t
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.mul b.contDiff
  have gr1 (t : ℝ) (ht : |t| < c) : σ t = t := by
    have hb : b t = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp only [σ, hb, mul_one]
  have b1y (t : ℝ) : |σ t| < s := by
    by_cases ht : |t| < 2 * c
    · have hle : |t * b t| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := t), abs_nonneg t]
      exact hle.trans_lt (ht.trans hcs)
    · have hb : b t = 0 := b.zero_of_le_dist
        (by simpa [Real.dist_eq] using le_of_not_gt ht)
      simpa only [σ, hb, mul_zero, abs_zero] using hs
  let h : e8 → ℝ := fun p => (F (D.symm (p.1, σ p.2))).2
  have hh : Qh CylModel 𝓘(ℝ, ℝ) ∞ h := by
    intro p
    exact contMDiffAt_snd.comp p
      ((hF.contMDiffAt (hU.mem_nhds (rWa p.1 (σ p.2) (b1y p.2)))).comp p
        (D.symm.contMDiff.comp
          (contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd))).contMDiffAt)
  have czH (q : aZ) : h (q, 0) = 0 := by
    simp only [h, σ, zero_mul, adrF, hzero]
  have bxO (q : aZ) : 0 < deriv (fun t : ℝ => h (q, t)) 0 := by
    have heq : (fun t : ℝ => h (q, t)) =ᶠ[𝓝 0]
        (fun t : ℝ => (F (D.symm (q, t))).2) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with t ht
      change (F (D.symm (q, σ t))).2 = (F (D.symm (q, t))).2
      rw [gr1 t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)]
    rw [heq.deriv_eq]
    rw [adrE (fun p => (F p).2) D.symm rV9
      (fun q => congrArg Prod.snd (hzero q)) q
      (contMDiffAt_snd.comp _ (hF.contMDiffAt (hU.mem_nhds
        (rWa q 0 (by simpa using hs)))))]
    exact hpos _
  obtain ⟨r, K, hr, hrR, dRS, dCg, ei0⟩ :=
    adrG h hh czH bxO R hR
  refine ⟨min r (min s c), D.trans K, lt_min hr (lt_min hs hc),
    (min_le_left _ _).trans_lt hrR, ?_, ?_⟩
  · intro p hp
    have hpr : |p.2| < r := hp.trans_le (min_le_left _ _)
    have hps : |p.2| < s := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpc : |p.2| < c := hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨(bJd p hps).1, ?_⟩
    change K (D p) = F p
    have hKD : K (D p) = ((D p).1, h (D p)) := by
      simpa only [Prod.eta] using ei0 (D p).1 (D p).2
        (by simpa only [axY] using hpr)
    rw [hKD]
    apply Prod.ext
    · change (D p).1 = (F p).1
      simpa only using congrArg Prod.fst (bJd p hps).2
    · change (F (D.symm ((D p).1, σ (D p).2))).2 = (F p).2
      rw [axY, gr1 p.2 hpc]
      have hpair : ((D p).1, p.2) = D p := Prod.ext rfl (axY p).symm
      rw [hpair, D.symm_apply_apply]
  · intro p hp
    change K (D p) = (e p.1, p.2)
    rw [dCg (D p) (by simpa only [axY] using hp), bDS p hp]
theorem adrH
    (F : e8 → e8)
    (hzero : ∀ q : aZ, (F (q, 0)).2 = 0) (q : aZ)
    (hF : IsLocalDiffeomorphAt CylModel CylModel ∞ F (q, 0)) :
    deriv (fun t : ℝ => (F (q, t)).2) 0 ≠ 0 := by
  intro hd0
  let h : e8 → ℝ := fun p => (F p).2
  have hh : ContMDiffAt CylModel 𝓘(ℝ, ℝ) ∞ h (q, 0) :=
    contMDiffAt_snd.comp _ hF.contMDiffAt
  have hpartial : (fun z : aZ => h (z, 0)) = fun _ => (0 : ℝ) :=
    funext hzero
  have hderiv (v : Qd ℝ (Fin 2) × ℝ) :
      mfderiv CylModel 𝓘(ℝ, ℝ) h (q, 0) v = 0 := by
    rw [mfderiv_prod_eq_add_apply (hh.mdifferentiableAt (by simp)), hpartial,
      mfderiv_const, zero_apply, zero_add]
    erw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun t : ℝ => (F (q, t)).2) 0 v.2 = (0 : ℝ)
    rw [fderiv_eq_deriv_mul]
    rw [hd0, zero_mul]
  obtain ⟨v, hv⟩ := (hF.mfderivToContinuousLinearEquiv (by simp)).surjective (0, (1 : ℝ))
  change mfderiv CylModel CylModel F (q, 0) v = (0, 1) at hv
  have hc := mfderiv_comp (q, (0 : ℝ)) mdifferentiableAt_snd (hF.mdifferentiableAt (by simp))
  have hc' : (mfderiv CylModel 𝓘(ℝ, ℝ) h (q, 0) v : ℝ) = 1 := by
    change (mfderiv CylModel 𝓘(ℝ, ℝ) (Prod.snd ∘ F) (q, 0) v : ℝ) = 1
    rw [hc, mfderiv_snd]
    change (mfderiv CylModel CylModel F (q, 0) v).2 = 1
    rw [hv]
  rw [hderiv] at hc'
  exact (zero_ne_one : (0 : ℝ) ≠ 1) hc'
theorem z1k
    (F : e8 → e8)
    (hzero : ∀ q : aZ, (F (q, 0)).2 = 0) (q : aZ)
    (hF : IsLocalDiffeomorphAt CylModel CylModel ∞ F (q, 0))
    {r : ℝ} (hr : 0 < r)
    (mo : ∀ t : ℝ, 0 < t → t < r → 0 < (F (q, t)).2) :
    0 < deriv (fun t : ℝ => (F (q, t)).2) 0 := by
  have hd : DifferentiableAt ℝ (fun t : ℝ => (F (q, t)).2) 0 :=
    ((contMDiffAt_snd.comp _ hF.contMDiffAt).comp 0
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hn : 0 ≤ deriv (fun t : ℝ => (F (q, t)).2) 0 := by
    apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht htr
    have ht0 : 0 < t := ht
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr ht0.le) (mo t ht0 htr).le
  exact lt_of_le_of_ne hn (adrH F hzero q hF).symm
end PoincareMT.aOB
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
open Classical in
theorem d9.i6K :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon = N.epsilon →
        let L := N.epsilon⁻¹
        N.region (L / 2) L ⊆ N'.carrier →
        N.carrier ∩ N'.carrier ⊆
          N.region (-L / 2) L ∩ N'.region (-L) (L / 2) →
        ∀ (X : Set M), N.carrier ⊆ X → N'.carrier ⊆ X →
        ∀ (F : M → ℝ), ContinuousOn F X →
          (∀ x ∈ N.carrier, F x = (N.dD x).2) →
          (∀ x ∈ X, x ∉ N.carrier → F x = -L ∨ F x = L) →
          ContinuousOn
            (fun x => if x ∈ N'.carrier then
              (N'.dD x).2
            else if F x < 3 * L / 4 then -L else L) X := by
  obtain ⟨oB, hpos, hcap, r7⟩ :=
    d9.dRi.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN he
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L : ℝ := N.epsilon⁻¹
  let T : ℝ := 3 * L / 4
  dsimp only
  intro aiw adq X hNX hVX F hFc aL7 adiz
  let G : M → ℝ := fun x => if x ∈ N'.carrier then
    (N'.dD x).2 else if F x < T then -L else L
  change ContinuousOn G X
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have bT7 : L / 2 < T := by dsimp only [T]; linarith only [hL]
  have bo9 : T < L := by dsimp only [T]; linarith only [hL]
  have bwA : -L < T := by linarith only [hL, bT7]
  have hTN : T ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨bwA, bo9⟩
  have hsub (q : aZ) : N.cO (q, T) ∈ N'.carrier := by
    apply aiw
    refine ⟨N.acj ⟨mem_univ _, hTN⟩, ?_⟩
    simpa only [N.aon (q, T) hTN, mem_Ioo] using
      (show T ∈ Ioo (L / 2) L from ⟨bT7, bo9⟩)
  have hN' : N'.epsilon ≤ oB := by rw [he]; exact hN
  obtain ⟨f, hfs, e6x, bFy⟩ := (r7 N' N hN' hN T hTN hsub).1
  have hf : Continuous f := hfs.continuous
  have avs (q : aZ) : f q ∈ Ioo (-L) L := by
    simpa only [he] using e6x q
  have aDS (q : aZ) : f q ∈ Ioo (-L) (L / 2) := by
    have aUm : N'.cO (q, f q) ∈ N'.carrier :=
      N'.acj ⟨mem_univ _, e6x q⟩
    have da1 : N'.cO (q, f q) ∈
        range (fun p : aZ => N.cO (p, T)) := by
      rw [← bFy]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := da1
    have ajL : N'.cO (q, f q) ∈ N.carrier := by
      rw [← hp]
      exact N.acj ⟨mem_univ _, hTN⟩
    have bn4 := (adq ⟨ajL, aUm⟩).2.2.2
    refine ⟨(avs q).1, ?_⟩
    simpa only [N'.aon (q, f q) (e6x q)] using bn4
  let S : Set M := range (fun q : aZ => N.cO (q, T))
  have hSV : S ⊆ N'.carrier := by
    rintro x ⟨q, rfl⟩
    exact hsub q
  have bzF {x : M} : x ∈ S ↔ x ∈ N.carrier ∧
      (N.dD x).2 = T := by
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨N.acj ⟨mem_univ _, hTN⟩,
        congrArg Prod.snd (N.aon (q, T) hTN)⟩
    · rintro ⟨hx, hxt⟩
      refine ⟨(N.dD x).1, ?_⟩
      rw [← hxt]
      exact N.an7 hx
  have ggE {x : M} (hx : x ∈ N'.carrier) :
      (N'.dD x).2 ∈ Ioo (-L) L := by
    simpa only [he] using (N'.aa3 x hx).2
  have ayt {x : M} (hx : x ∈ N'.carrier) :
      x ∈ S ↔ (N'.dD x).2 = f (N'.dD x).1 := by
    change x ∈ range (fun q : aZ => N.cO (q, T)) ↔ _
    rw [← bFy]
    constructor
    · rintro ⟨q, rfl⟩
      rw [N'.aon (q, f q) (e6x q)]
    · intro hxeq
      refine ⟨(N'.dD x).1, ?_⟩
      change N'.cO
        ((N'.dD x).1, f (N'.dD x).1) = x
      rw [← hxeq]
      exact N'.an7 hx
  let ctL : Set e8 := {z | -L < z.2 ∧ z.2 < f z.1}
  let ca1 : Set e8 := {z | f z.1 < z.2 ∧ z.2 < L}
  let a23 : Set M := N'.cO '' ctL
  let a5E : Set M := N'.cO '' ca1
  have bS7 : ctL ⊆ N'.acG := by
    intro z hz
    rw [d9.acG, he]
    exact ⟨mem_univ _, hz.1, hz.2.trans (avs z.1).2⟩
  have bW1 : ca1 ⊆ N'.acG := by
    intro z hz
    rw [d9.acG, he]
    exact ⟨mem_univ _, (avs z.1).1.trans hz.1, hz.2⟩
  have aec : IsConnected a23 :=
    (bW2 continuous_const hf
      (fun q => (avs q).1)).image N'.cO
        (N'.acz.continuousOn.mono bS7)
  have aeB : IsConnected a5E :=
    (bW2 hf continuous_const
      (fun q => (avs q).2)).image N'.cO
        (N'.acz.continuousOn.mono bW1)
  have i6Q : a23 ⊆ N'.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact N'.acj (bS7 hz)
  have ggF : a5E ⊆ N'.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact N'.acj (bW1 hz)
  have bL3 {x : M} (hx : x ∈ N'.carrier) :
      x ∈ a23 ↔ (N'.dD x).2 < f (N'.dD x).1 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [N'.aon z (bS7 hz).2] using hz.2
    · intro bLi
      exact ⟨N'.dD x, ⟨(ggE hx).1, bLi⟩,
        N'.an7 hx⟩
  have bL4 {x : M} (hx : x ∈ N'.carrier) :
      x ∈ a5E ↔ f (N'.dD x).1 < (N'.dD x).2 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [N'.aon z (bW1 hz).2] using hz.1
    · intro bLi
      exact ⟨N'.dD x, ⟨bLi, (ggE hx).2⟩,
        N'.an7 hx⟩
  let E : Set M := N.region (-L) T ∩ N'.carrier
  let J : Set M := N.cO '' (univ ×ˢ Icc (-L / 2) T)
  have fzO : IsOpen E := (N.a5F _ _).inter N'.rO
  have hEJ : E ⊆ J := by
    intro x hx
    have a1i := (adq ⟨hx.1.1, hx.2⟩).1.2.1
    exact ⟨N.dD x, ⟨mem_univ _, a1i.le, hx.1.2.2.le⟩,
      N.an7 hx.1.1⟩
  have dsD : IsCompact J :=
    N.aOz (by change -L < -L / 2; linarith only [hL]) bo9
  have hclosure : closure E ⊆ J := closure_minimal hEJ dsD.isClosed
  have b0o {x : M} (hx : x ∈ J) :
      x ∈ N.carrier ∧ (N.dD x).2 ≤ T := by
    rcases hx with ⟨z, hz, rfl⟩
    have aVF : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨by change -L < z.2; linarith only [hL, hz.2.1], hz.2.2.trans_lt bo9⟩
    exact ⟨N.acj ⟨mem_univ _, aVF⟩,
      by simpa only [N.aon z aVF] using hz.2.2⟩
  have fzP {x : M} (hx : x ∈ closure E) (hxV : x ∈ N'.carrier)
      (hxS : x ∉ S) : x ∈ E := by
    have hxJ := b0o (hclosure hx)
    have aF3 : (N.dD x).2 ≠ T :=
      fun heq => hxS (bzF.mpr ⟨hxJ.1, heq⟩)
    have a1i : -L < (N.dD x).2 :=
      (N.aa3 x hxJ.1).2.1
    exact ⟨⟨hxJ.1, a1i, lt_of_le_of_ne hxJ.2 aF3⟩, hxV⟩
  have i6R : closure E ∩ a23 ⊆ E := by
    intro x hx
    have hxV := i6Q hx.2
    apply fzP hx.1 hxV
    intro hxS
    exact ((bL3 hxV).mp hx.2).ne ((ayt hxV).mp hxS)
  have i6S : closure E ∩ a5E ⊆ E := by
    intro x hx
    have hxV := ggF hx.2
    apply fzP hx.1 hxV
    intro hxS
    exact ((bL4 hxV).mp hx.2).ne ((ayt hxV).mp hxS).symm
  let q0 : aZ := (N.dD N.center).1
  let y : M := N'.cO (q0, T)
  have hyD : (q0, T) ∈ ca1 := ⟨(aDS q0).2.trans bT7, bo9⟩
  have i6T : y ∈ a5E := ⟨_, hyD, rfl⟩
  have csQ : y ∉ E := by
    intro hyE
    have bgC := (adq ⟨hyE.1.1, hyE.2⟩).2.2.2
    change (N'.dD (N'.cO (q0, T))).2 < L / 2 at bgC
    rw [N'.aon (q0, T) (bW1 hyD).2] at bgC
    exact (not_lt_of_gt bT7) bgC
  have eFe : Disjoint a5E E := by
    apply Set.disjoint_left.mpr
    intro x dbe hxE
    have gyf := aeB.isPreconnected.subset_of_closure_inter_subset fzO
      ⟨x, dbe, hxE⟩ i6S
    exact csQ (gyf i6T)
  let r : ℝ := 5 * L / 8
  let x0 : M := N.cO (q0, r)
  have hr : r ∈ Ioo (L / 2) T := by
    dsimp only [r, T]
    constructor <;> linarith only [hL]
  have ck8 : r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨by change -L < r; linarith only [hL, hr.1], hr.2.trans bo9⟩
  have i6U : x0 ∈ N.region (L / 2) L := by
    refine ⟨N.acj ⟨mem_univ _, ck8⟩, ?_⟩
    simpa only [x0, N.aon (q0, r) ck8, mem_Ioo] using
      (show r ∈ Ioo (L / 2) L from ⟨hr.1, hr.2.trans bo9⟩)
  have e6y : x0 ∈ N'.carrier := aiw i6U
  have ggG : x0 ∈ E := by
    refine ⟨⟨i6U.1, ?_⟩, e6y⟩
    simpa only [x0, N.aon (q0, r) ck8, mem_Ioo] using
      (show r ∈ Ioo (-L) T from ⟨by linarith only [hL, hr.1], hr.2⟩)
  have nrh : x0 ∉ S := by
    intro hxS
    exact ggG.1.2.2.ne (bzF.mp hxS).2
  have i6V : x0 ∈ a23 := by
    have hne : (N'.dD x0).2 ≠ f (N'.dD x0).1 :=
      fun heq => nrh ((ayt e6y).mpr heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (bL3 e6y).mpr hlt
    · exact False.elim (Set.disjoint_left.mp eFe ((bL4 e6y).mpr hgt) ggG)
  have fzQ : a23 ⊆ E :=
    aec.isPreconnected.subset_of_closure_inter_subset fzO
      ⟨x0, i6V, ggG⟩ i6R
  have oW {x : M} (hx : x ∈ X) : F x = T ↔ x ∈ S := by
    constructor
    · intro hFT
      by_cases hxN : x ∈ N.carrier
      · exact bzF.mpr ⟨hxN, (aL7 x hxN).symm.trans hFT⟩
      · rcases adiz x hx hxN with hlo | hhi
        · exact False.elim (bwA.ne (hlo.symm.trans hFT))
        · exact False.elim (bo9.ne (hFT.symm.trans hhi))
    · intro hxS
      exact (aL7 x (bzF.mp hxS).1).trans (bzF.mp hxS).2
  have nrv (x : M) (hx : x ∈ a23) : F x < T := by
    rw [aL7 x (fzQ hx).1.1]
    exact (fzQ hx).1.2.2
  let r1 : ℝ := 7 * L / 8
  let x1 : M := N.cO (q0, r1)
  have hr1 : r1 ∈ Ioo T L := by
    dsimp only [r1, T]
    constructor <;> linarith only [hL]
  have nrw : r1 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨bwA.trans hr1.1, hr1.2⟩
  have kxL : x1 ∈ N.region (L / 2) L := by
    refine ⟨N.acj ⟨mem_univ _, nrw⟩, ?_⟩
    simpa only [x1, N.aon (q0, r1) nrw, mem_Ioo] using
      (show r1 ∈ Ioo (L / 2) L from ⟨bT7.trans hr1.1, hr1.2⟩)
  have nrx : x1 ∈ N'.carrier := aiw kxL
  have nry : (N.dD x1).2 = r1 :=
    congrArg Prod.snd (N.aon (q0, r1) nrw)
  have adiA : x1 ∉ S := by
    intro hxS
    have hF := (oW (hNX kxL.1)).mpr hxS
    rw [aL7 x1 kxL.1, nry] at hF
    exact hr1.1.ne hF.symm
  have adiB : x1 ∈ a5E := by
    have hne : (N'.dD x1).2 ≠ f (N'.dD x1).1 :=
      fun heq => adiA ((ayt nrx).mpr heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hxE := fzQ ((bL3 nrx).mpr hlt)
      have bLi : r1 < T := nry ▸ hxE.1.2.2
      exact False.elim ((not_lt_of_gt hr1.1) bLi)
    · exact (bL4 nrx).mpr hgt
  have kxK (x : M) (hx : x ∈ a5E) : T < F x := by
    apply aeB.isPreconnected.lt_of_ne (hFc.mono (ggF.trans hVX)) ?_ ?_ hx
    · intro z hz hFT
      have hzV := ggF hz
      have hzS := (oW (hVX hzV)).mp hFT
      exact ((bL4 hzV).mp hz).ne ((ayt hzV).mp hzS).symm
    · refine ⟨x1, adiB, ?_⟩
      rw [aL7 x1 kxL.1, nry]
      exact hr1.1
  have hbelow {x : M} (hx : x ∈ N'.carrier) (hFx : F x < T) :
      (N'.dD x).2 < f (N'.dD x).1 := by
    by_contra h
    rcases eq_or_lt_of_le (le_of_not_gt h) with heq | hgt
    · exact hFx.ne ((oW (hVX hx)).mpr ((ayt hx).mpr heq.symm))
    · exact (not_lt_of_gt hFx) (kxK x ((bL4 hx).mpr hgt))
  have habove {x : M} (hx : x ∈ N'.carrier) (hFx : T < F x) :
      f (N'.dD x).1 < (N'.dD x).2 := by
    by_contra h
    rcases eq_or_lt_of_le (le_of_not_gt h) with heq | hlt
    · exact hFx.ne ((oW (hVX hx)).mpr ((ayt hx).mpr heq)).symm
    · exact (not_lt_of_gt hFx) (nrv x ((bL3 hx).mpr hlt))
  obtain ⟨cDw, _, hmin⟩ :=
    (isCompact_univ : IsCompact (univ : Set aZ)).exists_isMinOn
      ⟨q0, mem_univ _⟩ hf.continuousOn
  have kxA (q : aZ) : f cDw ≤ f q := hmin (mem_univ q)
  have abC (c d : ℝ) (hc : -L < c) (hd : d < L) :
      IsClosed (N'.cO '' (univ ×ˢ Icc c d)) ∧
        N'.cO '' (univ ×ˢ Icc c d) ⊆ N'.carrier := by
    constructor
    · apply (N'.aOz ?_ ?_).isClosed
      · simpa only [he] using hc
      · simpa only [he] using hd
    · rintro x ⟨z, hz, rfl⟩
      apply N'.acj
      refine ⟨mem_univ _, ?_⟩
      simpa only [he] using
        (show z.2 ∈ Ioo (-L) L from ⟨hc.trans_le hz.2.1, hz.2.2.trans_lt hd⟩)
  have aWl (x : M) (hx : x ∈ N'.carrier) : G x = (N'.dD x).2 := by
    simp only [G, if_pos hx]
  have anQ (x : M) (hx : x ∉ N'.carrier) : G x = if F x < T then -L else L := by
    simp only [G, if_neg hx]
  have rTB (x : M) : G x ∈ Icc (-L) L := by
    by_cases hx : x ∈ N'.carrier
    · rw [aWl x hx]
      exact ⟨(ggE hx).1.le, (ggE hx).2.le⟩
    · rw [anQ x hx]
      split_ifs <;> constructor <;> linarith only [hL]
  intro x hxX
  by_cases hxV : x ∈ N'.carrier
  · have hc := N'.afX.continuousOn.continuousAt
      (N'.rO.mem_nhds hxV)
    have hGc : ContinuousAt G x := by
      apply hc.snd.congr_of_eventuallyEq
      filter_upwards [N'.rO.mem_nhds hxV] with y hy
      exact aWl y hy
    exact hGc.continuousWithinAt
  · have hne : F x ≠ T := fun h => hxV (hSV ((oW hxX).mp h))
    have hFt : Filter.Tendsto F (nhdsWithin x X) (nhds (F x)) := hFc x hxX
    rcases lt_or_gt_of_ne hne with hFx | hFx
    · change Filter.Tendsto G (nhdsWithin x X) (nhds (G x))
      rw [anQ x hxV, if_pos hFx]
      apply tendsto_order.mpr
      constructor
      · intro d hd
        exact Filter.Eventually.of_forall fun y => hd.trans_le (rTB y).1
      · intro d hd
        let K := N'.cO '' (univ ×ˢ Icc d (L / 2))
        obtain ⟨aB9, hKsub⟩ := abC d (L / 2) hd (by linarith only [hL])
        have hxK : x ∉ K := fun h => hxV (hKsub h)
        have iJ : {y | F y < T} ∈ nhdsWithin x X :=
          hFt.eventually (isOpen_Iio.mem_nhds hFx)
        have kO : Kᶜ ∈ nhdsWithin x X :=
          mem_nhdsWithin_of_mem_nhds (aB9.isOpen_compl.mem_nhds hxK)
        filter_upwards [iJ, kO] with y hyF hyK
        by_cases hyV : y ∈ N'.carrier
        · rw [aWl y hyV]
          have hhi := (hbelow hyV hyF).trans (aDS (N'.dD y).1).2
          by_contra h
          exact hyK ⟨N'.dD y,
            ⟨mem_univ _, le_of_not_gt h, hhi.le⟩, N'.an7 hyV⟩
        · rw [anQ y hyV, if_pos hyF]
          exact hd
    · change Filter.Tendsto G (nhdsWithin x X) (nhds (G x))
      rw [anQ x hxV, if_neg (not_lt_of_gt hFx)]
      apply tendsto_order.mpr
      constructor
      · intro d hd
        let K := N'.cO '' (univ ×ˢ Icc (f cDw) d)
        obtain ⟨aB9, hKsub⟩ := abC (f cDw) d (avs cDw).1 hd
        have hxK : x ∉ K := fun h => hxV (hKsub h)
        have iJ : {y | T < F y} ∈ nhdsWithin x X :=
          hFt.eventually (isOpen_Ioi.mem_nhds hFx)
        have kO : Kᶜ ∈ nhdsWithin x X :=
          mem_nhdsWithin_of_mem_nhds (aB9.isOpen_compl.mem_nhds hxK)
        filter_upwards [iJ, kO] with y hyF hyK
        by_cases hyV : y ∈ N'.carrier
        · rw [aWl y hyV]
          have hlo := (kxA (N'.dD y).1).trans_lt (habove hyV hyF)
          by_contra h
          exact hyK ⟨N'.dD y,
            ⟨mem_univ _, hlo.le, le_of_not_gt h⟩, N'.an7 hyV⟩
        · rw [anQ y hyV, if_neg (not_lt_of_gt hyF)]
          exact hd
      · intro d hd
        exact Filter.Eventually.of_forall fun y => (rTB y).2.trans_lt hd
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.kwo :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := epsilon⁻¹
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∃ lo : ℤ → ℝ,
          let K : Set M := ⋃ i ∈ C.shape.active,
            (C.b9 i).cO ''
              (univ ×ˢ Icc (lo i) (3 * L / 4))
          (∀ i ∈ C.shape.active, -L < lo i ∧ lo i ≤ -L / 2) ∧
          lo a = -L / 2 ∧ IsCompact K ∧
          U = (K ∪ (C.b9 a).region (-L) (lo a)) ∪
            (C.b9 b).region (3 * L / 4) L := by
  obtain ⟨oB, hpos, hcap, r7⟩ :=
    d9.dRi.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C hepsilon a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L : ℝ := epsilon⁻¹
  let T : ℝ := 3 * L / 4
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have hfinite : C.shape.active.Finite := by
    rw [hshape]
    exact Set.finite_Icc a b
  have aqp : 0 < epsilon := C.aaX a ha ▸ (C.b9 a).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have bT7 : L / 2 < T := by dsimp only [T]; linarith
  have bo9 : T < L := by dsimp only [T]; linarith
  have bwA : -L < T := by linarith
  have hpair (i : ℤ) (hi : i ∈ C.shape.active)
      (hi1 : i + 1 ∈ C.shape.active) :
      ∃ m : ℝ, -L < m ∧
        (∀ x ∈ (C.b9 i).region T L,
          x ∈ (C.b9 (i + 1)).carrier ∧
            m < ((C.b9 (i + 1)).dD x).2 ∧
              ((C.b9 (i + 1)).dD x).2 < L / 2) ∧
        (∀ x ∈ (C.b9 (i + 1)).carrier,
          ((C.b9 (i + 1)).dD x).2 < m →
            x ∈ (C.b9 i).region (-L / 2) T) := by
    let N := C.b9 i
    let N' := C.b9 (i + 1)
    have he : N.epsilon = epsilon := C.aaX i hi
    have he' : N'.epsilon = epsilon := C.aaX (i + 1) hi1
    have aiw : N.region (L / 2) L ⊆ N'.carrier :=
      (C.aBY i hi hi1).1
    have adq : N.carrier ∩ N'.carrier ⊆
        N.region (-L / 2) L ∩ N'.region (-L) (L / 2) :=
      C.aGi i hi hi1
    have hTN : T ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [he]
      exact ⟨bwA, bo9⟩
    have hsub (q : aZ) : N.cO (q, T) ∈ N'.carrier := by
      apply aiw
      refine ⟨N.acj ⟨mem_univ _, hTN⟩, ?_⟩
      simpa only [N.aon (q, T) hTN, mem_Ioo] using
        (show T ∈ Ioo (L / 2) L from ⟨bT7, bo9⟩)
    have cQ : N.epsilon ≤ oB := by rw [he]; exact hepsilon
    have aEn : N'.epsilon ≤ oB := by rw [he']; exact hepsilon
    obtain ⟨f, hfs, e6x, bFy⟩ :=
      (r7 N' N aEn cQ T hTN hsub).1
    have hf : Continuous f := hfs.continuous
    have avs (q : aZ) : f q ∈ Ioo (-L) L := by
      simpa only [he'] using e6x q
    have aDS (q : aZ) : f q ∈ Ioo (-L) (L / 2) := by
      have aUm : N'.cO (q, f q) ∈ N'.carrier :=
        N'.acj ⟨mem_univ _, e6x q⟩
      have da1 : N'.cO (q, f q) ∈
          range (fun p : aZ => N.cO (p, T)) := by
        rw [← bFy]
        exact mem_range_self q
      obtain ⟨p, hp⟩ := da1
      have ajL : N'.cO (q, f q) ∈ N.carrier := by
        rw [← hp]
        exact N.acj ⟨mem_univ _, hTN⟩
      have bn4 := (adq ⟨ajL, aUm⟩).2.2.2
      refine ⟨(avs q).1, ?_⟩
      simpa only [N'.aon (q, f q) (e6x q)] using bn4
    let S : Set M := range (fun q : aZ => N.cO (q, T))
    have bzF {x : M} : x ∈ S ↔ x ∈ N.carrier ∧
        (N.dD x).2 = T := by
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨N.acj ⟨mem_univ _, hTN⟩,
          congrArg Prod.snd (N.aon (q, T) hTN)⟩
      · rintro ⟨hx, hxt⟩
        refine ⟨(N.dD x).1, ?_⟩
        rw [← hxt]
        exact N.an7 hx
    have ggE {x : M} (hx : x ∈ N'.carrier) :
        (N'.dD x).2 ∈ Ioo (-L) L := by
      simpa only [he'] using (N'.aa3 x hx).2
    have ayt {x : M} (hx : x ∈ N'.carrier) :
        x ∈ S ↔ (N'.dD x).2 = f (N'.dD x).1 := by
      change x ∈ range (fun q : aZ => N.cO (q, T)) ↔ _
      rw [← bFy]
      constructor
      · rintro ⟨q, rfl⟩
        rw [N'.aon (q, f q) (e6x q)]
      · intro hxeq
        refine ⟨(N'.dD x).1, ?_⟩
        change N'.cO
          ((N'.dD x).1, f (N'.dD x).1) = x
        rw [← hxeq]
        exact N'.an7 hx
    let ctL : Set e8 := {z | -L < z.2 ∧ z.2 < f z.1}
    let ca1 : Set e8 := {z | f z.1 < z.2 ∧ z.2 < L}
    let a23 : Set M := N'.cO '' ctL
    let a5E : Set M := N'.cO '' ca1
    have bS7 : ctL ⊆ N'.acG := by
      intro z hz
      rw [d9.acG, he']
      exact ⟨mem_univ _, hz.1, hz.2.trans (avs z.1).2⟩
    have bW1 : ca1 ⊆ N'.acG := by
      intro z hz
      rw [d9.acG, he']
      exact ⟨mem_univ _, (avs z.1).1.trans hz.1, hz.2⟩
    have aec : IsConnected a23 :=
      (bW2 continuous_const hf
        (fun q => (avs q).1)).image N'.cO
          (N'.acz.continuousOn.mono bS7)
    have aeB : IsConnected a5E :=
      (bW2 hf continuous_const
        (fun q => (avs q).2)).image N'.cO
          (N'.acz.continuousOn.mono bW1)
    have i6Q : a23 ⊆ N'.carrier := by
      rintro x ⟨z, hz, rfl⟩
      exact N'.acj (bS7 hz)
    have ggF : a5E ⊆ N'.carrier := by
      rintro x ⟨z, hz, rfl⟩
      exact N'.acj (bW1 hz)
    have bL3 {x : M} (hx : x ∈ N'.carrier) :
        x ∈ a23 ↔ (N'.dD x).2 < f (N'.dD x).1 := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [N'.aon z (bS7 hz).2] using hz.2
      · intro bLi
        exact ⟨N'.dD x, ⟨(ggE hx).1, bLi⟩,
          N'.an7 hx⟩
    have bL4 {x : M} (hx : x ∈ N'.carrier) :
        x ∈ a5E ↔ f (N'.dD x).1 < (N'.dD x).2 := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [N'.aon z (bW1 hz).2] using hz.1
      · intro bLi
        exact ⟨N'.dD x, ⟨bLi, (ggE hx).2⟩,
          N'.an7 hx⟩
    let E : Set M := N.region (-L) T ∩ N'.carrier
    let J : Set M := N.cO '' (univ ×ˢ Icc (-L / 2) T)
    have fzO : IsOpen E := (N.a5F _ _).inter N'.rO
    have hEJ : E ⊆ J := by
      intro x hx
      have a1i := (adq ⟨hx.1.1, hx.2⟩).1.2.1
      exact ⟨N.dD x, ⟨mem_univ _, a1i.le, hx.1.2.2.le⟩,
        N.an7 hx.1.1⟩
    have dsD : IsCompact J := by
      apply N.aOz
      · rw [he]
        change -L < -L / 2
        linarith
      · rw [he]
        exact bo9
    have hclosure : closure E ⊆ J := closure_minimal hEJ dsD.isClosed
    have b0o {x : M} (hx : x ∈ J) :
        x ∈ N.carrier ∧ (N.dD x).2 ≤ T := by
      rcases hx with ⟨z, hz, rfl⟩
      have aVF : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [he]
        exact ⟨by linarith [hz.2.1], hz.2.2.trans_lt bo9⟩
      exact ⟨N.acj ⟨mem_univ _, aVF⟩,
        by simpa only [N.aon z aVF] using hz.2.2⟩
    have fzP {x : M} (hx : x ∈ closure E) (hxV : x ∈ N'.carrier)
        (hxS : x ∉ S) : x ∈ E := by
      have hxJ := b0o (hclosure hx)
      have aF3 : (N.dD x).2 ≠ T :=
        fun heq => hxS (bzF.mpr ⟨hxJ.1, heq⟩)
      have a1i : -L < (N.dD x).2 := by
        simpa only [he] using (N.aa3 x hxJ.1).2.1
      exact ⟨⟨hxJ.1, a1i, lt_of_le_of_ne hxJ.2 aF3⟩, hxV⟩
    have i6R : closure E ∩ a23 ⊆ E := by
      intro x hx
      have hxV := i6Q hx.2
      apply fzP hx.1 hxV
      intro hxS
      exact ((bL3 hxV).mp hx.2).ne ((ayt hxV).mp hxS)
    have i6S : closure E ∩ a5E ⊆ E := by
      intro x hx
      have hxV := ggF hx.2
      apply fzP hx.1 hxV
      intro hxS
      exact ((bL4 hxV).mp hx.2).ne ((ayt hxV).mp hxS).symm
    let q0 : aZ := (N.dD N.center).1
    let y : M := N'.cO (q0, T)
    have hyD : (q0, T) ∈ ca1 := ⟨(aDS q0).2.trans bT7, bo9⟩
    have i6T : y ∈ a5E := ⟨_, hyD, rfl⟩
    have csQ : y ∉ E := by
      intro hyE
      have bgC := (adq ⟨hyE.1.1, hyE.2⟩).2.2.2
      change (N'.dD (N'.cO (q0, T))).2 < L / 2 at bgC
      rw [N'.aon (q0, T) (bW1 hyD).2] at bgC
      exact (not_lt_of_gt bT7) bgC
    have eFe : Disjoint a5E E := by
      apply Set.disjoint_left.mpr
      intro x dbe hxE
      have gyf := aeB.isPreconnected.subset_of_closure_inter_subset fzO
        ⟨x, dbe, hxE⟩ i6S
      exact csQ (gyf i6T)
    let r : ℝ := 5 * L / 8
    let x0 : M := N.cO (q0, r)
    have hr : r ∈ Ioo (L / 2) T := by
      dsimp only [r, T]
      constructor <;> linarith
    have ck8 : r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [he]
      exact ⟨by linarith [hr.1], hr.2.trans bo9⟩
    have i6U : x0 ∈ N.region (L / 2) L := by
      refine ⟨N.acj ⟨mem_univ _, ck8⟩, ?_⟩
      simpa only [x0, N.aon (q0, r) ck8, mem_Ioo] using
        (show r ∈ Ioo (L / 2) L from ⟨hr.1, hr.2.trans bo9⟩)
    have e6y : x0 ∈ N'.carrier := aiw i6U
    have ggG : x0 ∈ E := by
      refine ⟨⟨i6U.1, ?_⟩, e6y⟩
      simpa only [x0, N.aon (q0, r) ck8, mem_Ioo] using
        (show r ∈ Ioo (-L) T from ⟨by linarith [hr.1], hr.2⟩)
    have nrh : x0 ∉ S := by
      intro hxS
      exact ggG.1.2.2.ne (bzF.mp hxS).2
    have i6V : x0 ∈ a23 := by
      have hne : (N'.dD x0).2 ≠ f (N'.dD x0).1 :=
        fun heq => nrh ((ayt e6y).mpr heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (bL3 e6y).mpr hlt
      · exact False.elim (Set.disjoint_left.mp eFe ((bL4 e6y).mpr hgt) ggG)
    have fzQ : a23 ⊆ E :=
      aec.isPreconnected.subset_of_closure_inter_subset fzO
        ⟨x0, i6V, ggG⟩ i6R
    obtain ⟨cDw, _, hmin⟩ :=
      (isCompact_univ : IsCompact (univ : Set aZ)).exists_isMinOn
        ⟨q0, mem_univ _⟩ hf.continuousOn
    have kxA (q : aZ) : f cDw ≤ f q := hmin (mem_univ q)
    refine ⟨f cDw, (avs cDw).1, ?_, ?_⟩
    · intro x hx
      have hxV : x ∈ N'.carrier :=
        aiw ⟨hx.1, bT7.trans hx.2.1, hx.2.2⟩
      have m4K : x ∉ S := by
        intro hxS
        exact hx.2.1.ne ((bzF.mp hxS).2).symm
      have adhP : x ∉ a23 := by
        intro hxm
        exact (not_lt_of_gt hx.2.1) (fzQ hxm).1.2.2
      have hgt : f (N'.dD x).1 < (N'.dD x).2 := by
        have hne : (N'.dD x).2 ≠ f (N'.dD x).1 :=
          fun heq => m4K ((ayt hxV).mpr heq)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact False.elim (adhP ((bL3 hxV).mpr hlt))
        · exact hgt
      exact ⟨hxV, (kxA _).trans_lt hgt, (adq ⟨hx.1, hxV⟩).2.2.2⟩
    · intro x hxV bLi
      have hxE : x ∈ E := fzQ ((bL3 hxV).mpr (bLi.trans_le (kxA _)))
      exact ⟨hxE.1.1, (adq ⟨hxE.1.1, hxV⟩).1.2.1, hxE.1.2.2⟩
  let m : ℤ → ℝ := fun i =>
    if h : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active then
      Classical.choose (hpair i h.1 h.2) else 0
  have hm (i : ℤ) (hi : i ∈ C.shape.active) (hi1 : i + 1 ∈ C.shape.active) :
      -L < m i ∧
        (∀ x ∈ (C.b9 i).region T L,
          x ∈ (C.b9 (i + 1)).carrier ∧
            m i < ((C.b9 (i + 1)).dD x).2 ∧
              ((C.b9 (i + 1)).dD x).2 < L / 2) ∧
        (∀ x ∈ (C.b9 (i + 1)).carrier,
          ((C.b9 (i + 1)).dD x).2 < m i →
            x ∈ (C.b9 i).region (-L / 2) T) := by
    simpa only [m, dif_pos (And.intro hi hi1)] using Classical.choose_spec (hpair i hi hi1)
  let lo : ℤ → ℝ := fun i =>
    if i ∈ C.shape.active ∧ a < i then
      (-L + min (-L / 2) (m (i - 1))) / 2 else -L / 2
  have c6n : lo a = -L / 2 := by simp [lo]
  have hlo (i : ℤ) (hi : i ∈ C.shape.active) : -L < lo i ∧ lo i ≤ -L / 2 := by
    by_cases hai : a < i
    · have aeH : i - 1 ∈ C.shape.active :=
        (aaD _).mpr (by have hib := ((aaD i).mp hi).2; constructor <;> omega)
      have gUp : i - 1 + 1 ∈ C.shape.active := by simpa only [sub_add_cancel] using hi
      have rS7 := (hm (i - 1) aeH gUp).1
      have afCr : -L < min (-L / 2) (m (i - 1)) := lt_min (by linarith) rS7
      have adhQ := min_le_left (-L / 2) (m (i - 1))
      simp only [lo, if_pos (And.intro hi hai)]
      constructor <;> linarith
    · simp only [lo, hai, and_false, if_false]
      constructor <;> linarith
  have rS8 (i : ℤ) (hi : i ∈ C.shape.active) (hi1 : i + 1 ∈ C.shape.active) :
      lo (i + 1) < m i := by
    have hai : a < i + 1 := by have hai := ((aaD i).mp hi).1; omega
    have rS7 := (hm i hi hi1).1
    have adhQ := min_le_right (-L / 2) (m i)
    simp only [lo, if_pos (And.intro hi1 hai), add_sub_cancel_right]
    linarith
  let K : Set M := ⋃ i ∈ C.shape.active,
    (C.b9 i).cO '' (univ ×ˢ Icc (lo i) T)
  have hKcompact : IsCompact K := by
    apply hfinite.isCompact_biUnion
    intro i hi
    apply (C.b9 i).aOz
    · rw [C.aaX i hi]
      exact (hlo i hi).1
    · rw [C.aaX i hi]
      exact bo9
  have hKU : K ⊆ U := by
    intro x hx
    obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨i, hi, (C.b9 i).acj ?_⟩
    rw [d9.acG, C.aaX i hi]
    exact ⟨mem_univ _, (hlo i hi).1.trans_le hz.2.1, hz.2.2.trans_lt bo9⟩
  have es7 (i : ℤ) (hi : i ∈ C.shape.active) {x : M}
      (hx : x ∈ (C.b9 i).carrier)
      (a1i : lo i ≤ ((C.b9 i).dD x).2)
      (bn4 : ((C.b9 i).dD x).2 ≤ T) : x ∈ K :=
    mem_iUnion₂.mpr ⟨i, hi, (C.b9 i).dD x,
      ⟨mem_univ _, a1i, bn4⟩, (C.b9 i).an7 hx⟩
  have hcover : U = (K ∪ (C.b9 a).region (-L) (lo a)) ∪
      (C.b9 b).region T L := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      have nri : ((C.b9 i).dD x).2 ∈ Ioo (-L) L := by
        simpa only [C.aaX i hi] using ((C.b9 i).aa3 x hxi).2
      by_cases a1i : ((C.b9 i).dD x).2 < lo i
      · by_cases hia : i = a
        · subst i
          exact Or.inl (Or.inr ⟨hxi, nri.1, a1i⟩)
        · have aeH : i - 1 ∈ C.shape.active :=
            (aaD _).mpr (by obtain ⟨hai, hib⟩ := (aaD i).mp hi; constructor <;> omega)
          have gUp : i - 1 + 1 ∈ C.shape.active := by simpa only [sub_add_cancel] using hi
          have j8 : lo i < m (i - 1) := by
            simpa only [sub_add_cancel] using rS8 (i - 1) aeH gUp
          have adhR := (hm (i - 1) aeH gUp).2.2
          have eSx : x ∈ (C.b9 (i - 1)).region (-L / 2) T := by
            apply adhR x
            · simpa only [sub_add_cancel] using hxi
            · simpa only [sub_add_cancel] using a1i.trans j8
          exact Or.inl (Or.inl (es7 (i - 1) aeH eSx.1
            ((hlo (i - 1) aeH).2.trans eSx.2.1.le) eSx.2.2.le))
      · by_cases bn4 : T < ((C.b9 i).dD x).2
        · by_cases hib : i = b
          · subst i
            exact Or.inr ⟨hxi, bn4, nri.2⟩
          · have hnext : i + 1 ∈ C.shape.active :=
              (aaD _).mpr (by obtain ⟨hai, hib'⟩ := (aaD i).mp hi; constructor <;> omega)
            have aPb := (hm i hi hnext).2.1 x ⟨hxi, bn4, nri.2⟩
            exact Or.inl (Or.inl (es7 (i + 1) hnext aPb.1
              ((rS8 i hi hnext).trans aPb.2.1).le (aPb.2.2.trans bT7).le))
        · exact Or.inl (Or.inl (es7 i hi hxi (le_of_not_gt a1i) (le_of_not_gt bn4)))
    · intro x hx
      rcases hx with (hxK | hxneg) | hxpos
      · exact hKU hxK
      · exact mem_iUnion₂.mpr ⟨a, ha, hxneg.1⟩
      · exact mem_iUnion₂.mpr ⟨b, hb, hxpos.1⟩
  exact ⟨lo, hlo, c6n, hKcompact, hcover⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.d9
theorem adaN :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qf (Qd ℝ (Fin 3)) M]
      [Ql (𝓡 3) ∞ M] [Qg M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon = N.epsilon →
      ∀ y : M, y ∈ N'.lK →
      y ∈ closure (N.region 0 N.epsilon⁻¹) →
      y ∉ N.carrier →
      ∃ (R : d9 g) (f : aZ → ℝ),
        (R = N' ∨ R = N'.reverse) ∧
        Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ q, f q ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹) ∧
        (∀ q, -(3 * N.epsilon⁻¹ / 10) < f q ∧
          f q < -(N.epsilon⁻¹ / 5)) ∧
        range (fun q : aZ =>
          N.cO (q, 3 * N.epsilon⁻¹ / 4)) =
          range (fun q : aZ => R.cO (q, f q)) := by
  classical
  obtain ⟨bFO, hF, bxR, cW⟩ :=
    adi2.{u}
  obtain ⟨baE, hG, _, r7⟩ := dRi.{u}
  obtain ⟨avU, hS, _, jg⟩ :=
    b1i.{u} (α := 1 / 100) (by norm_num)
  let C := Real.sqrt 2 * (Real.pi + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hden : 0 < 1000 * (C + 1) := by positivity
  refine ⟨min bFO (min baE (min avU (1 / (1000 * (C + 1))))),
    lt_min hF (lt_min hG (lt_min hS (div_pos zero_lt_one hden))),
    (min_le_left _ _).trans bxR, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hepsilon y dRO hy aoF
  have bSY : 0 < N.scale := N.iO
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have hNF : N.epsilon ≤ bFO := hN.trans (min_le_left _ _)
  have hNG : N.epsilon ≤ baE :=
    hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNS : N.epsilon ≤ avU :=
    hN.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cQ : N.epsilon ≤ 1 / (1000 * (C + 1)) :=
    hN.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcap : N.epsilon ≤ 1 / 200 := hNF.trans bxR
  have hCL : C ≤ L / 1000 := by
    have h := (le_div_iff₀ hden).mp cQ
    have hCe : C * N.epsilon ≤ 1 / 1000 := by nlinarith [N.epsilon_pos]
    calc
      C ≤ (1 / 1000) / N.epsilon := (le_div_iff₀ N.epsilon_pos).mpr hCe
      _ = L / 1000 := by dsimp only [L]; ring
  have hb : (99 : ℝ) / 100 ≤ Real.sqrt (1 - N.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : Real.sqrt (1 + N.epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hc' := (N'.aDr y).mp dRO
  have hinter : (N.carrier ∩ N'.carrier).Nonempty := by
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy N'.carrier N'.rO hc'.1
    exact ⟨z, hz.1, hz'⟩
  have hratio := (jg N N' hNS (by rw [hepsilon]; exact hNS) hinter).2
  have b5Z : (99 : ℝ) / 100 * N.scale ≤ N'.scale :=
    ((lt_div_iff₀ N.iO).mp
      (show (99 : ℝ) / 100 < N'.scale / N.scale by
        linarith [(abs_lt.mp hratio).1])).le
  have d74 : N'.scale ≤ (101 : ℝ) / 100 * N.scale :=
    ((div_lt_iff₀ N.iO).mp
      (show N'.scale / N.scale < (101 : ℝ) / 100 by
        linarith [(abs_lt.mp hratio).2])).le
  have c9h : (9801 : ℝ) / 10000 * N.scale ≤
      N'.scale * Real.sqrt (1 - N.epsilon) := by
    calc
      _ = ((99 / 100) * N.scale) * (99 / 100) := by ring
      _ ≤ _ := mul_le_mul b5Z hb (by norm_num) N'.iO.le
  have ePl : N'.scale * Real.sqrt (1 + N.epsilon) ≤
      (10201 : ℝ) / 10000 * N.scale := by
    calc
      _ ≤ ((101 / 100) * N.scale) * (101 / 100) :=
        mul_le_mul d74 hp (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  let t := 3 * L / 4
  have ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    change -L < t ∧ t < L
    dsimp only [t]
    constructor <;> linarith
  have htpos : 0 < t := by dsimp only [t]; positivity
  have aiw := cW N N' hNF hepsilon y dRO hy aoF
  have sO : ∀ q : aZ, N.cO (q, t) ∈ N'.carrier := by
    intro q
    apply aiw
    refine ⟨N.acj ⟨mem_univ _, ht⟩, ?_⟩
    rw [N.aon (q, t) ht]
    change L / 2 < t ∧ t < L
    dsimp only [t]
    constructor <;> linarith
  obtain ⟨⟨h, hh, hdom, heq⟩, _⟩ :=
    r7 N' N (by rw [hepsilon]; exact hNG) hNG t ht sO
  have habs : ∀ q, L / 5 < |h q| ∧ |h q| < 3 * L / 10 := by
    intro q
    let w := N'.cO (q, h q)
    have ian : w ∈ range (fun p : aZ => N.cO (p, t)) := by
      rw [← heq]
      exact mem_range_self q
    obtain ⟨p, hpw⟩ := ian
    have hwN : w ∈ N.carrier := hpw ▸ N.acj ⟨mem_univ _, ht⟩
    have ieM : w ∈ N'.carrier := N'.acj ⟨mem_univ _, hdom q⟩
    have dRs : (N.dD w).2 = t := by
      rw [← hpw, N.aon (p, t) ht]
    have hwh : (N'.dD w).2 = h q := by
      exact congrArg Prod.snd (N'.aon (q, h q) (hdom q))
    have ieO : N.aDE w = L / 4 := by
      rw [aDE, if_pos hwN, dRs, abs_of_pos htpos]
      dsimp only [t, L]
      ring
    have ieP : N.aDE y = 0 := by simp only [aDE, if_neg aoF]
    have lnh : ENNReal.ofReal ((2475 : ℝ) / 10000 * N.scale * L) ≤
        g.edist w y := by
      have hd := N.ctK w y
      rw [ieO, ieP, sub_zero, abs_of_pos (by positivity : 0 < L / 4)] at hd
      apply (ENNReal.ofReal_le_ofReal ?_).trans hd
      calc
        _ = N.scale * (99 / 100) * (L / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb N.iO.le) (by positivity)
    have lni : g.edist w y ≤
        ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) := by
      have hu := N.dRq hwN hy aoF
      rw [dRs] at hu
      apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
      change N.scale * Real.sqrt (1 + N.epsilon) * (L - t + C) ≤ _
      calc
        _ = N.scale * Real.sqrt (1 + N.epsilon) * (L / 4 + C) := by
          dsimp only [t]
          ring
        _ ≤ N.scale * (101 / 100) * (L / 4 + C) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp N.iO.le)
            (by positivity)
        _ ≤ N.scale * (101 / 100) * (L / 4 + L / 1000) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hCL) (by positivity)
        _ = _ := by ring
    have dRp : ENNReal.ofReal ((9801 : ℝ) / 10000 * N.scale * |h q|) ≤
        g.edist w y := by
      have hdiff : N'.aDE w - N'.aDE y = -|h q| := by
        simp only [aDE, if_pos ieM, if_pos hc'.1, hwh, hc'.2, abs_zero, sub_zero]
        ring
      have hd := N'.ctK w y
      rw [hdiff, abs_neg, abs_abs, hepsilon] at hd
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right c9h (abs_nonneg _))).trans hd
    have lnj : g.edist w y ≤
        ENNReal.ofReal ((10201 : ℝ) / 10000 * N.scale * (|h q| + C)) := by
      have hu := N'.dnD ieM hc'.1
      rw [hc'.2, hwh, zero_sub, abs_neg, hepsilon] at hu
      exact hu.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ePl (add_nonneg (abs_nonneg _) hC.le)))
    constructor
    · by_contra hn
      have ha : |h q| ≤ L / 5 := le_of_not_gt hn
      have hu : g.edist w y ≤
          ENNReal.ofReal ((2050401 : ℝ) / 10000000 * N.scale * L) := by
        apply lnj.trans (ENNReal.ofReal_le_ofReal ?_)
        calc
          _ ≤ (10201 : ℝ) / 10000 * N.scale * (L / 5 + L / 1000) :=
            mul_le_mul_of_nonneg_left (add_le_add ha hCL) (by positivity)
          _ = _ := by ring
      have hstrict : ENNReal.ofReal ((2050401 : ℝ) / 10000000 * N.scale * L) <
          ENNReal.ofReal ((2475 : ℝ) / 10000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos N.iO hL]
      exact (not_le_of_gt hstrict) (lnh.trans hu)
    · by_contra hn
      have ha : 3 * L / 10 ≤ |h q| := le_of_not_gt hn
      have hd : ENNReal.ofReal ((29403 : ℝ) / 100000 * N.scale * L) ≤
          g.edist w y := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans dRp
        calc
          _ = (9801 : ℝ) / 10000 * N.scale * (3 * L / 10) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
      have hstrict : ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) <
          ENNReal.ofReal ((29403 : ℝ) / 100000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos N.iO hL]
      exact (not_le_of_gt hstrict) (hd.trans lni)
  have hnonzero : ∀ q ∈ (univ : Set aZ), h q ≠ 0 := by
    intro q _ hq
    have hbq := (habs q).1
    rw [hq, abs_zero] at hbq
    linarith
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hh.continuous.continuousOn hnonzero with
    mo | abH
  · refine ⟨N'.reverse, fun q => -h q, Or.inr rfl,
      contDiff_neg.contMDiff.comp hh, ?_, ?_, ?_⟩
    · intro q
      change -N'.epsilon⁻¹ < -h q ∧ -h q < N'.epsilon⁻¹
      constructor <;> linarith [(hdom q).1, (hdom q).2]
    · intro q
      have hq : 0 < h q := mo (mem_univ q)
      have hbq := habs q
      rw [abs_of_pos hq] at hbq
      change -(3 * L / 10) < -h q ∧ -h q < -(L / 5)
      constructor <;> linarith [hbq.1, hbq.2]
    · change range (fun q : aZ => N.cO (q, t)) =
        range (fun q : aZ => N'.cO (q, - -h q))
      simpa only [neg_neg] using heq.symm
  · refine ⟨N', h, Or.inl rfl, hh, hdom, ?_, heq.symm⟩
    intro q
    have hq : h q < 0 := abH (mem_univ q)
    have hbq := habs q
    rw [abs_of_neg hq] at hbq
    change -(3 * L / 10) < h q ∧ h q < -(L / 5)
    constructor <;> linarith [hbq.1, hbq.2]
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25.abJ
theorem adgz
    (hS : ca5) (hD : cgn)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (ggz : C1.aqJ = bkU.bcw)
    (eFk : C2.aqJ = bkU.euclidean)
    (hcompact : IsCompact (C1.carrier ∪ C2.carrier)) :
    let +nondep U : TopologicalSpace.Opens M :=
      ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
    Nonempty (PoincareMT.bMj U) := by
  classical
  obtain ⟨P⟩ := nqc C1 ggz
  obtain ⟨_, F, _, _, _, _, _, _, _, v, _, _, _, _, _, _, _, _,
    G, _, _, hG, hGi, hcover, hinter, hmatch, _, _, _, hpre,
    hUopen, cox, hdis, oL, cMW, _⟩ :=
    adfz hS hD C1 C2 P eFk hcompact
  let ell := C1.epsilon⁻¹
  let c := (v + ell) / 2
  let h := (ell - v) / 4
  let a := c - h * (3 / 4)
  let b := c - h * (1 / 2)
  let V : Set M := interior (C1.carrier \ C1.region b ell)
  let L : Set vG := F '' (univ ×ˢ Ioo a b)
  let U0 : Set vG := aAL C1.puncture ∩ P.cover ⁻¹' V
  let B : Set vG := G.source
  let U : TopologicalSpace.Opens M :=
    ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
  change Nonempty (PoincareMT.bMj U)
  change V ∪ G.target = C1.carrier ∪ C2.carrier at hcover
  change V ∩ G.target = C1.region a b at hinter
  change EqOn G P.cover L at hmatch
  change B ∩ G ⁻¹' C1.region a b = L at hpre
  change IsOpen U0 at hUopen
  change ∀ x : vG, -x ∈ U0 ↔ x ∈ U0 at cox
  change Disjoint B ((fun x : vG => -x) '' B) at hdis
  change U0 ∪ B ∪ (fun x : vG => -x) '' B = univ at oL
  change U0 ∩ B = L at cMW
  have b0i (x : vG) (hx : x ∈ B) : -x ∉ B := by
    intro hnx
    exact disjoint_left.mp hdis hx ⟨-x, hnx, neg_neg x⟩
  have dgu (x : vG) : x ∈ U0 ∨ x ∈ B ∨ -x ∈ B := by
    have hx : x ∈ U0 ∪ B ∪ (fun y : vG => -y) '' B :=
      oL.symm ▸ mem_univ x
    rcases hx with (hx | hx) | ⟨y, hy, rfl⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (by simpa only [neg_neg] using hy))
  let H : vG → M := fun x =>
    if x ∈ B then G x else if -x ∈ B then G (-x) else P.cover x
  have hHB (x : vG) (hx : x ∈ B) : H x = G x := by
    simp only [H, if_pos hx]
  have hHN (x : vG) (hx : -x ∈ B) : H x = G (-x) := by
    have hxnot : x ∉ B := fun hxb => b0i x hxb hx
    simp only [H, if_neg hxnot, if_pos hx]
  have hHU (x : vG) (hx : x ∈ U0) : H x = P.cover x := by
    by_cases hxb : x ∈ B
    · exact (hHB x hxb).trans (hmatch (cMW ▸ ⟨hx, hxb⟩))
    by_cases dfa : -x ∈ B
    · exact (hHN x dfa).trans ((hmatch (cMW ▸ ⟨(cox x).mpr hx, dfa⟩)).trans
        (ata.d07 P hx.1))
    · simp only [H, if_neg hxb, if_neg dfa]
  have c1j (x : vG) : H (-x) = H x := by
    by_cases hx : x ∈ B
    · have hn : H (-x) = G x := by
        simpa only [neg_neg] using hHN (-x) (by simpa only [neg_neg] using hx)
      exact hn.trans (hHB x hx).symm
    by_cases hnx : -x ∈ B
    · exact (hHB (-x) hnx).trans (hHN x hnx).symm
    have hxU : x ∈ U0 := (dgu x).resolve_right (fun h => h.elim hx hnx)
    exact (hHU (-x) ((cox x).mpr hxU)).trans
      ((ata.d07 P hxU.1).trans (hHU x hxU).symm)
  have dlP : V ⊆ C1.carrier := fun _ hx => (interior_subset hx).1
  have bfl (x : vG) : H x ∈ (U : Set M) := by
    rcases dgu x with hx | hx | hx
    · rw [hHU x hx]
      exact Or.inl (dlP hx.2)
    · rw [hHB x hx]
      change G x ∈ C1.carrier ∪ C2.carrier
      rw [← hcover]
      exact Or.inr (G.map_source hx)
    · rw [hHN x hx]
      change G (-x) ∈ C1.carrier ∪ C2.carrier
      rw [← hcover]
      exact Or.inr (G.map_source hx)
  let Hc : vG → U := fun x => ⟨H x, bfl x⟩
  let dG : PartialDiffeomorph (𝓡 3) (𝓡 3) vG M ∞ :=
    { toPartialEquiv := G.toPartialEquiv
      open_source := G.open_source
      open_target := G.open_target
      contMDiffOn_toFun := hG
      contMDiffOn_invFun := hGi }
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let dn : Diffeomorph (𝓡 3) (𝓡 3) vG vG ∞ :=
    { toEquiv :=
        { toFun := fun x => -x
          invFun := fun x => -x
          left_inv := neg_neg
          right_inv := neg_neg }
      contMDiff_toFun := contMDiff_neg_sphere
      contMDiff_invFun := contMDiff_neg_sphere }
  have b7c : IsOpen {x : vG | -x ∈ B} :=
    G.open_source.preimage dn.continuous
  have i6r : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H := by
    intro x
    rcases dgu x with hx | hx | hx
    · exact (P.aHq ⟨x, hx.1⟩).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hUopen.mem_nhds hx) (fun y hy => hHU y hy))
    · have hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x :=
        ⟨dG, hx, fun _ _ => rfl⟩
      exact hg.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (G.open_source.mem_nhds hx) (fun y hy => hHB y hy))
    · have hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (-x) :=
        ⟨dG, hx, fun _ _ => rfl⟩
      have hc := (dn.isLocalDiffeomorph x).comp (𝓡 3) M hg
      exact hc.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (b7c.mem_nhds hx) (fun y hy => hHN y hy))
  have npU : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Hc := by
    intro x
    have hi := Poincare.auM (𝓡 3) U (Hc x)
    have hc := (i6r x).comp (𝓡 3) U hi.localInverse_isLocalDiffeomorphAt
    apply hc.congr_of_eventuallyEq
    have hev : ∀ᶠ y in 𝓝 x, H y ∈ hi.localInverse.source :=
      i6r.contMDiff.continuous.continuousAt
        (hi.localInverse_open_source.mem_nhds hi.localInverse_mem_source)
    filter_upwards [hev] with y hy
    apply Subtype.ext
    exact (hi.localInverse_right_inv hy).symm
  have hsurj : Function.Surjective Hc := by
    intro y
    have hy : y.val ∈ V ∪ G.target := hcover.symm ▸ y.property
    rcases hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ := P.image_eq.symm ▸ dlP hy
      have hxU : x ∈ U0 := ⟨hx, by change P.cover x ∈ V; rw [hxy]; exact hy⟩
      exact ⟨x, Subtype.ext ((hHU x hxU).trans hxy)⟩
    · exact ⟨G.symm y.val,
        Subtype.ext ((hHB _ (G.map_target hy)).trans (G.right_inv hy))⟩
  have mD (x y : vG) (hx : x ∈ U0) (hy : y ∈ B)
      (hxy : H x = H y) : x = y ∨ x = -y := by
    have heq : P.cover x = G y := (hHU x hx).symm.trans (hxy.trans (hHB y hy))
    have hyr : G y ∈ C1.region a b :=
      hinter ▸ ⟨heq ▸ hx.2, G.map_source hy⟩
    have hyL : y ∈ L := hpre ▸ ⟨hy, hyr⟩
    have hyU : y ∈ U0 := (cMW.symm ▸ hyL).1
    apply (P.fibers x y hx.1 hyU.1).mp
    exact (hHU x hx).symm.trans (hxy.trans (hHU y hyU))
  have cQ (x y : vG) (hx : x ∈ U0 ∨ x ∈ B)
      (hy : y ∈ U0 ∨ y ∈ B) (hxy : H x = H y) : x = y ∨ x = -y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (P.fibers x y hx.1 hy.1).mp
        ((hHU x hx).symm.trans (hxy.trans (hHU y hy)))
    · exact mD x y hx hy hxy
    · rcases mD y x hy hx hxy.symm with heq | heq
      · exact Or.inl heq.symm
      · exact Or.inr (by simpa only [neg_neg] using
          (congrArg       (fun z : vG => -z) heq).symm)
    · exact Or.inl (G.injOn hx hy ((hHB x hx).symm.trans (hxy.trans (hHB y hy))))
  have hrep (x : vG) :
      ∃ x' : vG, (x' ∈ U0 ∨ x' ∈ B) ∧
        (x' = x ∨ x' = -x) ∧ H x' = H x := by
    rcases dgu x with hx | hx | hx
    · exact ⟨x, Or.inl hx, Or.inl rfl, rfl⟩
    · exact ⟨x, Or.inr hx, Or.inl rfl, rfl⟩
    · exact ⟨-x, Or.inr hx, Or.inr rfl, c1j x⟩
  have hfibers (x y : vG) : H x = H y ↔ x = y ∨ x = -y := by
    constructor
    · intro hxy
      obtain ⟨x', hx', hsx, hHx⟩ := hrep x
      obtain ⟨y', hy', hsy, hHy⟩ := hrep y
      have hs := cQ x' y' hx' hy' (hHx.trans (hxy.trans hHy.symm))
      rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
        rcases hs with heq | heq
      all_goals first
        | exact Or.inl heq
        | exact Or.inr heq
        | exact Or.inl (by simpa only [neg_neg] using heq)
        | exact Or.inr (by simpa only [neg_neg] using heq)
        | exact Or.inl (by simpa only [neg_neg] using
            (congrArg       (fun z : vG => -z) heq))
        | exact Or.inr (by simpa only [neg_neg] using
            (congrArg       (fun z : vG => -z) heq))
    · rintro (rfl | rfl)
      · rfl
      · exact c1j y
  refine ⟨{ cover := Hc, surjective := hsurj, fibers := ?_, aHq := npU }⟩
  intro x y
  constructor
  · intro hxy
    exact (hfibers x y).mp (congrArg Subtype.val hxy)
  · intro hxy
    exact Subtype.ext ((hfibers x y).mpr hxy)
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25.abJ
variable {M : Type u} [Qb M] [Qf E3 M]
  [Ql (𝓡 3) ∞ M] [Qg M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M} {C1 C2 : bnP g}
  {P2 : PoincareMT.ata M C2.puncture C2.carrier}
theorem e6v.adeE
    (hS : ca5) (hD : cgn)
    (P1 : PoincareMT.ata M C1.puncture C1.carrier)
    (d : e6v C1 C2 P2) :
    let U : TopologicalSpace.Opens M :=
      ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
    Nonempty (PoincareMT.bMj U) := by
  classical
  let P := P1
  obtain ⟨F, G, hG, hGi, hcover, hinter, hmatch, hpre,
    hUopen, cox, hdis, oL, cMW⟩ :=
    e6v.adeF hS hD P1 d
  let ell := C1.epsilon⁻¹
  let c := (d.v + ell) / 2
  let h := (ell - d.v) / 4
  let a := c - h * (3 / 4)
  let b := c - h * (1 / 2)
  let V : Set M := interior (C1.carrier \ C1.region b ell)
  let L : Set vG := F '' (univ ×ˢ Ioo a b)
  let U0 : Set vG := aAL C1.puncture ∩ P.cover ⁻¹' V
  let B : Set vG := G.source
  let U : TopologicalSpace.Opens M :=
    ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
  change Nonempty (PoincareMT.bMj U)
  change V ∪ G.target = C1.carrier ∪ C2.carrier at hcover
  change V ∩ G.target = C1.region a b at hinter
  change EqOn G P.cover L at hmatch
  change B ∩ G ⁻¹' C1.region a b = L at hpre
  change IsOpen U0 at hUopen
  change ∀ x : vG, -x ∈ U0 ↔ x ∈ U0 at cox
  change Disjoint B ((fun x : vG => -x) '' B) at hdis
  change U0 ∪ B ∪ (fun x : vG => -x) '' B = univ at oL
  change U0 ∩ B = L at cMW
  have b0i (x : vG) (hx : x ∈ B) : -x ∉ B := by
    intro hnx
    exact disjoint_left.mp hdis hx ⟨-x, hnx, neg_neg x⟩
  have dgu (x : vG) : x ∈ U0 ∨ x ∈ B ∨ -x ∈ B := by
    have hx : x ∈ U0 ∪ B ∪ (fun y : vG => -y) '' B :=
      oL.symm ▸ mem_univ x
    rcases hx with (hx | hx) | ⟨y, hy, rfl⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (by simpa only [neg_neg] using hy))
  let H : vG → M := fun x =>
    if x ∈ B then G x else if -x ∈ B then G (-x) else P.cover x
  have hHB (x : vG) (hx : x ∈ B) : H x = G x := by
    simp only [H, if_pos hx]
  have hHN (x : vG) (hx : -x ∈ B) : H x = G (-x) := by
    have hxnot : x ∉ B := fun hxb => b0i x hxb hx
    simp only [H, if_neg hxnot, if_pos hx]
  have hHU (x : vG) (hx : x ∈ U0) : H x = P.cover x := by
    by_cases hxb : x ∈ B
    · exact (hHB x hxb).trans (hmatch (cMW ▸ ⟨hx, hxb⟩))
    by_cases dfa : -x ∈ B
    · exact (hHN x dfa).trans ((hmatch (cMW ▸ ⟨(cox x).mpr hx, dfa⟩)).trans
        (ata.d07 P hx.1))
    · simp only [H, if_neg hxb, if_neg dfa]
  have c1j (x : vG) : H (-x) = H x := by
    by_cases hx : x ∈ B
    · have hn : H (-x) = G x := by
        simpa only [neg_neg] using hHN (-x) (by simpa only [neg_neg] using hx)
      exact hn.trans (hHB x hx).symm
    by_cases hnx : -x ∈ B
    · exact (hHB (-x) hnx).trans (hHN x hnx).symm
    have hxU : x ∈ U0 := (dgu x).resolve_right (fun h => h.elim hx hnx)
    exact (hHU (-x) ((cox x).mpr hxU)).trans
      ((ata.d07 P hxU.1).trans (hHU x hxU).symm)
  have dlP : V ⊆ C1.carrier := fun _ hx => (interior_subset hx).1
  have bfl (x : vG) : H x ∈ (U : Set M) := by
    rcases dgu x with hx | hx | hx
    · rw [hHU x hx]
      exact Or.inl (dlP hx.2)
    · rw [hHB x hx]
      change G x ∈ C1.carrier ∪ C2.carrier
      rw [← hcover]
      exact Or.inr (G.map_source hx)
    · rw [hHN x hx]
      change G (-x) ∈ C1.carrier ∪ C2.carrier
      rw [← hcover]
      exact Or.inr (G.map_source hx)
  let Hc : vG → U := fun x => ⟨H x, bfl x⟩
  let dG : PartialDiffeomorph (𝓡 3) (𝓡 3) vG M ∞ :=
    { toPartialEquiv := G.toPartialEquiv
      open_source := G.open_source
      open_target := G.open_target
      contMDiffOn_toFun := hG
      contMDiffOn_invFun := hGi }
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let dn : Diffeomorph (𝓡 3) (𝓡 3) vG vG ∞ :=
    { toEquiv :=
        { toFun := fun x => -x
          invFun := fun x => -x
          left_inv := neg_neg
          right_inv := neg_neg }
      contMDiff_toFun := contMDiff_neg_sphere
      contMDiff_invFun := contMDiff_neg_sphere }
  have b7c : IsOpen {x : vG | -x ∈ B} :=
    G.open_source.preimage dn.continuous
  have i6r : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H := by
    intro x
    rcases dgu x with hx | hx | hx
    · exact (P.aHq ⟨x, hx.1⟩).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hUopen.mem_nhds hx) (fun y hy => hHU y hy))
    · have hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x :=
        ⟨dG, hx, fun _ _ => rfl⟩
      exact hg.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (G.open_source.mem_nhds hx) (fun y hy => hHB y hy))
    · have hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (-x) :=
        ⟨dG, hx, fun _ _ => rfl⟩
      have hc := (dn.isLocalDiffeomorph x).comp (𝓡 3) M hg
      exact hc.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (b7c.mem_nhds hx) (fun y hy => hHN y hy))
  have npU : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Hc := by
    intro x
    have hi := Poincare.auM (𝓡 3) U (Hc x)
    have hc := (i6r x).comp (𝓡 3) U hi.localInverse_isLocalDiffeomorphAt
    apply hc.congr_of_eventuallyEq
    have hev : ∀ᶠ y in 𝓝 x, H y ∈ hi.localInverse.source :=
      i6r.contMDiff.continuous.continuousAt
        (hi.localInverse_open_source.mem_nhds hi.localInverse_mem_source)
    filter_upwards [hev] with y hy
    apply Subtype.ext
    exact (hi.localInverse_right_inv hy).symm
  have hsurj : Function.Surjective Hc := by
    intro y
    have hy : y.val ∈ V ∪ G.target := hcover.symm ▸ y.property
    rcases hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ := P.image_eq.symm ▸ dlP hy
      have hxU : x ∈ U0 := ⟨hx, by change P.cover x ∈ V; rw [hxy]; exact hy⟩
      exact ⟨x, Subtype.ext ((hHU x hxU).trans hxy)⟩
    · exact ⟨G.symm y.val,
        Subtype.ext ((hHB _ (G.map_target hy)).trans (G.right_inv hy))⟩
  have mD (x y : vG) (hx : x ∈ U0) (hy : y ∈ B)
      (hxy : H x = H y) : x = y ∨ x = -y := by
    have heq : P.cover x = G y := (hHU x hx).symm.trans (hxy.trans (hHB y hy))
    have hyr : G y ∈ C1.region a b :=
      hinter ▸ ⟨heq ▸ hx.2, G.map_source hy⟩
    have hyL : y ∈ L := hpre ▸ ⟨hy, hyr⟩
    have hyU : y ∈ U0 := (cMW.symm ▸ hyL).1
    apply (P.fibers x y hx.1 hyU.1).mp
    exact (hHU x hx).symm.trans (hxy.trans (hHU y hyU))
  have cQ (x y : vG) (hx : x ∈ U0 ∨ x ∈ B)
      (hy : y ∈ U0 ∨ y ∈ B) (hxy : H x = H y) : x = y ∨ x = -y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (P.fibers x y hx.1 hy.1).mp
        ((hHU x hx).symm.trans (hxy.trans (hHU y hy)))
    · exact mD x y hx hy hxy
    · rcases mD y x hy hx hxy.symm with heq | heq
      · exact Or.inl heq.symm
      · exact Or.inr (by simpa only [neg_neg] using
          (congrArg       (fun z : vG => -z) heq).symm)
    · exact Or.inl (G.injOn hx hy ((hHB x hx).symm.trans (hxy.trans (hHB y hy))))
  have hrep (x : vG) :
      ∃ x' : vG, (x' ∈ U0 ∨ x' ∈ B) ∧
        (x' = x ∨ x' = -x) ∧ H x' = H x := by
    rcases dgu x with hx | hx | hx
    · exact ⟨x, Or.inl hx, Or.inl rfl, rfl⟩
    · exact ⟨x, Or.inr hx, Or.inl rfl, rfl⟩
    · exact ⟨-x, Or.inr hx, Or.inr rfl, c1j x⟩
  have hfibers (x y : vG) : H x = H y ↔ x = y ∨ x = -y := by
    constructor
    · intro hxy
      obtain ⟨x', hx', hsx, hHx⟩ := hrep x
      obtain ⟨y', hy', hsy, hHy⟩ := hrep y
      have hs := cQ x' y' hx' hy' (hHx.trans (hxy.trans hHy.symm))
      rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
        rcases hs with heq | heq
      all_goals first
        | exact Or.inl heq
        | exact Or.inr heq
        | exact Or.inl (by simpa only [neg_neg] using heq)
        | exact Or.inr (by simpa only [neg_neg] using heq)
        | exact Or.inl (by simpa only [neg_neg] using
            (congrArg       (fun z : vG => -z) heq))
        | exact Or.inr (by simpa only [neg_neg] using
            (congrArg       (fun z : vG => -z) heq))
    · rintro (rfl | rfl)
      · rfl
      · exact c1j y
  refine ⟨{ cover := Hc, surjective := hsurj, fibers := ?_, aHq := npU }⟩
  intro x y
  constructor
  · intro hxy
    exact (hfibers x y).mp (congrArg Subtype.val hxy)
  · intro hxy
    exact Subtype.ext ((hfibers x y).mpr hxy)
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem fObₚ
    {M : Type*} [Qb M]
    [Qf (Qd ℝ (Fin 3)) M] [Ql (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {z : e8} (hz : z ∈ N.acG) :
    Function.Injective (mfderiv CylModel (𝓡 3) N.cO z) := by
  have hh := mfderiv_comp z
    ((N.afX.contMDiffAt
      (N.rO.mem_nhds (N.acj hz))).mdifferentiableAt (by simp))
    ((N.acz.contMDiffAt
      (N.aJf.mem_nhds hz)).mdifferentiableAt (by simp))
  have heq : N.dD ∘ N.cO =ᶠ[𝓝 z] id := by
    filter_upwards [N.aJf.mem_nhds hz] with w hw
    exact N.aib hw
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  have hleft (v : TangentSpace CylModel z) :
      mfderiv (𝓡 3) CylModel N.dD (N.cO z)
        (mfderiv CylModel (𝓡 3) N.cO z v) = v :=
    (congrArg (fun L => L v) hh).symm
  intro v w hvw
  rw [← hleft v, ← hleft w, hvw]
theorem aduV :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qd ℝ (Fin 3)) M] [Ql (𝓡 3) ∞ M]
        [Qg M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∃ (r : ℝ) (D : Qj CylModel CylModel
            e8 e8 ∞)
          (F : e8 → e8),
          0 < r ∧ Qh CylModel CylModel ∞ F ∧
          (∀ p : e8, (D p).2 = p.2) ∧
          (∀ p : e8, (F p).1 = p.1) ∧
          (∀ p : e8, F p ∈ A.acG) ∧
          (∀ q : aZ, deriv (fun t : ℝ => (F (q, t)).2) 0 ≠ 0) ∧
          ∀ t : ℝ, |t| < r →
            s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
            (∀ q : aZ, B.cO (q, s + t) ∈ A.carrier) ∧
            ∀ q : aZ, F (q, t) =
              A.dD (B.cO ((D.symm (q, t)).1, s + t)) := by
  obtain ⟨ε₀, hε₀, bvP, aTm⟩ := aduS.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc
  obtain ⟨R, D, hR, axY, bIX⟩ := aTm A B hA hB s hs hc
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let σ : ℝ → ℝ := fun t => t * b t
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.mul b.contDiff
  have bCU (t : ℝ) (ht : |t| < r) : σ t = t := by
    have hb : b t = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp only [σ, hb, mul_one]
  have b1y (t : ℝ) : |σ t| < R := by
    by_cases ht : |t| < 2 * r
    · have hle : |σ t| ≤ |t| := by
        dsimp [σ]
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := t), abs_nonneg t]
      exact hle.trans_lt (ht.trans hrR)
    · have hb : b t = 0 := b.zero_of_le_dist
        (by simpa [Real.dist_eq] using le_of_not_gt ht)
      simpa [σ, hb] using hR
  have d8P (p : e8) : (D.symm p).2 = p.2 := by
    simpa only [D.apply_symm_apply] using (axY (D.symm p)).symm
  have hbound (t : ℝ) := (bIX (σ t) (b1y t)).1
  have hcont (t : ℝ) := (bIX (σ t) (b1y t)).2.1
  have hagree (t : ℝ) := (bIX (σ t) (b1y t)).2.2
  let S : e8 → e8 := fun p => (p.1, σ p.2)
  have hS : Qh CylModel CylModel ∞ S :=
    contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd)
  let bp : e8 → e8 :=
    fun p => ((D.symm (S p)).1, s + σ p.2)
  have hbp : Qh CylModel CylModel ∞ bp :=
    (contMDiff_fst.comp (D.symm.contMDiff.comp hS)).prodMk
      (contMDiff_const.add (hσ.contMDiff.comp contMDiff_snd))
  have d8Q (p : e8) : bp p ∈ B.acG :=
    ⟨mem_univ _, hbound p.2⟩
  have a5y (p : e8) : B.cO (bp p) ∈ A.carrier :=
    hcont p.2 (D.symm (S p)).1
  have hB : Qh CylModel (𝓡 3) ∞ (fun p => B.cO (bp p)) := by
    intro p
    exact (B.acz.contMDiffAt
      (B.aJf.mem_nhds (d8Q p))).comp p hbp.contMDiffAt
  let F : e8 → e8 :=
    fun p => A.dD (B.cO (bp p))
  have hF : Qh CylModel CylModel ∞ F := by
    intro p
    exact (A.afX.contMDiffAt
      (A.rO.mem_nhds (a5y p))).comp p hB.contMDiffAt
  have ct1 (p : e8) : (F p).1 = p.1 := by
    have hh := hagree p.2 (D.symm (S p)).1
    have hpair : ((D.symm (S p)).1, σ p.2) = D.symm (S p) :=
      Prod.ext rfl (d8P (S p)).symm
    rw [hpair, D.apply_symm_apply] at hh
    exact hh.symm
  refine ⟨r, D, F, hr, hF, axY, ct1,
    (fun p => A.aa3 _ (a5y p)), ?_, ?_⟩
  · intro q
    apply aOB.jEc F hF ct1 (q, 0)
    let T : Qj CylModel CylModel e8 e8 ∞ :=
      { toEquiv := (Equiv.refl aZ).prodCongr (Equiv.addLeft s)
        contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)
        contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd) }
    have igT : bp = fun p => T (D.symm (S p)) := by
      funext p
      exact Prod.ext rfl (congrArg (s + ·) (d8P (S p))).symm
    have hSe : S =ᶠ[𝓝 (q, (0 : ℝ))] id := by
      have hn : {p : e8 | |p.2| < r} ∈ 𝓝 (q, (0 : ℝ)) :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simpa using hr)
      filter_upwards [hn] with p hp
      exact Prod.ext rfl (bCU p.2 hp)
    have igV : Function.Injective (mfderiv CylModel CylModel bp (q, 0)) := by
      rw [igT]
      have heq : (fun p => T (D.symm (S p))) =ᶠ[𝓝 (q, (0 : ℝ))]
          fun p => T (D.symm p) := hSe.fun_comp (fun p => T (D.symm p))
      rw [heq.mfderiv_eq]
      exact ((D.symm.trans T).mfderivToContinuousLinearEquiv (by simp) (q, 0)).injective
    have igW : Function.Injective
        (mfderiv CylModel (𝓡 3) (fun p => B.cO (bp p)) (q, 0)) := by
      change Function.Injective (mfderiv CylModel (𝓡 3) (B.cO ∘ bp) (q, 0))
      rw [mfderiv_comp (q, (0 : ℝ))
        ((B.acz.contMDiffAt
          (B.aJf.mem_nhds (d8Q (q, 0)))).mdifferentiableAt (by simp))
        (hbp.mdifferentiableAt (by simp))]
      exact (fObₚ B (d8Q (q, 0))).comp igV
    have dmc : Function.Injective (mfderiv (𝓡 3) CylModel A.dD
        (B.cO (bp (q, 0)))) := by
      intro v w hvw
      have hv := A.c1h (a5y (q, 0)) v
      have hw := A.c1h (a5y (q, 0)) w
      rw [← hv, ← hw, hvw]
    change Function.Injective (mfderiv CylModel CylModel
      (A.dD ∘ (fun p => B.cO (bp p))) (q, 0))
    rw [mfderiv_comp (q, (0 : ℝ))
      ((A.afX.contMDiffAt
        (A.rO.mem_nhds (a5y (q, 0)))).mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp))]
    exact dmc.comp igW
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · simpa only [bCU t ht] using hbound t
    · intro q
      simpa only [bCU t ht] using hcont t q
    · intro q
      simp only [F, bp, S, bCU t ht]
end PoincareMT.d9
end
section
noncomputable section
open Set PoincareMT
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem qns
    {M : Type*} [Qb M] [Qf E3 M] [T2Space M]
    (e : Qa M E3) (het : e.target = univ)
    (he : Qi (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qi (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {K : Set M} (hK : Qc K) (hKs : K ⊆ e.source)
    (l7 : closure (interior K) = K)
    (c : Qa e8 M)
    (hc : Qi CylModel (𝓡 3) ∞ c c.source)
    (hci : Qi (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hcs : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hct : c.target ⊆ e.source)
    (cW : frontier K = range (fun q : aZ => c (q, 0)))
    (kH : ∀ y ∈ c.target, y ∈ K ↔ 0 ≤ (c.symm y).2) :
    ∃ b : Qa E3 M,
      Metric.closedBall 0 1 ⊆ b.source ∧ b.target ⊆ e.source ∧
      Qi (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qi (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.closedBall 0 1 = K := by
  let L := e '' K
  have hL : Qc L := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have himage : e.IsImage K L := e.dUd hKs
  have hLi : interior L = e '' interior K := by
    have h := himage.interior.image_eq
    rw [inter_eq_right.mpr (interior_subset.trans hKs), het, univ_inter] at h
    exact h.symm
  have drQ : closure (interior L) = L := by
    rw [hLi]
    obtain ⟨_, _, hclosure, _⟩ := e.fqD
      isOpen_interior (l7.symm ▸ hK) (l7.symm ▸ hKs)
    simpa only [l7] using hclosure
  have hLf : frontier L = e '' frontier K := by
    have h := himage.frontier.image_eq
    rw [inter_eq_right.mpr (hK.isClosed.frontier_subset.trans hKs), het, univ_inter] at h
    exact h.symm
  let j := c.trans e
  have hjs : univ ×ˢ Ioo (-δ) δ ⊆ j.source := by
    intro z hz
    exact ⟨hcs hz, hct (c.map_source (hcs hz))⟩
  have hjf : frontier L = range (fun q : aZ => j (q, 0)) := by
    rw [hLf, cW, ← range_comp]
    rfl
  have iGI (y : E3) (hy : y ∈ j.target) : y ∈ L ↔ 0 ≤ (j.symm y).2 := by
    rw [← himage.symm_apply_mem_iff hy.1]
    exact kH _ hy.2
  obtain ⟨f, hfs, _, hf, hfi, hfL⟩ := qnq
    hL drQ j (he.comp (hc.mono inter_subset_left) inter_subset_right)
    (hci.comp (hei.mono inter_subset_left) inter_subset_right) hδ hjs hjf iGI
  let b := f.trans e.symm
  have hbs : Metric.closedBall (0 : E3) 1 ⊆ b.source := by
    intro x hx
    refine ⟨hfs hx, ?_⟩
    change f x ∈ e.target
    rw [het]
    exact mem_univ _
  refine ⟨b, hbs, inter_subset_left,
    hei.comp (hf.mono inter_subset_left) inter_subset_right,
    hfi.comp (he.mono inter_subset_left) inter_subset_right, ?_⟩
  change (e.symm ∘ f) '' Metric.closedBall 0 1 = K
  rw [image_comp, hfL]
  exact e.toPartialEquiv.symm_image_image_of_subset_source hKs
end Poincare.Manifold.kG
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
theorem abwi
    {w a b : ℝ} (hw : 0 < w) (hab : a < b) {g : P2 → P2}
    (hg : fF g (Icc (-w) w ×ˢ Icc a b))
    (hi : InjOn g (Icc (-w) w ×ˢ Icc a b))
    (hcenter : ∀ t ∈ Icc a b, g (0, t) = (t, 0))
    (hzero : ∀ p ∈ Icc (-w) w ×ˢ Icc a b, (g p).2 = 0 ↔ p.1 = 0) :
    ∃ o : Bool,
      (∀ p ∈ Ioc (0 : ℝ) w ×ˢ Icc a b, 0 < aht.aAr.sign o * (g p).2) ∧
      (∀ p ∈ Ico (-w) 0 ×ˢ Icc a b, aht.aAr.sign o * (g p).2 < 0) := by
  have hp : Ioc (0 : ℝ) w ×ˢ Icc a b ⊆ Icc (-w) w ×ˢ Icc a b := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hn : Ico (-w) 0 ×ˢ Icc a b ⊆ Icc (-w) w ×ˢ Icc a b := by
    intro p hp
    exact ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  have ju : ContinuousOn (fun p => (g p).2) (Icc (-w) w ×ˢ Icc a b) :=
    continuous_snd.comp_continuousOn hg.continuousOn
  have hpos := (isPreconnected_Ioc.prod isPreconnected_Icc).mapsTo_Ioi_or_Iio
    (ju.mono hp) (fun p h h0 => (ne_of_gt h.1.1) ((hzero p (hp h)).mp h0))
  have hneg := (isPreconnected_Ico.prod isPreconnected_Icc).mapsTo_Ioi_or_Iio
    (ju.mono hn) (fun p h h0 => (ne_of_lt h.1.2) ((hzero p (hn h)).mp h0))
  let m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hmid : (0, m) ∈ interior (Icc (-w) w ×ˢ Icc a b) := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨neg_neg_of_pos hw, hw⟩, hm⟩
  have iWq := hg.ciM rfl hi hmid
  rw [hcenter m (Ioo_subset_Icc_self hm)] at iWq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ iWq
  have hex (s : ℝ) (hs : |s| < r) :
      ∃ p ∈ Icc (-w) w ×ˢ Icc a b, (g p).2 = s := by
    have iJ : (m, s) ∈ ball (m, (0 : ℝ)) r := by
      simpa only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
        sub_zero, max_eq_right (abs_nonneg s)] using hs
    obtain ⟨p, hp', hv⟩ := interior_subset (hball iJ)
    exact ⟨p, hp', congrArg Prod.snd hv⟩
  obtain ⟨p, hp', aVM⟩ := hex (r / 2)
    (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  obtain ⟨q, hq', a9a⟩ := hex (-(r / 2))
    (by rw [abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  have hpv : 0 < (g p).2 := aVM.symm ▸ half_pos hr
  have hqv : (g q).2 < 0 := a9a.symm ▸ neg_neg_of_pos (half_pos hr)
  have hpn : p.1 ≠ 0 := fun h => (ne_of_gt hpv) ((hzero p hp').mpr h)
  have hqn : q.1 ≠ 0 := fun h => (ne_of_lt hqv) ((hzero q hq').mpr h)
  rcases hpos with hpos | hpos <;> rcases hneg with hneg | hneg
  · exfalso
    rcases lt_or_gt_of_ne hqn with hq | hq
    · exact (not_lt_of_ge hqv.le) (hneg ⟨⟨hq'.1.1, hq⟩, hq'.2⟩)
    · exact (not_lt_of_ge hqv.le) (hpos ⟨⟨hq, hq'.1.2⟩, hq'.2⟩)
  · exact ⟨false, fun _ h => by simpa [aht.aAr.sign] using hpos h,
      fun _ h => by simpa [aht.aAr.sign] using hneg h⟩
  · exact ⟨true, fun _ h => by simpa [aht.aAr.sign] using hpos h,
      fun _ h => by simpa [aht.aAr.sign] using hneg h⟩
  · exfalso
    rcases lt_or_gt_of_ne hpn with hp | hp
    · exact (not_lt_of_ge hpv.le) (hneg ⟨⟨hp'.1.1, hp⟩, hp'.2⟩)
    · exact (not_lt_of_ge hpv.le) (hpos ⟨⟨hp, hp'.1.2⟩, hp'.2⟩)
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aaBX
    {X E ι κ : Type*} [MetricSpace X] [Finite κ] [DecidableEq κ]
    [Qe E] [Qk ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {R Q₀ : Set X}
    (O₀ S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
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
    (hR : Qc R) (he : j3 e R) (hSR : ∀ i, S i ⊆ interior R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    (bze : Convex ℝ J.space) (hJR : MapsTo Q.symm J.space (interior R))
    (H : V3 ≃ᴬ[ℝ] P3) (t : ℝ)
    (hpres : asa
      ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}))
    (lU : ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}) ⊆ interior J.space)
    (mD : ∀ w ∈ (Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t},
      ∀ V : Set V3, IsOpen V → w ∈ V → ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ V ∩ interior J.space ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, (H x).2 - t = (B x).1.1) :
    ∃ (S' : κ → Set X) (_sS' : ∀ i, oG e (S' i)),
      Pairwise (fun i j => Disjoint (S' i) (S' j)) ∧ (∀ i, S' i ⊆ interior R) ∧
      (⋃ i, S' i) ⊆ (⋃ i, S i) ∪ Q.symm '' interior J.space ∧
      ((Q '' ((⋃ i, S' i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}) = ∅ ∧
      ∃ (O' : κ → Set X) (W' : ∀ i, (S' i × unitInterval) ≃ₜ closure (O' i))
        (B' : κ × Bool → Set X) (_sB' : ∀ i, oG e (B' i)),
        (∀ i, IsOpen (O' i) ∧ closure (O' i) ⊆ interior R) ∧
        Pairwise (fun i j => Disjoint (closure (O' i)) (closure (O' j))) ∧
        (∀ i z, (W' i z : X) ∈ O' i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ i z, (W' i z : X) ∈ S' i ↔ (z.2 : ℝ) = 1/2) ∧
        (∀ i, S' i ⊆ closure (O' i)) ∧
        Qc (R \ ⋃ i, O' i) ∧ j3 e (R \ ⋃ i, O' i) ∧
        ank e f (R \ ⋃ i, O' i) ∧
        Pairwise (fun i j => Disjoint (B' i) (B' j)) ∧
        (∀ i, B' i ⊆ closure (O' i.1)) ∧ frontier (R \ ⋃ i, O' i) = frontier R ∪ ⋃ i, B' i := by
  classical
  induction hn : Nat.card (ConnectedComponents ↥
      ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}))
      using Nat.strong_induction_on generalizing S Q₀ O₀ B₀ with
  | h m ih =>
    by_cases hempty :
        ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}) = ∅
    · exact ⟨S,sS,hdis,hSR,subset_union_left,hempty,
        O₀,W₀,B₀,sB₀,(fun i => ⟨hO₀ i,aYm i⟩),a2c,aEU,aKi,aQz,
        a7a ▸ hQ₀,a7a ▸ aVX,a7a ▸ hno,a3r,a7b,a7a ▸ aJg⟩
    · obtain ⟨S1,sS1,eWS,iNL,aaCj,aaCk,aaCl,hlt,f6x,
        O1,W1,B1,sB1,hO1,mGo,hW1,mGp,mGq,mGr,mGs,mGt,
        mGu,mGv,mGw⟩ :=
        aaCm O₀ S sS hdis W₀ a7a hQ₀ aVX
          hO₀ aYm a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg hno
          hR he hSR K g hf hg hgi hreal Q hQ J hJ hJQ bze hJR H t
          hpres lU mD (Set.nonempty_iff_ne_empty.mpr hempty)
      obtain ⟨S2,sS2,mGy,mGz,aaCn,mGA,mGB⟩ :=
        ih (Nat.card (ConnectedComponents ↥
          ((Q '' ((⋃ i, S1 i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t})))
          (by omega)
          (S := S1) (sS := sS1) (hdis := eWS) (hSR := iNL)
          (Q₀ := R \ ⋃ i, O1 i) (O₀ := O1) (W₀ := W1)
          (a7a := rfl) (hQ₀ := mGr) (aVX := mGs)
          (hO₀ := fun i => (hO1 i).1) (aYm := fun i => (hO1 i).2)
          (a2c := mGo) (aEU := hW1) (aKi := mGp) (aQz := mGq)
          (B₀ := B1) (sB₀ := sB1) (a3r := mGu) (a7b := mGv)
          (aJg := mGw) (hno := mGt)
          (hpres := aaCk) (lU := aaCl.trans lU) (mD := f6x) rfl
      refine ⟨S2,sS2,mGy,mGz,?_,mGA,mGB⟩
      intro x hx
      rcases aaCn hx with hx | hx
      · exact aaCj hx
      · exact Or.inr hx
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem aaHv
    {X : Type*} {J K B : Set P2} {f g : P2 → X}
    (hJ : Convex ℝ J)
    (C : aIt J K f g B)
    (D : aIt K J g f (frontier J))
    (apy : ∀ x ∈ J, ∀ y ∈ K, f x = g y →
      (x ∈ frontier J ↔ y ∈ B))
    (adX : ∃ i, ∃ (n : ℕ)
      (P : Polygon P2 (n+3)), Function.Injective P ∧ P.vH ∧
      P.boundary ℝ = C.pieces i ∧ closure P.inside ⊆ interior K \ B) :
    ∃ i j, ∃ (n m : ℕ) (P : Polygon P2 (n+3)) (Q : Polygon P2 (m+3)),
      Function.Injective P ∧ P.vH ∧
      Function.Injective Q ∧ Q.vH ∧
      P.boundary ℝ = C.pieces i ∧ Q.boundary ℝ = D.pieces j ∧
      c8 P2 (closure P.inside) (P.boundary ℝ) ∧
      c8 P2 (closure Q.inside) (Q.boundary ℝ) ∧
      closure P.inside ⊆ interior K \ B ∧
      closure Q.inside ⊆ interior J ∧
      g '' P.boundary ℝ = f '' Q.boundary ℝ ∧
      closure P.inside ∩ (K ∩ g ⁻¹' (f '' J)) = P.boundary ℝ ∧
      Disjoint P.inside (K ∩ g ⁻¹' (f '' J)) := by
  classical
  let := C.dtC
  let := D.dtC
  have aBf (i) : C.pieces i ⊆ K := fun x hx =>
    (C.bcY.subset (C.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩))).1
  have aBz (i) : D.pieces i ⊆ J := fun x hx =>
    (D.bcY.subset (D.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩))).1
  have btb : (⋃ i, C.pieces i) = K ∩ g ⁻¹' (f '' J) :=
    C.cover.symm.trans C.bcY
  obtain ⟨i,n,P,hPi,hP,hPb,csv,b5o,c30,bWL⟩ :=
    qTD C.pieces C.disjoint
      (Rim := B) (U := interior K \ B)
      (disjoint_left.mpr fun _ hx hy => hy.2 hx) C.models adX
  have hclosed : Disjoint (C.pieces i) B := by
    apply disjoint_left.mpr
    intro x hx hxr
    exact (b5o (csv.1 (hPb.symm.subset hx))).2 hxr
  obtain ⟨c,hc⟩ := C.gR5 D
  let j := c.symm i
  have aar : f '' D.pieces j = g '' P.boundary ℝ := by
    rw [hc,hPb]
    simp only [j,c.apply_symm_apply]
  have cEd : Disjoint (D.pieces j) (frontier J) := by
    apply disjoint_left.mpr
    intro x hx hxr
    obtain ⟨y,hy,hyx⟩ := aar.subset ⟨x,hx,rfl⟩
    have hyC := hPb.subset hy
    exact disjoint_left.mp hclosed hyC
      ((apy x (aBz j hx) y (aBf i hyC) hyx.symm).mp hxr)
  have mKF : ∃ (m : ℕ) (Q : Polygon P2 (m+3)),
      Function.Injective Q ∧ Q.vH ∧ Q.boundary ℝ = D.pieces j := by
    rcases D.models j with hj | ⟨m,Q,hQi,hQ,hQb,_⟩
    · obtain ⟨u,v,_,huv⟩ := hj.brT
      have hu := huv.symm.subset (show u ∈ ({u,v} : Set P2) from Or.inl rfl)
      exact (disjoint_left.mp cEd hu.1 hu.2).elim
    · exact ⟨m,Q,hQi,hQ,hQb⟩
  obtain ⟨m,Q,hQi,hQ,hQb⟩ := mKF
  have f2M : Q.boundary ℝ ⊆ interior J := by
    intro x hx
    have hxj := hQb.subset hx
    exact (mem_interior_iff_notMem_frontier (aBz j hxj)).mpr
      (fun ke9 => disjoint_left.mp cEd hxj ke9)
  have cVt : closure Q.inside ⊆ interior J :=
    Q.c4B hQ hQi hJ.interior (by
      rintro _ ⟨v,rfl⟩
      exact f2M (mem_iUnion.mpr ⟨v,left_mem_affineSegment ℝ _ _⟩))
  refine ⟨i,j,n,m,P,Q,hPi,hP,hQi,hQ,hPb,hQb,csv,
    Q.aK1 hQ hQi,b5o,cVt,?_,
    btb ▸ c30,btb ▸ bWL⟩
  rw [hQb]
  exact aar.symm
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaGl
    {A B Q : Set P2} {c : P2 → P2}
    (hA : c8 P2 A Q) (hB : IsClosed B)
    (hc : fF c source) (hci : InjOn c source)
    (dtA : c '' source ⊆ A ∪ B) (hinter : A ∩ B = c '' arm 0)
    (hcenter : c '' arm 0 ⊆ Q) :
    ∃ s : Bool,
      (c ∘ bDY s) '' aow true ⊆ A ∧
      (c ∘ bDY s) '' aow false ⊆ B := by
  rcases aaFo hA hB c hc hci dtA hinter hcenter with h | h
  · refine ⟨false,?_,?_⟩
    · rw [image_comp,ftO]
      exact h.1
    · rw [image_comp,ftO]
      exact h.2
  · refine ⟨true,?_,?_⟩
    · rw [image_comp,ftO]
      exact h.2
    · rw [image_comp,ftO]
      exact h.1
theorem aaGm
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R O : Set X}
    {S T C D D₀ B₀ D₁ B₁ U₀ V₀ U₁ : Set P2} {f₀ f₁ : P2 → X}
    (I : af0 e R O S T C D f₀ f₁)
    (hD₀ : c8 P2 D₀ (U₀ ∪ C))
    (hB₀ : c8 P2 B₀ (C ∪ V₀))
    (hD₁ : c8 P2 D₁ (U₁ ∪ D))
    (hB₁ : IsClosed B₁)
    (a5N : S ⊆ D₀ ∪ B₀) (a8F : T ⊆ D₁ ∪ B₁)
    (cLX : D₀ ∩ B₀ = C) (c4M : D₁ ∩ B₁ = D) :
    ∃ (c₀ c₁ : P2 → P2) (τ : C3 → X),
      fF c₀ source ∧ fF c₁ source ∧
      IsEmbedding (fun p : source ↦ c₀ p) ∧ IsEmbedding (fun p : source ↦ c₁ p) ∧
      MapsTo c₀ source S ∧ MapsTo c₁ source T ∧
      c₀ '' source = I.first '' source ∧ c₁ '' source = I.second '' source ∧
      c₀ '' arm 0 = C ∧ c₁ '' arm 0 = D ∧
      c₀ '' aow true ⊆ D₀ ∧ c₀ '' aow false ⊆ B₀ ∧
      c₁ '' aow true ⊆ D₁ ∧ c₁ '' aow false ⊆ B₁ ∧
      e5 e τ iG ∧ IsEmbedding (fun z : iG ↦ τ z) ∧
      MapsTo τ iG R ∧ MapsTo τ iG O ∧ τ '' iG = I.map '' iG ∧
      (∀ p ∈ source, f₀ (c₀ p) = τ ((p.2, -p.2), p.1)) ∧
      (∀ p ∈ source, f₁ (c₁ p) = τ ((p.2, p.2), p.1)) ∧
      (∀ z ∈ iG, τ z ∈ f₀ '' S ↔ z.1.2 = -z.1.1) ∧
      (∀ z ∈ iG, τ z ∈ f₁ '' T ↔ z.1.2 = z.1.1) ∧
      (∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) := by
  have hfi : InjOn I.first source := fun x hx y hy h ↦
    congrArg Subtype.val (I.dgz.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hsi : InjOn I.second source := fun x hx y hy h ↦
    congrArg Subtype.val (I.dgA.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  obtain ⟨s₀, mJq, mJr⟩ := mJs hD₀ hB₀ I.cVp hfi
    (I.ciU.image_subset.trans a5N) (cLX.trans I.b3j.symm)
    (I.b3j.subset.trans subset_union_right) (I.b3j.subset.trans subset_union_left)
  obtain ⟨s₁, mJt, mJu⟩ := aaGl hD₁ hB₁ I.cVq hsi
    (I.cEi.image_subset.trans a8F) (c4M.trans I.ciV.symm)
    (I.ciV.subset.trans subset_union_right)
  let c₀ := I.first ∘ bDY s₀
  let c₁ := I.second ∘ bDY s₁
  let τ := I.map ∘ aBL s₀ (!s₁)
  have hc₀ : c₀ '' source = I.first '' source := by
    rw [image_comp, keE]
  have hc₁ : c₁ '' source = I.second '' source := by
    rw [image_comp, keE]
  refine ⟨c₀, c₁, τ, keF I.cVp s₀,
    keF I.cVq s₁,
    keG I.dgz s₀,
    keG I.dgA s₁,
    (fun p hp ↦ I.ciU ((dIg s₀ p).mpr hp)),
    (fun p hp ↦ I.cEi ((dIg s₁ p).mpr hp)),
    hc₀, hc₁, ?_, ?_, mJq, mJr, mJt, mJu,
    iOQ e I.pl s₀ (!s₁),
    qSX I.map I.embedding s₀ (!s₁),
    (fun z hz ↦ I.cwC ((brR s₀ (!s₁) z).mpr hz)),
    (fun z hz ↦ I.dX4 ((brR s₀ (!s₁) z).mpr hz)),
    iOR I.map s₀ (!s₁), ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, keH, I.b3j]
  · rw [image_comp, keH, I.ciV]
  · intro p hp
    dsimp only [c₀, τ, Function.comp_apply]
    rw [(keI s₀ s₁ p).1]
    exact I.cwD _ ((dIg s₀ p).mpr hp)
  · intro p hp
    dsimp only [c₁, τ, Function.comp_apply]
    rw [(keI s₀ s₁ p).2]
    exact I.cEj _ ((dIg s₁ p).mpr hp)
  · intro z hz
    exact (I.cVr _ ((brR s₀ (!s₁) z).mpr hz)).trans
      (keJ s₀ s₁ z).1
  · intro z hz
    exact (I.cVs _ ((brR s₀ (!s₁) z).mpr hz)).trans
      (keJ s₀ s₁ z).2
  · intro z hz
    change I.map (aBL s₀ (!s₁) z) ∈ frontier R ↔ _
    simpa only [eCg] using
      I.brS _ ((brR s₀ (!s₁) z).mpr hz)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "Rect" => Set.prod I J
local notation "Minus" => Set.prod (Set.prod (Icc (-1 : ℝ) 0) I) J
local notation "Plus" => Set.prod (Set.prod J I) J
local notation "Base" => Set.prod (Set.prod ({0} : Set ℝ) I) J
theorem aiV.aaG2
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S W O K B : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hWS : frontier W = S)
    {j : V2 → lY ι κ L} {s : Finset (D ∪ K : Set (lY ι κ L))}
    (P : c4N e D W O j K s) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (_hBF : B ∩ frontier E = j '' Disk)
      {u : C3 → X} (_hu : e5 e u Minus) (_hui : InjOn u Minus)
      (_huMap : MapsTo u Minus ((E ∩ W) ∩ interior R))
      (_huF : ∀ z ∈ Minus,u z ∈ frontier E ↔ z.1.1 = 0)
      (_huS : ∀ z ∈ Minus,u z ∈ S ↔ z.2 = 0)
      (_huB : ∀ z ∈ Minus,u z ∈ B ↔ z.1.2 ≤ 0),
    ∃ v : C3 → X,
      e5 e v Plus ∧ InjOn v Plus ∧
      MapsTo v Plus ((D ∩ W) ∩ interior R) ∧ EqOn u v Base ∧
      (∀ z ∈ Plus,v z ∈ E ↔ z.1.1 = 0) ∧
      (∀ z ∈ Plus,v z ∈ frontier E ↔ z.1.1 = 0) ∧
      (∀ z ∈ Plus,v z ∈ S ↔ z.2 = 0) ∧
      ∀ z ∈ Plus,v z ∈ P.map '' (Disk ×ˢ J) ↔ z.1.2 ≤ 0 := by
  intro X R E hBF u hu hui e1r huF huS huB
  let A : P2 →L[ℝ] C3 :=
    ((0 : P2 →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have a53 (z : P2) : A z = ((0,z.1),z.2) := rfl
  have bcg : MapsTo A Rect Minus := by
    intro z hz
    exact ⟨⟨by norm_num [a53],hz.1⟩,hz.2⟩
  have hAf : fF A Rect := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨T,hT,hTs,_⟩,_⟩,_⟩ :=
      (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
        (aa2 (by norm_num : (0 : ℝ) < 1))
    exact ⟨T,hT,hTs,T.wY A.toContinuousAffineMap⟩
  let a := u ∘ A
  have ha : e5 e a Rect := by
    obtain ⟨T,hT,hTs,hTf⟩ := hAf
    rw [←hTs]
    exact hu.afH T hT ⟨T,hT,rfl,hTf⟩
      (fun z hz => bcg (hTs.subset hz))
  have hai : InjOn a Rect := by
    intro z hz w hw heq
    have h := hui (bcg hz) (bcg hw) heq
    exact Prod.ext (congrArg (fun z : C3 => z.1.2) h) (congrArg (fun z : C3 => z.2) h)
  have haF (z) (hz : z ∈ Rect) : a z ∈ frontier E := (huF (A z) (bcg hz)).mpr rfl
  have haDW : MapsTo a Rect (frontier D ∩ W) := by
    intro z hz
    exact ⟨(b.eCh he hdim hi (e1r (bcg hz)).2).mp
      (haF z hz),(e1r (bcg hz)).1.2⟩
  have haW (z) (hz : z ∈ Rect) : a z ∈ frontier W ↔ z.2 = 0 := by
    rw [hWS]
    exact huS (A z) (bcg hz)
  have f7e (z) (hz : z ∈ Rect) : a z ∈ j '' Disk ↔ z.1 ≤ 0 := by
    rw [←hBF]
    exact (and_iff_left (haF z hz)).trans (huB (A z) (bcg hz))
  have haR : a '' Rect ⊆ interior R := by
    rintro _ ⟨z,hz,rfl⟩
    exact (e1r (bcg hz)).2
  obtain ⟨_,v,_,_,_,hv,hvi,iOU,hv0,hvD,hvS,df4⟩ :=
    P.aaG4 ha hai haDW haW f7e isOpen_interior haR
  have hvR (z) (hz : z ∈ Plus) : v z ∈ interior R := (iOU hz).2.1
  have hvF (z) (hz : z ∈ Plus) : v z ∈ frontier E ↔ z.1.1 = 0 :=
    (b.eCh he hdim hi (hvR z hz)).trans (hvD z hz)
  have hout : E ⊆ (interior D)ᶜ := closure_minimal
    (fun _ hy hz => hy.2 (interior_subset hz)) isOpen_interior.isClosed_compl
  refine ⟨v,hv,hvi,fun z hz => ⟨(iOU hz).1,hvR z hz⟩,?_,?_,hvF,?_,df4⟩
  · intro z hz
    have h := hv0 (z.1.2,z.2) ⟨hz.1.2,hz.2⟩
    have heq : z = ((0,z.1.2),z.2) := Prod.ext (Prod.ext hz.1.1 rfl) rfl
    rw [heq]
    exact h.symm
  · intro z hz
    constructor
    · intro hzE
      exact (hvD z hz).mp ⟨subset_closure (iOU hz).1.1,hout hzE⟩
    · intro hz0
      exact isClosed_closure.frontier_subset ((hvF z hz).mpr hz0)
  · intro z hz
    simpa only [hWS] using hvS z hz
theorem aiV.aaG5
    {ι κ α V : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S W O K B Q T : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (sS : oG e S) (hW : j3 e W) (hWS : frontier W = S)
    (bQ : adW e Q T)
    {j : V2 → lY ι κ L} {s : Finset (D ∪ K : Set (lY ι κ L))}
    (P : c4N e D W O j K s) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (_hQ : Q = B ∪ P.map '' (Disk ×ˢ J)) (_hBE : B ⊆ E ∩ W)
      (_hCapE : P.map '' (Disk ×ˢ J) ∩ E = j '' Disk)
      (_hBF : B ∩ frontier E = j '' Disk)
      {d q : Set V} (_hd : c8 P2 d q)
      (p : V → X) (_hp : e5 e p d) (_hpi : InjOn p d)
      (_hcontact : Q ∩ S = p '' d) (_hdT : p '' d ⊆ T)
      (_hSout : (S \ p '' d).Nonempty) (_hTout : (T \ p '' d).Nonempty)
      {u : C3 → X} (_hu : e5 e u Minus) (_hui : InjOn u Minus)
      (_huMap : MapsTo u Minus ((E ∩ W) ∩ interior R))
      (_huF : ∀ z ∈ Minus,u z ∈ frontier E ↔ z.1.1 = 0)
      (_huS : ∀ z ∈ Minus,u z ∈ S ↔ z.2 = 0)
      (_huB : ∀ z ∈ Minus,u z ∈ B ↔ z.1.2 ≤ 0)
      (_hcross : ∀ x ∈ S ∩ frontier E,∃ H : OpenPartialHomeomorph X V3,
        x ∈ H.source ∧ H x = 0 ∧
        (∀ i,(e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
        ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0),
    ∃ G : OpenPartialHomeomorph X V3,
      u 0 ∈ G.source ∧ G (u 0) = 0 ∧
      (∀ i,(e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source,y ∈ (S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)) ↔ G y 1 = 0) ∧
      ∀ y ∈ G.source,y ∈ frontier E ↔ G y 0 = 0 := by
  intro X R E hQ hBE e1g hBF d q hd p hp hpi kS hdT bYQ bpp u hu hui e1r huF huS huB mD
  obtain ⟨v,hv,hvi,iOU,huv,hvE,hvF,hvS,df4⟩ :=
    b.aaG2 he hdim hi hWS P hBF hu hui e1r huF huS huB
  have hQW : Q ⊆ W := by
    rw [hQ]
    refine union_subset (hBE.trans inter_subset_right) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (P.gSj hz).1.1.2
  have h0 : (0 : C3) ∈ Minus := by
    change (((0 : ℝ) ∈ Icc (-1) 0) ∧ ((0 : ℝ) ∈ I)) ∧ ((0 : ℝ) ∈ J)
    norm_num
  obtain ⟨H,hxH,hHx,hHe,hHS,hHF⟩ := mD (u 0)
    ⟨(huS 0 h0).mpr rfl,(huF 0 h0).mpr rfl⟩
  exact sS.aaDC bQ hW hWS hQ
    (hBE.trans inter_subset_left) hQW e1g hBF hd p hp hpi kS hdT bYQ bpp
    hu hui hv hvi (fun _ hz => (e1r hz).1.1) hvE huv
    (fun z hz => ⟨(e1r hz).1.2,huS z hz,huF z hz,huB z hz⟩)
    (fun z hz => ⟨(iOU hz).1.2,hvS z hz,hvF z hz,df4 z hz⟩)
    H hxH hHx hHe hHS hHF
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Band" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "Square" => Set.prod Band Band
local notation "Minus" => Set.prod Square (Icc (-1 : ℝ) 0)
local notation "Plus" => Set.prod Square J
theorem aiV.aaHp
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ {W S : Set X} {f : V2 → X} (_hWS : frontier W = S) (_hS : IsClosed S)
      (P : uY e (E ∩ W) f)
      (_hNfront : frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S))
      (_hPO : MapsTo P.map (Disk ×ˢ Band) (interior R))
      {O K : Set X} {j : V2 → X} {t : Finset (D ∪ K : Set X)}
      (Pc : c4N e D W O j K t)
      {Q T Patch Boundary : Set X} (_ball : adW e Q T)
      (_hQ : Q = P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2)) ∪ Pc.map '' (Disk ×ˢ J))
      (_hbase : (P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2))) ∩ frontier E = j '' Disk)
      (_hPatch : Patch ⊆ S)
      {z : V2} (_hz : z ∈ Rim) (positive : Bool)
      (_hclear : P.map (z,if positive then (1/2 : ℝ) else -1/2) ∉ S),
    ∃ G : OpenPartialHomeomorph X V3,
      P.map (z,if positive then (1/2 : ℝ) else -1/2) ∈ G.source ∧
      G (P.map (z,if positive then (1/2 : ℝ) else -1/2)) = 0 ∧ G.source ⊆ Sᶜ ∧
      (∀ i,(e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source,y ∈ (S \ (Patch \ Boundary)) ∪ (T \ (Patch \ Boundary)) ↔ G y 1 = 0) ∧
      ∀ y ∈ G.source,y ∈ frontier E ↔ G y 0 = 0 := by
  intro X R E W S f hWS hS P bDX hPO O K j t Pc Q T Patch Boundary ball hQ hbase mIU z hz positive aSe
  let B := P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2))
  let Cap := Pc.map '' (Disk ×ˢ J)
  have hBE : B ⊆ E := by
    rintro _ ⟨w,hw,rfl⟩
    exact (P.inside ⟨hw.1,by constructor <;> linarith [hw.2.1,hw.2.2]⟩).1
  have hjF : MapsTo j Disk (frontier E) := fun w hw => (hbase.symm.subset ⟨w,hw,rfl⟩).2
  have hout : E ⊆ (interior D)ᶜ := closure_minimal
    (fun _ hy h => hy.2 (interior_subset h)) isOpen_interior.isClosed_compl
  have e1g : Cap ∩ E = j '' Disk := by
    apply Subset.antisymm
    · rintro _ ⟨⟨w,hw,rfl⟩,hwE⟩
      have hzero := (Pc.keK w hw).mp
        ⟨subset_closure (Pc.gSj hw).1.1.1,hout hwE⟩
      rw [show w = (w.1,0) from Prod.ext rfl hzero,Pc.f7c _ hw.1]
      exact ⟨w.1,hw.1,rfl⟩
    · rintro _ ⟨w,hw,rfl⟩
      exact ⟨⟨(w,0),⟨hw,by norm_num⟩,Pc.f7c w hw⟩,
        isClosed_closure.frontier_subset (hjF hw)⟩
  obtain ⟨H,ε,u,_,_,_,_,hu,hui,_,hu0,ftP,huF,huB,huP⟩ :=
    P.aaGR bDX hS hz positive aSe
  let a : P2 → X := fun q => u (q,0)
  let base : P2 →ᴬ[ℝ] C3 := (ContinuousAffineMap.id ℝ P2).prod
    (ContinuousAffineMap.const ℝ P2 (0 : ℝ))
  have afyB (q : P2) : base q = (q,0) := rfl
  have cie : MapsTo base Square Minus := fun q hq =>
    show (q,0) ∈ Minus from ⟨hq,by norm_num⟩
  have hbf : fF base Square := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨M,hM,hMs,_⟩,_⟩,_⟩ :=
      (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
        (aa2 (by norm_num : (-1 : ℝ) < 1))
    exact ⟨M,hM,hMs,M.wY base⟩
  have ha : e5 e a Square := by
    obtain ⟨M,hM,hMs,hMf⟩ := hbf
    rw [←hMs]
    exact hu.afH M hM ⟨M,hM,rfl,hMf⟩
      (fun q hq => cie (hMs.subset hq))
  have hai : InjOn a Square := by
    intro q hq w hw heq
    exact congrArg Prod.fst (hui (cie hq) (cie hw) heq)
  have haR : MapsTo a Square (interior R) := by
    intro q hq
    obtain ⟨w,hw,heq⟩ := huP ⟨(q,0),cie hq,rfl⟩
    change u (q,0) ∈ interior R
    rw [←heq]
    exact hPO hw
  have haF (q : P2) (hq : q ∈ Square) : a q ∈ frontier E := (huF (q,0) (cie hq)).mpr rfl
  have haS : MapsTo a Square (frontier D ∩ W) := fun q hq =>
    ⟨(b.eCh he hdim hi (haR hq)).mp (haF q hq),
      (ftP ⟨(q,0),cie hq,rfl⟩).1.2⟩
  have haW (q : P2) (hq : q ∈ Square) : a q ∉ frontier W := by
    rw [hWS]
    exact (ftP ⟨(q,0),cie hq,rfl⟩).2
  have f7e (q : P2) (hq : q ∈ Square) : a q ∈ j '' Disk ↔ q.1 ≤ 0 := by
    rw [←hbase]
    exact (and_iff_left (haF q hq)).trans (huB (q,0) (cie hq))
  obtain ⟨δ,v,_,_,_,hv,hvi,ke5,hv0,hvD,df4⟩ :=
    Pc.aaIA ha hai haS haW f7e isOpen_interior (image_subset_iff.mpr haR)
  have hvE (q : C3) (hq : q ∈ Plus) : v q ∈ E ↔ q.2 = 0 := by
    constructor
    · intro h
      exact (hvD q hq).mp ⟨subset_closure (ke5 hq).1.1.1,hout h⟩
    · intro h
      rw [show q = (q.1,0) from Prod.ext rfl h,hv0 q.1 hq.1]
      exact isClosed_closure.frontier_subset (haF q.1 hq.1)
  have hvF (q : C3) (hq : q ∈ Plus) : v q ∈ frontier E ↔ q.2 = 0 :=
    (b.eCh he hdim hi (ke5 hq).1.2.1).trans (hvD q hq)
  have huv : EqOn u v (Square ×ˢ ({0} : Set ℝ)) := by
    intro q hq
    have hzero : q.2 = 0 := hq.2
    rw [show q = (q.1,0) from Prod.ext rfl hzero,hv0 q.1 hq.1]
  have hzero : (0 : C3) ∈ Minus := by
    change (((-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1) ∧ ((-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1)) ∧
      ((-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0)
    norm_num
  obtain ⟨G,hxG,hGx,hGS,hGe,amm,hGF⟩ := ball.aaDN
    he.compatible hQ hBE e1g hbase hS mIU hu hui hv hvi
    (fun q hq => (ftP ⟨q,hq,rfl⟩).1.1) hvE huv ((ftP ⟨0,hzero,rfl⟩).2)
    (fun q hq => ⟨huF q hq,huB q hq⟩) (fun q hq => ⟨hvF q hq,df4 q hq⟩)
  exact ⟨G,hu0 ▸ hxG,hu0 ▸ hGx,hGS,hGe,amm,hGF⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem aaDi
    {X : Type*} [Qb X] {W S Z : Set X}
    (hW : IsClosed W) (hWS : frontier W = S)
    {A U C : Set P2} {a b : P2} {f : P2 → X} {j : V2 → X}
    (hA : c8 P2 A (U ∪ C))
    (hU : c8 ℝ U {a,b}) (hUC : U ∩ C = {a,b})
    (hfi : InjOn f A) (hAS : f '' A ∩ S = f '' C) (hAW : f '' A ⊆ W)
    (hj : ContinuousOn j Disk) (hji : InjOn j Disk)
    (hjr : j '' Rim = f '' U ∪ Z) (hjS : j '' Disk ∩ S = Z) :
    j '' Disk ⊆ W ∧ j '' Disk \ S ⊆ interior W := by
  have hUA : U ⊆ A := subset_union_left.trans hA.1
  have hCA : C ⊆ A := subset_union_right.trans hA.1
  have hstd : c8 V2 Disk Rim := arl
  have ftC : Z ⊆ j '' Rim := fun x hx => hjr.symm.subset (Or.inr hx)
  let N : Set X := j '' Disk \ S
  have hinner : j '' (Disk \ Rim) ⊆ N := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨mem_image_of_mem j hz.1,?_⟩
    intro hs
    obtain ⟨w,hw,hh⟩ := ftC (hjS.subset ⟨mem_image_of_mem j hz.1,hs⟩)
    exact hz.2 (hji (sphere_subset_closedBall hw) hz.1 hh ▸ hw)
  have hdense : j '' Disk ⊆ closure (j '' (Disk \ Rim)) := by
    have hh := (show ContinuousOn j (closure (Disk \ Rim)) from hstd.closure_sdiff.symm ▸ hj).image_closure
    rwa [hstd.closure_sdiff] at hh
  have hconn : IsPreconnected N :=
    ((hstd.bnp.isPreconnected).image j (hj.mono sdiff_subset)).subset_closure
      hinner (sdiff_subset.trans hdense)
  obtain ⟨z,hz,keh⟩ := hU.sdiff_nonempty
  have hzS : f z ∉ S := by
    intro hs
    obtain ⟨w,hw,hh⟩ := hAS.subset ⟨mem_image_of_mem f (hUA hz),hs⟩
    have hwz := hfi (hCA hw) (hUA hz) hh
    exact keh (hUC.subset ⟨hz,hwz ▸ hw⟩)
  have hzN : f z ∈ N :=
    ⟨(image_mono sphere_subset_closedBall) (hjr.symm.subset (Or.inl (mem_image_of_mem f hz))),hzS⟩
  have hzW : f z ∈ W := hAW (mem_image_of_mem f (hUA hz))
  have kO : Disjoint N (frontier W) := by
    rw [hWS]
    exact disjoint_left.mpr (fun x hx hs => hx.2 hs)
  have hN : N ⊆ interior W := by
    rcases e1f hW hconn kO with hi | ho
    · exact hi
    · exact False.elim (ho hzN hzW)
  refine ⟨?_,hN⟩
  intro x hx
  by_cases hs : x ∈ S
  · exact hW.frontier_subset (hWS.symm ▸ hs)
  · exact interior_subset (hN ⟨hx,hs⟩)
theorem uY.aaDj
    {X α : Type*} [Qb X]
    {e : α → Qa X (Fin 3 → ℝ)} {E W S Z : Set X}
    {j₀ : V2 → X} (P : uY e (E ∩ W) j₀)
    (hW : IsClosed W) (hWS : frontier W = S)
    {A U C : Set P2} {a b : P2} {f : P2 → X} {j : V2 → X}
    (hcenter : P.map '' (Disk ×ˢ {(0 : ℝ)}) = f '' A)
    (hA : c8 P2 A (U ∪ C))
    (hU : c8 ℝ U {a,b}) (hUC : U ∩ C = {a,b})
    (hfi : InjOn f A) (hAS : f '' A ∩ S = f '' C)
    (hj : ContinuousOn j Disk) (hji : InjOn j Disk)
    (hjE : j '' Disk ⊆ frontier E)
    (hjr : j '' Rim = f '' U ∪ Z) (hjS : j '' Disk ∩ S = Z) :
    j '' Disk ⊆ frontier E ∩ W ∧
      j '' Disk \ S ⊆ interior W ∧
      f '' A ∪ j '' Disk ⊆ (E ∪ frontier E) ∩ W := by
  have mIO : f '' A ⊆ E ∩ W := by
    rw [←hcenter]
    rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
    have ht0 : t = 0 := ht
    subst t
    exact P.inside ⟨hz,by norm_num⟩
  obtain ⟨hjW,kei⟩ := aaDi hW hWS hA hU hUC
    hfi hAS (mIO.trans inter_subset_right) hj hji hjr hjS
  refine ⟨subset_inter hjE hjW,kei,?_⟩
  intro x hx
  rcases hx with hx | hx
  · exact ⟨Or.inl (mIO hx).1,(mIO hx).2⟩
  · exact ⟨Or.inr (hjE hx),hjW hx⟩
open wZ dO.Annuli.ccZ
local notation "Ann" => m9 8 1
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaDk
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
    (aZe : ∀ i, dO.aeD 8 1 ⊆ (Ps i).inside)
    {W₀ : Set (lY ι κ L)} (hW₀ : IsClosed W₀)
    (hW₀S : frontier W₀ = S)
    {j₀ : (Fin 2 → ℝ) → lY ι κ L}
    (Q : uY e (closure (p7 ι κ L \ D) ∩ W₀) j₀)
    (hcenter : Q.map '' (closedBall 0 1 ×ˢ {(0 : ℝ)}) = f '' A) :
    let E := closure (p7 ι κ L \ D)
    ∃ V W : Set P2, c8 ℝ V {c,d} ∧ c8 ℝ W {c,d} ∧
      V ∪ W = P.boundary ℝ ∧ V ∩ W = {c,d} ∧
      ∃ Z : Set P2, (Z = V ∨ Z = W) ∧
      ∃ j : (Fin 2 → ℝ) → lY ι κ L,
        e5 e j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
        j '' closedBall 0 1 ⊆ frontier E ∧
        j '' sphere 0 1 = f '' U ∪ p '' Z ∧
        j '' closedBall 0 1 ∩ S = p '' Z ∧
        f '' A ∩ j '' closedBall 0 1 = f '' U ∧
        ∃ g : P2 → lY ι κ L,
          e5 e g whole ∧ InjOn g whole ∧
          g '' whole = f '' A ∪ j '' closedBall 0 1 ∧
          g '' frontier whole = f '' C ∪ p '' Z ∧
          g '' whole ⊆ E ∧ g '' whole ∩ S = g '' frontier whole ∧
          g '' whole ∩ frontier E = j '' closedBall 0 1 ∧
          j '' closedBall 0 1 ⊆ frontier E ∩ W₀ ∧
          j '' closedBall 0 1 \ S ⊆ interior W₀ ∧
          g '' whole ⊆ E ∩ W₀ := by
  intro E
  have hAE : f '' A ⊆ E := by
    rw [←hcenter]
    rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
    have ht0 : t = 0 := ht
    subst t
    exact (Q.inside ⟨hz,by norm_num⟩).1
  obtain ⟨V,W,hV,hW,hVW,e1d,Z,ftD,j,hj,hji,hjF,hjr,hjS,hAj,
      g,hg,hgi,ax9,dtx,hgE,hgS,hgF⟩ :=
    b.aaDm he hdim hi p hp hpi cW kL hint
      rP P hP hPi ahb beB s hA hU hC hUC hu hf hfi hS hF hPS
      hc hd hcd h0 h1 hinter hSR m ns Ps k hPk axW hPs hdisjoint
      hstrict aZe hAE
  obtain ⟨hjW,kei,hunion⟩ := Q.aaDj hW₀ hW₀S
    hcenter hA hU hUC hfi hS hj.continuousOn hji hjF hjr hjS
  refine ⟨V,W,hV,hW,hVW,e1d,Z,ftD,j,hj,hji,hjF,hjr,hjS,hAj,
    g,hg,hgi,ax9,dtx,hgE,hgS,hgF,hjW,kei,?_⟩
  exact subset_inter hgE (ax9.subset.trans (hunion.trans inter_subset_right))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qNz
    {E α : Type*} [Qb E] [T2Space E]
    {W D T : Set E} (hDW : D ⊆ W)
    (atlas : α → Qa W V3)
    (hI : alo atlas ((Subtype.val : W → E) ⁻¹' D))
    (hD : Qc ((Subtype.val : W → E) ⁻¹' D))
    {x : E} (hx : x ∈ D) (hT : connectedComponentIn D x = T) :
    alo atlas ((Subtype.val : W → E) ⁻¹' T) := by
  let xW : W := ⟨x,hDW hx⟩
  have hcc : connectedComponentIn ((Subtype.val : W → E) ⁻¹' D) xW =
      (Subtype.val : W → E) ⁻¹' connectedComponentIn D x := by
    apply Subset.antisymm
    · intro y hy
      have h := continuous_subtype_val.continuousOn.image_connectedComponentIn_subset
        (show xW ∈ (Subtype.val : W → E) ⁻¹' D from hx)
      have him : (Subtype.val : W → E) '' ((Subtype.val : W → E) ⁻¹' D) = D :=
        image_preimage_eq_of_subset (by simpa only [Subtype.range_val] using hDW)
      rw [him] at h
      exact h (mem_image_of_mem Subtype.val hy)
    · have hpre : IsPreconnected ((Subtype.val : W → E) ⁻¹' connectedComponentIn D x) := by
        apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        rw [image_preimage_eq_of_subset (by
          simpa only [Subtype.range_val] using (connectedComponentIn_subset D x).trans hDW)]
        exact isPreconnected_connectedComponentIn
      exact hpre.subset_connectedComponentIn (mem_connectedComponentIn hx)
        (preimage_mono (connectedComponentIn_subset D x))
  have h := hI.connectedComponentIn hD (show xW ∈ (Subtype.val : W → E) ⁻¹' D from hx)
  rwa [hcc,hT] at h
theorem qNy
    {X E κ : Type*} [Qb X] [T2Space X]
    [Qe E] [Qk ℝ E] [FiniteDimensional ℝ E] [Finite κ]
    {P A : Set X} (hP : Qc P) (hAP : A ⊆ P)
    {x : X} (hx : x ∈ A) (xO : connectedComponentIn P x = A)
    (S : κ → Set X) (hSP : ∀ i, S i ⊆ P)
    (t : Finset κ) (aeG : ∀ i, (S i ∩ A).Nonempty ↔ i ∈ t)
    (f : X → E) (hf : Continuous f) (hfi : InjOn f P)
    (C : κ → Set E) (hC : ∀ i, c8 V3 (C i) (f '' S i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (kS : ∀ i, (f '' P) ∩ C i = f '' S i) :
    connectedComponentIn (f '' P ∪ ⋃ i, C i) (f x) = f '' A ∪ ⋃ i : t, C i := by
  classical
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let H : P ≃ₜ f '' P := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f P hfi) (hf.comp continuous_subtype_val |>.subtype_mk _)
  have hcc : connectedComponentIn (f '' P) (f x) = f '' A := by
    rw [←H.gRY (fun _ => rfl) subset_rfl (hAP hx),xO]
  rw [aaBz C (fun i => f '' S i)
    (hP.image hf).isClosed hC hdis kS (mem_image_of_mem f (hAP hx)),hcc]
  have nZ (i : κ) : ((f '' S i) ∩ (f '' A)).Nonempty ↔ i ∈ t := by
    rw [←aeG]
    constructor
    · rintro ⟨z,⟨a,ha,haz⟩,⟨b,hb,hbz⟩⟩
      have hab := hfi (hSP i ha) (hAP hb) (haz.trans hbz.symm)
      exact ⟨a,ha,hab.symm ▸ hb⟩
    · rintro ⟨z,hzS,hzA⟩
      exact ⟨f z,mem_image_of_mem f hzS,mem_image_of_mem f hzA⟩
  congr 1
  ext z
  constructor
  · rintro hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨⟨i,(nZ i).mp hi⟩,hzi⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion₂.mpr ⟨i,(nZ i).mpr i.property,hi⟩
theorem aaBA
    {X E κ : Type*} [Qb X] [T2Space X]
    [Qe E] [Qk ℝ E] [FiniteDimensional ℝ E] [Finite κ]
    {R P A : Set X} (hA : Qc A) (hAP : A ⊆ P)
    (Q S : κ → Set X) (hQ : ∀ i, aPk V3 (Q i) (S i))
    (bYP : Pairwise fun i j => Disjoint (Q i) (Q j))
    (f6W : ∀ i, A ∩ Q i = S i) (hcover : A ∪ ⋃ i, Q i = R)
    (f : X → E) (hf : Continuous f) (hfi : InjOn f P)
    (C : κ → Set E) (hC : ∀ i, c8 V3 (C i) (f '' S i))
    (dG0 : Pairwise fun i j => Disjoint (C i) (C j))
    (f3Q : ∀ i, (f '' P) ∩ C i = f '' S i) :
    ∃ G : R ≃ₜ (f '' A ∪ ⋃ i, C i : Set E),
      (∀ (x : X) (hx : x ∈ A),
        (G ⟨x,hcover.subset (Or.inl hx)⟩ : E) = f x) ∧
      (∀ (x : X) (hx : x ∈ A),
        (G.symm ⟨f x,Or.inl (mem_image_of_mem f hx)⟩ : X) = x) ∧
      ∀ i (x : R), (x : X) ∈ Q i ↔ (G x : E) ∈ C i := by
  classical
  have hSA (i : κ) : S i ⊆ A := (f6W i).symm.subset.trans inter_subset_left
  have kS (i : κ) : (f '' A) ∩ C i = f '' S i := by
    apply Subset.antisymm
    · exact (inter_subset_inter_left _ (image_mono hAP)).trans (f3Q i).subset
    · exact subset_inter (image_mono (hSA i)) ((f3Q i).symm.subset.trans inter_subset_right)
  have aaBB (i : κ) : aPk V3 (C i) (f '' S i) := by
    obtain ⟨HB,_,hHB⟩ := (hC i).aXz (ContinuousLinearEquiv.refl ℝ V3)
    exact ⟨(hC i).1,HB,by simpa only [frontier_closedBall _ one_ne_zero] using hHB⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let H : A ≃ₜ f '' A := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f A (hfi.mono hAP))
    (hf.comp continuous_subtype_val |>.subtype_mk _)
  have hmark (i : κ) (x : A) : (x : X) ∈ S i ↔ (H x : E) ∈ f '' S i := by
    change (x : X) ∈ S i ↔ f x ∈ f '' S i
    constructor
    · exact mem_image_of_mem f
    · rintro ⟨y,hy,heq⟩
      exact hfi (hAP (hSA i hy)) (hAP x.property) heq ▸ hy
  obtain ⟨G₀,hG₀,_,hGQ⟩ := aaBC Q S C
    (fun i => f '' S i) hA.isClosed (hA.image hf).isClosed
    hQ aaBB bYP dG0 f6W kS H hmark
  let G : R ≃ₜ (f '' A ∪ ⋃ i, C i : Set E) := (Homeomorph.setCongr hcover.symm).trans G₀
  have hG (x : X) (hx : x ∈ A) : (G ⟨x,hcover.subset (Or.inl hx)⟩ : E) = f x :=
    hG₀ ⟨x,hx⟩
  refine ⟨G,hG,?_,fun i x => hGQ i ((Homeomorph.setCongr hcover.symm) x)⟩
  intro x hx
  have heq : G ⟨x,hcover.subset (Or.inl hx)⟩ =
      ⟨f x,Or.inl (mem_image_of_mem f hx)⟩ := Subtype.ext (hG x hx)
  exact congrArg Subtype.val (G.injective ((G.apply_symm_apply _).trans heq.symm))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aavq
    {E X ι κ : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [MetricSpace X] [Finite κ]
    {e : ι → Qa X V3} {R Q₀ Z : Set X} {f : X → E}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hKR : g '' K.space ⊆ R) (hR : Qc R) (aZc : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (f6f : frontier R ⊆ Z)
    (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    (hf : ∀ a, k7 (f ∘ (e a).symm) (e a).target)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (O₀ : κ → Set X) (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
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
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (aar : Q.symm '' G.space = (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)))
    (hSZ : Disjoint (⋃ i, S i) Z) (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : Qa V3 P3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧ k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (k9 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a) :
    ∃ (S' : κ → Set X) (H : SimplicialComplex ℝ V3)
      (_sS' : ∀ i, oG e (S' i)),
      (Pairwise fun i j => Disjoint (S' i) (S' j)) ∧
      Disjoint (⋃ i, S' i) Z ∧ (∀ i, S' i ⊆ interior R) ∧
      (∀ i a, a ∈ K.faces → a.card = 2 → apP e (S' i) K g a) ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        (⋃ i, S' i) ∩ (g '' convexHull ℝ (a : Set E)) ⊆
          (⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))) ∧
      H ≤ G ∧ H.faces.Finite ∧
      H.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target ∧
      (∀ a ∈ H.faces, a.card ≤ 2) ∧
      Q.symm '' H.space = (⋃ i, S' i) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ v : H.vertices, (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (H.lJ.pZ.neighborSet v).ncard = 2) ∧
      (∀ v : H.vertices, (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (H.lJ.pZ.neighborSet v).ncard = 1) ∧
      (H.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite ∧
      (∀ C : H.lJ.pZ.ConnectedComponent,
        (C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
          intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Nonempty) ∧
      (∀ w ∈ H.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ V : Set V3, IsOpen V → w ∈ V →
          ∃ B : Qa V3 P3,
            w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
            k7 B B.source ∧ k7 B.symm B.target ∧
            (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S' i ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0) ∧
      (∀ a ∈ K.faces, a.card = 3 → a ≠ s →
        ∀ (Q' : Qa X V3) (A' : E →ᴬ[ℝ] V3),
          (b7G Q' (⋃ j, S j) g a A' →
            b7G Q' (⋃ j, S' j) g a A') ∧
          (a4S Q' (⋃ j, S j) g a A' →
            a4S Q' (⋃ j, S' j) g a A')) ∧
      ∃ (O' : κ → Set X) (W' : ∀ i, (S' i × unitInterval) ≃ₜ closure (O' i))
        (B' : κ × Bool → Set X) (_sB' : ∀ i, oG e (B' i)),
        (∀ i, IsOpen (O' i) ∧ closure (O' i) ⊆ interior R) ∧
        (Pairwise fun i j => Disjoint (closure (O' i)) (closure (O' j))) ∧
        (∀ i z, (W' i z : X) ∈ O' i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ i z, (W' i z : X) ∈ S' i ↔ (z.2 : ℝ) = 1/2) ∧
        (∀ i, S' i ⊆ closure (O' i)) ∧
        Qc (R \ ⋃ i, O' i) ∧ j3 e (R \ ⋃ i, O' i) ∧
        ank e f (R \ ⋃ i, O' i) ∧
        (Pairwise fun i j => Disjoint (B' i) (B' j)) ∧
        (∀ i, B' i ⊆ closure (O' i.1)) ∧
        frontier (R \ ⋃ i, O' i) = frontier R ∪ ⋃ i, B' i := by
  classical
  induction hn : G.faces.ncard using Nat.strong_induction_on generalizing S G Q₀ O₀ B₀ with
  | h m ih =>
    by_cases agL : ∃ C : G.lJ.pZ.ConnectedComponent,
        C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
          intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = ∅
    · obtain ⟨S1,H,sS1,eWS,mGi,iNL,mGj,aavr,hHG,hH,hlt,hHT,mGk,mGl,
        e0S,kdj,mGm,f6x,qPs,O1,W1,B1,sB1,hO1,mGo,hW1,mGp,mGq,
        mGr,mGs,mGt,mGu,mGv,mGw⟩ :=
        aasH S sS hdis K N hK hNK g hg hgi
          hKR hR aZc hSR f6f hZ hmark hf hreal O₀ W₀ a7a hQ₀ aVX hO₀ aYm
          a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg hno hs hs3 Q A hmap hA
          G hG hGT aar hSZ hdim hfinite hinterior ayC he hcover hQ
          bbo k9 agL
      obtain ⟨S2,H2,sS2,mGy,hSZ2,mGz,aavt,aavu,hH2H,hH2,hH2T,dgn,aavx,
        gRv,aavy,aavz,mGA,kdk,qPt,mGB⟩ :=
        ih H.faces.ncard (by omega)
          (S := S1) (sS := sS1) (hdis := eWS) (hSR := iNL)
          (Q₀ := R \ ⋃ i, O1 i) (O₀ := O1) (W₀ := W1)
          (a7a := rfl) (hQ₀ := mGr) (aVX := mGs)
          (hO₀ := fun i => (hO1 i).1) (aYm := fun i => (hO1 i).2)
          (a2c := mGo) (aEU := hW1) (aKi := mGp) (aQz := mGq)
          (B₀ := B1) (sB₀ := sB1) (a3r := mGu) (a7b := mGv)
          (aJg := mGw) (hno := mGt)
          (G := H) (hG := hH) (hGT := hHT) (aar := mGl) (hSZ := mGi)
          (hdim := mGk) (hfinite := mGm) (hinterior := e0S) (ayC := kdj)
          (bbo := f6x) (k9 := mGj) rfl
      refine ⟨S2,H2,sS2,mGy,hSZ2,mGz,aavt,
        fun a ha hac hane => (aavu a ha hac hane).trans (aavr a ha hac hane),
        hH2H.trans hHG,hH2,hH2T,dgn,aavx,gRv,aavy,aavz,mGA,kdk,?_,mGB⟩
      intro a ha ha3 hane Q' A'
      exact ⟨(qPt a ha ha3 hane Q' A').1 ∘ (qPs a ha ha3 hane Q' A').1,
        (qPt a ha ha3 hane Q' A').2 ∘ (qPs a ha ha3 hane Q' A').2⟩
    · refine ⟨S,G,sS,hdis,hSZ,hSR,k9,(fun _ _ _ _ => Subset.rfl),le_rfl,
        hG,hGT,hdim,aar,hinterior,ayC,hfinite,?_,bbo,
        (fun _ _ _ _ _ _ => ⟨id,id⟩),
        O₀,W₀,B₀,sB₀,(fun i => ⟨hO₀ i,aYm i⟩),a2c,aEU,aKi,aQz,
        a7a ▸ hQ₀,a7a ▸ aVX,a7a ▸ hno,a3r,a7b,a7a ▸ aJg⟩
      intro C
      exact Set.nonempty_iff_ne_empty.mpr (fun hh => agL ⟨C,hh⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aaRC
    {E : Type u} {X ι κ : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [MetricSpace X]
    [Finite κ] [DecidableEq κ]
    {e : ι → Qa X V3} {f : X → E}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (u6 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {R Q₀ : Set X} (hR : Qc R) (aZc : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hTR : g '' convexHull ℝ (t : Set E) ⊆ R)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (O₀ : κ → Set X) (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ j, oG e (B₀ j))
    (a3r : Pairwise fun j k => Disjoint (B₀ j) (B₀ k))
    (a7b : ∀ j, B₀ j ⊆ closure (O₀ j.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ j, B₀ j)
    (hno : ank e f Q₀)
    (mo : b3m (⋃ i, S i) (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ≠ 0) :
    ∃ (S' : κ → Set X) (sS' : ∀ j, oG e (S' j))
      (O' : κ → Set X) (W' : ∀ j, (S' j × unitInterval) ≃ₜ closure (O' j))
      (B' : κ × Bool → Set X) (_sB' : ∀ j, oG e (B' j)),
      (∀ j, S' j ⊆ g '' K.space) ∧ (∀ j, S' j ⊆ interior R) ∧
      Pairwise (fun j k => Disjoint (S' j) (S' k)) ∧
      Disjoint (⋃ j, S' j) (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((⋃ j, S' j) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ j a, a ∈ K.faces → a.card = 2 → apP e (S' j) K g a) ∧
      (∀ s, a4S (Q s) (⋃ j, S' j) g s.1 (A s)) ∧
      Nat.card (Set.range S') = Nat.card κ ∧
      cEq K hK g (⋃ j, S' j) <
        cEq K hK g (⋃ j, S j) ∧
      (∀ j, IsOpen (O' j) ∧ closure (O' j) ⊆ interior R) ∧
      Pairwise (fun j k => Disjoint (closure (O' j)) (closure (O' k))) ∧
      (∀ j z, (W' j z : X) ∈ O' j ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ j z, (W' j z : X) ∈ S' j ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ j, S' j ⊆ closure (O' j)) ∧
      Qc (R \ ⋃ j, O' j) ∧ j3 e (R \ ⋃ j, O' j) ∧
      ank e f (R \ ⋃ j, O' j) ∧
      Pairwise (fun j k => Disjoint (B' j) (B' k)) ∧
      (∀ j, B' j ⊆ closure (O' j.1)) ∧
      frontier (R \ ⋃ j, O' j) = frontier R ∪ ⋃ j, B' j := by
  classical
  obtain ⟨i,new,b,hs,oD,lU,aKY,bqC,hfinite,k9,mL8,hcard,aRe,
      O,W,B,sB,a,j8,b25,e0k,hO,blM,amu,bkS,hSC,cW,avM,hBsub,
      hC,bgj,aXy,dXI,dXF,U,WU,σ,hσ,aBp,hU,c4z,hUC,cQ4,hmark,mFq,cL9⟩ :=
    hno.aaRD K hK g hg hgi Q hQ A hmap hA
      S sS hS hdis kO u6 alO arx ht ht4 hR aZc hSR hTR hf hreal
      O₀ W₀ a7a hQ₀ aVX hO₀ aYm a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg mo
  have cap : oG e (new b) := by
    simpa [bui] using ((Classical.choice hs) i)
  obtain ⟨Oc,Hc,sS',W',G,sG,hOc,hOcC,mFr,mFs,hO',aaRE,mFt,mFu,iNm,
      bpk,afyT,dm6,aaRF,dgi,e0d,cgl,bpx⟩ :=
    cL9.mFa O S W hR aZc b25
      (fun j => (hO j).1) (fun j => (hO j).2.2.2) blM amu bkS hSC sS
      B sB avM hBsub cW i a hC aXy cap WU σ hσ aBp b
      (cQ4.trans hU.isClosed.frontier_subset) hUC hmark mFq K g hf hg hgi hreal
  exact ⟨Function.update S i (new b),sS',Function.update O i Oc,W',G,sG,
    oD,lU,aKY,bqC,hfinite,k9,mL8,hcard,aRe,
    hO',aaRE,mFt,mFu,iNm,dm6,aaRF,dgi,e0d,cgl,bpx⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
universe v
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaUv
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1) :
    ∃ G : ∀ s k, Square ≃ₜ (D s).carrier k,
      (∀ s k, (G s k).f8) ∧
      (∀ s k x, (G s k x : E) ∈ (D s).arc ((D s).cap k false) ↔
        (x : ℝ × ℝ).2 = 0) ∧
      (∀ s k x, (G s k x : E) ∈ (D s).arc ((D s).cap k true) ↔
        (x : ℝ × ℝ).2 = 1) ∧
      (∀ s k b x, (G s k x : E) ∈ (D s).side k b ↔
        (x : ℝ × ℝ).1 = if b then 1 else 0) ∧
      (∀ s k b t, (G s k (ag3 b t) : E) =
        AffineMap.lineMap (G s k (ag3 b 0) : E)
          (G s k (ag3 b 1) : E) (t : ℝ)) ∧
      ∀ (ι : Type v) [Finite ι] [DecidableEq ι],
      ∀ {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4),
      let Dₜ := fun f : ax2 K t => D f.1
      ∀
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hsub : ∀ i, cut i ⊆ convexHull ℝ (t : Set E))
    (lW : ∀ i, cut i ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim i)
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E)))
    {B R : Set E} (hB : c8 V3 B R)
    (hR : R = B ∩ (intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∪ ⋃ i, cut i))
    (oL : ∀ i, (B ∩ cut i).Nonempty → cut i ⊆ R)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (Dₜ f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (Dₜ f).exceptional),
    ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ cut i₀ ⊆ R ∧ cut i₁ ⊆ R ∧
      ∃ flip : avy Dₜ B → Bool,
      ∃ H : (cut i₀ ×ˢ I : Set (E × ℝ)) ≃ₜ B, H.f8 ∧
        (∀ (x : E) (hx : x ∈ cut i₀), (H ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x) ∧
        (∀ x, (H x : E) ∈ cut i₀ ↔ (x : E × ℝ).2 = 0) ∧
        (∀ x, (H x : E) ∈ cut i₁ ↔ (x : E × ℝ).2 = 1) ∧
        (∀ z x, (H x : E) ∈ (Dₜ z.1.1).carrier z.1.2 ↔
          (x : E × ℝ).1 ∈ (Dₜ z.1.1).arc ((Dₜ z.1.1).cap z.1.2 (flip z))) ∧
        ∀ (z : avy Dₜ B) (u t : I),
          (H.symm ⟨G z.1.1.1 z.1.2 ⟨(u,afQ (flip z) t),u.property,(afQ (flip z) t).property⟩,
            z.2 (G z.1.1.1 z.1.2 _).property⟩ : E × ℝ) =
            ((G z.1.1.1 z.1.2 ⟨(u,afQ (flip z) 0),u.property,(afQ (flip z) 0).property⟩ : E),(t : ℝ)) := by
  obtain ⟨G,hG,hW,hZ,hL,kH⟩ := aaUw D
  refine ⟨G,hG,hW,hZ,hL,kH,?_⟩
  intro ι hι hdec t ht ht4
  dsimp only
  intro cut rim j8 hsub lW hdis aar B R hB hR oL hcomp l7
  exact qX6 K hK g hgi ht ht4
    (fun f => D f.1) cut rim j8 hsub lW hdis aar hB hR oL hcomp l7
    (fun z => G z.1.1.1 z.1.2) (fun z => hG _ _)
    (fun z => hW _ _) (fun z => hZ _ _) (fun z => hL _ _) (fun z => kH _ _)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem b3M.ab7i
    {ι : Type*} {e : ι → Qa X0 V3}
    {R : Set X0} {phi psi : C(H0, H0)} {a b : ℝ}
    (geometry : b3M e R phi a b)
    (kJ : wM psi = wM phi)
    (F : (ContinuousMap.id H0).HomotopyRel psi B0)
    {cut alpha beta : ℝ} (aal : cut < alpha) (hab : alpha ≤ beta)
    (aam : beta < cut + p)
    (hR : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta) :
    b3M e R psi a b := by
  refine ⟨?_, ?_⟩
  · intro side
    rw [kJ]
    exact geometry.aHW side
  · intro theta lX x
    have hinj : ∀ y : ↥(R ∩ wM psi ⁻¹' {(theta : C0)}),
        Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(R ∩ wM psi ⁻¹' {(theta : C0)}), X0)) y) := by
      rw [kJ]
      exact fun y => (geometry.groups theta lX y).1
    exact ⟨hinj x, rsZ psi F
      aal hab aam hR theta x (hinj x)⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab61
    {E ι κ : Type*} [Qb E] [Zero E]
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (hI : alo e R)
    {cut alpha beta : ℝ}
    (ha : cut < alpha) (hab : alpha ≤ beta) (hb : beta < cut + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    {K : Set E} (hK : Qc K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0)
    (hc : ContinuousOn c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, ∀ t ∈ Icc (-r) r,
      (Q0 (q5 phi (c (x, t)))).1 = g x) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0)) ∧
      ∃ (psi : C(H0, H0)) (A : Set X0), Qc A ∧ A ⊆ interior R ∧
        (∀ x ∉ A, q5 psi x = q5 phi x) ∧
        rG psi = rG phi ∧
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
        (∀ theta : C0,
          (frontier R ∩ wM psi ⁻¹' {theta}).Nonempty) ∧
        b3M e R psi a b ∧
        (∀ theta ∈ ({a, b} : Set ℝ), ∀ S : Set X0, S.Nonempty →
          S ⊆ R ∩ wM psi ⁻¹' {(theta : C0)} →
          (∀ x ∈ S, connectedComponentIn
            (R ∩ wM psi ⁻¹' {(theta : C0)}) x = S) →
          (S ∩ frontier R).Nonempty) ∧
        ∀ side : Bool, alo e (R ∩ wM psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b)) := by
  obtain ⟨a, ha', b, hb', hreg, eta, A, hA, hAR, i0F, ab62,
      jh, ⟨buz⟩, ⟨bh8⟩, ⟨nac⟩, aJO, aQt⟩ :=
    ab6V
      e d hd phi jw F0 hI.1 ha hab hb hR a2j hK hne hr c hc hi ho hzero kH g hg ad7
  have geometry : b3M e R eta a b := by
    refine ⟨aJO, ?_⟩
    intro s hs x
    refine ⟨?_, ((aQt s hs).2 x).2.1⟩
    let inclusion : C(R, X0) := ⟨Subtype.val, continuous_subtype_val⟩
    let i1g := ContinuousMap.inclusion
      (inter_subset_left : R ∩ wM eta ⁻¹' {(s : C0)} ⊆ R)
    change Function.Injective (FundamentalGroup.map (inclusion.comp i1g) x)
    rw [FundamentalGroup.map_comp]
    exact (a2j (i1g x)).comp (((aQt s hs).2 x).1)
  obtain ⟨psi, B, hB, hBR, kp2, ab63, aad, ⟨aXE⟩, auY,
      ⟨nad⟩, bt1, aqt⟩ :=
    ab64 e d hd phi eta jh bh8
      hI hA hAR i0F (by linarith [ha'.1]) (by linarith [ha'.2, hb'.1])
        (by linarith [hb'.2]) hreg geometry
  have hsupport : A ∪ B ⊆ interior R := union_subset hAR hBR
  have nT (x : X0) (hx : x ∉ A ∪ B) :
      q5 psi x = q5 phi x :=
    (kp2 x (fun h => hx (Or.inr h))).trans
      (i0F x (fun h => hx (Or.inl h)))
  have fq : ∀ theta : C0,
      (frontier R ∩ wM psi ⁻¹' {theta}).Nonempty := by
    intro theta
    obtain ⟨x, ag8, bzu⟩ := nbh
      hK hne phi c hzero g hg (fun x => ad7 x 0 (by constructor <;> linarith)) theta
    refine ⟨x, ag8, ?_⟩
    change wM psi x = theta
    rw [bnI,
      nT x (fun hx => ag8.2 (hsupport hx)), ← bnI]
    exact bzu
  refine ⟨a, ha', b, hb', hreg, psi, A ∪ B, hA.union hB, hsupport, nT,
    ab63.trans ab62, aad, ⟨buz.trans aXE⟩, auY,
    ⟨nac.trans nad⟩, fq, bt1, aqt, ?_⟩
  apply ab6Z psi hI
    (fun side => ⟨(bt1.aHW side).1, (bt1.aHW side).2.1⟩)
  intro theta lX x hx
  exact aqt theta lX
    (connectedComponentIn (R ∩ wM psi ⁻¹' {(theta : C0)}) x)
    ⟨x, mem_connectedComponentIn hx⟩ (connectedComponentIn_subset _ _)
    (fun y hy => (connectedComponentIn_eq hy).symm)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab7M
    {ι : Type*} (e : ι → Qa X0 V3)
    (aSF psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : Qc A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 aSF x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bEk e R aSF (theta : C0))
    (geometry : b3M e R psi a b)
    (hcover : ∀ theta ∈ ({a, b} : Set ℝ),
      IsCoveringMap (bnJ aSF (frontier R) theta))
    (yP : ∀ theta ∈ ({a, b} : Set ℝ), ∀ T : Set X0, T.Nonempty →
      T ⊆ R ∩ wM psi ⁻¹' {(theta : C0)} →
      (∀ x ∈ T, connectedComponentIn
        (R ∩ wM psi ⁻¹' {(theta : C0)}) x = T) →
      (T ∩ frontier R).Nonempty) :
    ∀ theta ∈ ({a, b} : Set ℝ), ∀ T : Set X0, T.Nonempty →
      T ⊆ R ∩ wM psi ⁻¹' {(theta : C0)} →
      (∀ x ∈ T, connectedComponentIn
        (R ∩ wM psi ⁻¹' {(theta : C0)}) x = T) →
      ∃ H : m9 8 1 ≃ₜ T, ∃ f : (ℝ × ℝ) → X0,
        e5 e f (m9 8 1) ∧
        (∀ z : m9 8 1, f z = (H z : X0)) ∧
        ∀ z : m9 8 1,
          depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
            (H z : X0) ∈ frontier R := by
  have hne : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp h)
  intro theta lX T bqc hT xO
  have lW := yP theta lX T bqc hT xO
  obtain ⟨x, _, hnontrivial⟩ := ab8x
    aSF psi heR.closed hAR nT theta (hcover theta lX) hT xO lW
  let : Nontrivial (FundamentalGroup T x) := hnontrivial
  let S := R ∩ wM psi ⁻¹' {(theta : C0)}
  let y : S := (ContinuousMap.inclusion hT) x
  let : IsCyclic (FundamentalGroup C0 (bnJ psi R theta y)) :=
    acr.iZV p (by norm_num) _
  let : IsCyclic (FundamentalGroup S y) := isCyclic_of_injective
    (FundamentalGroup.map (bnJ psi R theta) y)
    (geometry.groups theta lX y).2
  let : IsCyclic (FundamentalGroup T x) := isCyclic_of_injective
    (FundamentalGroup.map (ContinuousMap.inclusion hT) x)
    (FundamentalGroup.e4S hT xO x)
  rcases lX with rfl | rfl
  · exact rs9 e aSF psi heR hA hAR nT
      hne (hreg _ (Or.inl rfl)) (geometry.aHW false).1 (geometry.aHW false).2.1
      T hT xO lW x
  · exact rs9 e aSF psi heR hA hAR nT
      hne.symm (hreg _ (Or.inr rfl)) (geometry.aHW false).1
      (by simpa only [union_comm] using (geometry.aHW false).2.1)
      T hT xO lW x
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => Metric.closedBall (0 : V2) 1
local notation "Q" => Metric.sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem b3M.rrR
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {R : Set X0} {phi : C(H0, H0)} {a b alpha beta : ℝ}
    (geometry : b3M e R phi a b)
    (fO : frontier R ⊆ rG phi ⁻¹' {(alpha : C0), (beta : C0)})
    (side : Bool) :
    let N := R ∩ wM phi ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)
    ∀ x ∈ frontier N,
      rG phi x ∈ ({(alpha : C0), (beta : C0)} : Set C0) ∨
      wM phi x ∈
        ({((if side then b else a : ℝ) : C0), ((if side then a + p else b : ℝ) : C0)} : Set C0) := by
  dsimp only
  intro x hx
  rw [(geometry.aHW side).2.1] at hx
  rcases hx with hx | hx | hx
  · exact Or.inl (fO hx.2)
  · right
    have h : wM phi x = (a : C0) := hx.2
    cases side <;> simp [h]
  · right
    have h : wM phi x = (b : C0) := hx.2
    cases side <;> simp [h]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab3Q
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ),
      bVg e R phi (theta : C0))
    (geometry : cFe e R psi a b)
    (fq : (frontier R ∩ aau phi ⁻¹' {(a : C0)}).Nonempty) :
    ∀ side : Bool,
      let N := R ∩ aau psi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      ∀ x : N, Function.Injective
        (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : N ⊆ R)) x) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : TopologicalSpace.MetrizableSpace X0 :=
    (afz.trans ahg).isEmbedding.metrizableSpace
  let : MetricSpace X0 := TopologicalSpace.metrizableSpaceMetric X0
  let q := aau psi
  let face (theta : ℝ) := R ∩ q ⁻¹' {(theta : C0)}
  let lo (side : Bool) : ℝ := if side then b else a
  let up (side : Bool) : ℝ := if side then a + p else b
  let cut (side : Bool) : ℝ := if side then (a + b) / 2 else 0
  let slab (side : Bool) := R ∩ q ⁻¹' AddCircle.nV p (lo side) (up side)
  have e43 : (face a).Nonempty := by
    obtain ⟨x, hxB, hxq⟩ := fq
    have hxA : x ∉ A := fun h => hxB.2 (hAR h)
    have bvl : q x = aau phi x := by
      rw [bBy, bBy, nT x hxA]
    exact ⟨x, heR.closed.frontier_subset hxB, bvl.trans hxq⟩
  have hinj (side : Bool) (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ)) :
      ∃ hSN : face theta ⊆ slab side, ∀ x : face theta,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x) :=
    (geometry.aHW side).2.2 theta ht
  have aCa (side : Bool) (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ))
      (x : X0) (hx : x ∈ face theta ∩ frontier R) :
      ∃ (normal tangent : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : OpenPartialHomeomorph X0 V3),
        normal.contLinear w = 1 ∧ normal.contLinear v = 0 ∧ tangent.contLinear v = 1 ∧
        x ∈ G.source ∧ (∀ y ∈ G.source, y ∈ slab side ↔ 0 ≤ normal (G y)) ∧
        ∀ y ∈ G.source, y ∈ face theta ↔ normal (G y) = 0 ∧ tangent (G y) ≤ 0 := by
    obtain ⟨theta', ht', heq⟩ : ∃ theta' ∈ ({lo side, up side} : Set ℝ),
        (theta' : C0) = (theta : C0) := by
      cases side with
      | false => exact ⟨theta, ht, rfl⟩
      | true =>
        rcases ht with ht | ht
        · exact ⟨a + p, Or.inr rfl, by rw [AddCircle.coe_add_period, show theta = a from ht]⟩
        · exact ⟨b, Or.inl rfl, by rw [show theta = b from ht]⟩
    have hl : cut side < lo side := by cases side <;> dsimp [cut, lo] <;> linarith
    have hlu : lo side < up side := by cases side <;> dsimp [lo, up] <;> linarith
    have hu : up side < cut side + p := by cases side <;> dsimp [cut, up] <;> linarith
    have a2v : bVg e R phi (theta' : C0) := heq.symm ▸ hreg theta ht
    have hx' : x ∈ (R ∩ aau psi ⁻¹' {(theta' : C0)}) ∩ frontier R :=
      heq.symm ▸ hx
    obtain ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, _, _, hN, _, hS⟩ :=
      rri e phi psi hA.isClosed hAR
        nT hl hlu hu ht' a2v hx'
    refine ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, hN, ?_⟩
    simpa only [heq] using hS
  have hclosed (theta : ℝ) : IsClosed (face theta) :=
    heR.closed.inter (isClosed_singleton.preimage q.continuous)
  have hdis : Disjoint (face a) (face b) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp (hx.2.symm.trans hy.2))
  have afn := acr.gX0 p ha hab (by simpa using hb)
  have gdi := (AddCircle.br5 p a b).isClosed
  have gdj : AddCircle.nV p a b ∩ AddCircle.nV p b (a + p) =
      {(a : C0), (b : C0)} := by
    calc
      _ = frontier (AddCircle.nV p a b) := by
        rw [frontier, gdi.closure_eq]
        change _ = AddCircle.nV p a b ∩ (interior (AddCircle.nV p a b))ᶜ
        rw [afn]
      _ = _ := AddCircle.dJZ p ha hab.le hb
  have hcover : slab false ∪ slab true = R := by
    apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro x hx
    by_cases h : q x ∈ interior (AddCircle.nV p a b)
    · exact Or.inl ⟨hx, show q x ∈ AddCircle.nV p a b from interior_subset h⟩
    · exact Or.inr ⟨hx, show q x ∈ AddCircle.nV p b (a + p) from afn ▸ h⟩
  have nZ : slab false ∩ slab true = face a ∪ face b := by
    ext x
    change (x ∈ R ∧ q x ∈ AddCircle.nV p a b) ∧
      (x ∈ R ∧ q x ∈ AddCircle.nV p b (a + p)) ↔ _
    rw [and_and_and_comm, and_self, ← mem_inter_iff, gdj]
    simp only [mem_insert_iff, mem_singleton_iff, mem_union, face, mem_inter_iff, mem_preimage]
    tauto
  have a2j := rrj e
    (inter_subset_left : slab false ⊆ R) (inter_subset_left : slab true ⊆ R) hcover nZ
    (e43.mono subset_union_left) isClosed_frontier (hclosed a) (hclosed b) hdis (by
      intro T hT
      obtain ⟨side, rfl⟩ : ∃ side : Bool, T = slab side := by
        rcases hT with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨heN, hfN, _⟩ := geometry.aHW side
      refine ⟨a09.of_isClosed_subset heN.closed (subset_univ _),
        heN, hfN, ?_⟩
      intro P hP
      obtain ⟨theta, ht, rfl⟩ : ∃ theta ∈ ({a, b} : Set ℝ), P = face theta := by
        rcases hP with h | h
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr rfl, h⟩
      exact ⟨hinj side theta ht, aCa side theta ht⟩)
  intro side
  dsimp only
  cases side with
  | false => exact a2j.1
  | true => exact a2j.2
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D1" => closedBall (0 : Fin 1 → ℝ) 1
local notation "C512" => AddCircle (4 * (128 : ℝ))
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "E" => aoO (Fin 1) (Fin 2) L
local notation "Q" => aKy
noncomputable def dvl (phi : C(H, H)) (theta : C512)
    (A : Ann ≃ₜ v7 phi theta) : C(Ann, H) where
  toFun z := phi ((E) ⟨A z, bw0 phi theta (A z).property⟩)
  continuous_toFun := by fun_prop
theorem abXe
    {α : Type*} (e : α → Qa X V3)
    (phi : C(H, H)) (theta : C512)
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (A : Ann ≃ₜ v7 phi theta) (q : ℝ × ℝ → X)
    (hq : e5 e q Ann) (hA : ∀ z : Ann, (A z : X) = q z)
    (hmarks : ∀ side z, (A (dO.ab3 side z) : X) =
      (aU9 phi theta F (aQb side)
        (beK side)
        (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
          (by norm_num) (by norm_num) z) : X)) :
    ∃ (A' : Ann ≃ₜ v7 phi theta) (q' : ℝ × ℝ → X),
      e5 e q' Ann ∧ (∀ z : Ann, (A' z : X) = q' z) ∧
      (∀ side z, A' (dO.ab3 side z) = A (dO.ab3 side z)) ∧
      Nonempty ((dvl phi theta A').HomotopyRel
        (dvl (ContinuousMap.id H) theta (bw2 theta))
        dO.bpH) := by
  let J := gcX
  let f : C(Ann, unitInterval × C32) :=
    ⟨fun z => J.symm (dhR phi theta (A z)), by fun_prop⟩
  have hf : ∀ side z, f (dO.ab3 side z) = (if side then 1 else 0, z) := by
    intro side z
    have hmark : A (dO.ab3 side z) =
        aU9 phi theta F (aQb side)
          (beK side)
          (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
            (by norm_num) (by norm_num) z) := Subtype.ext (hmarks side z)
    change J.symm (dhR phi theta (A (dO.ab3 side z))) = _
    rw [hmark, m7Q]
    exact J.symm_apply_eq.mpr (m8I side z).symm
  obtain ⟨T, hT, fxG, ⟨HT⟩⟩ := dO.roF f hf
  obtain ⟨q', hq', hA'⟩ := abXf A q hq hA T hT
  let bwC : C(unitInterval × C32, H) := ⟨fun z => (Q).symm (J z, theta), by fun_prop⟩
  refine ⟨T.trans A, q', hq', hA', ?_, ⟨(HT.compContinuousMap bwC).cast ?_ ?_⟩⟩
  · intro side z
    change A (T (dO.ab3 side z)) = _
    rw [fxG]
  · apply ContinuousMap.ext
    intro z
    change (Q).symm (J (J.symm (dhR phi theta (A (T z)))), theta) = _
    rw [J.apply_symm_apply]
    let y : R := ⟨A (T z), bw0 phi theta (A (T z)).property⟩
    have hy : (Q (phi ((E) y))).2 = theta :=
      (beJ phi theta y).mp (A (T z)).property
    change (Q).symm ((Q (phi ((E) y))).1, theta) = phi ((E) y)
    rw [← hy, Prod.eta, (Q).symm_apply_apply]
  · apply ContinuousMap.ext
    intro z
    change (Q).symm (J (dO.axd.symm z), theta) =
      (E) ((E).symm ((Q).symm (J (dO.axd.symm z), theta)))
    rw [(E).apply_symm_apply]
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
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
theorem abXm
    {V α β : Type*} [Qe V] [Qk ℝ V]
    [FiniteDimensional ℝ V]
    {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (A : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 phi theta)
    (qA : ∀ theta ∈ ({(a : C), (b : C)} : Set C), (ℝ × ℝ) → X)
    (hqA : ∀ theta lX, e5 e (qA theta lX) Ann)
    (hA : ∀ theta lX (z : Ann), (A theta lX z : X) = qA theta lX z)
    (E : frontier (wQ phi a b) ≃ₜ frontier (wQ (ContinuousMap.id H) a b))
    (hfix : ∀ x : frontier (wQ phi a b), (x : X) ∈ frontier R → (E x : X) = x)
    (zW : ∀ theta lX (x : frontier (wQ phi a b))
      (hx : (x : X) ∈ v7 phi theta),
      (E x : X) = (bw2 theta ((A theta lX).symm ⟨x, hx⟩) : X))
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (q : V → frontier (wQ (ContinuousMap.id H) a b))
    (akv : e5 d (fun z => (q z : X)) K.space) :
    e5 e (fun z => (E.symm (q z) : X)) K.space := by
  classical
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have arA := kpc ha hab.le hb
  have hq : ContinuousOn q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  have hqN (z : V) : (q z : X) ∈ wQ (ContinuousMap.id H) a b :=
    (bRh (ContinuousMap.id H) a b).isClosed.frontier_subset (q z).property
  let qR : V → R := fun z => ⟨q z, a7n (ContinuousMap.id H) a b (hqN z)⟩
  have hqR : ContinuousOn qR K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  have dZm (y : frontier (wQ (ContinuousMap.id H) a b))
      (hy : (y : X) ∈ frontier R) : (E.symm y : X) = y := by
    have hyN := (bRh (ContinuousMap.id H) a b).isClosed.frontier_subset y.property
    have aZ5 : (y : X) ∈ wQ phi a b ∩ frontier R :=
      (m8E phi (ContinuousMap.id H) a b F (.refl _ _)).symm.subset
        ⟨hyN, hy⟩
    let x : frontier (wQ phi a b) := ⟨y, cW.symm.subset (Or.inl aZ5)⟩
    have hEx : E x = y := Subtype.ext (hfix x hy)
    rw [← hEx, E.symm_apply_apply]
    exact hfix x hy |>.symm
  have abXn (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C))
      (y : frontier (wQ (ContinuousMap.id H) a b))
      (hy : (y : X) ∈ v7 (ContinuousMap.id H) theta) :
      (E.symm y : X) = (A theta lX ((bw2 theta).symm ⟨y, hy⟩) : X) := by
    let z : v7 phi theta := A theta lX ((bw2 theta).symm ⟨y, hy⟩)
    have avH : (z : X) ∈ frontier (wQ phi a b) := by
      apply cW.symm.subset
      right
      rcases lX with rfl | rfl
      · exact Or.inl z.property
      · exact Or.inr z.property
    let x : frontier (wQ phi a b) := ⟨z, avH⟩
    have hEx : E x = y := by
      apply Subtype.ext
      rw [zW theta lX x z.property]
      change (bw2 theta ((A theta lX).symm
        (A theta lX ((bw2 theta).symm ⟨y, hy⟩))) : X) = y
      rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
    exact congrArg Subtype.val ((congrArg E.symm hEx).symm.trans (E.symm_apply_apply x))
  have abXo (x : R) (hx : (x : X) ∈ frontier R) :
      acD (Fin 1) (Fin 2) L phi x = x :=
    ((iZA (Fin 1) (Fin 2) L phi F).fst_eq_snd hx).symm
  obtain ⟨J, hJ, hJK, aiE⟩ := abXp
    hd (ContinuousMap.id H) (kpg hd) ha hab hb arA K hK q akv
  let : Finite J.faces := hJ.to_subtype
  have ayf (s : J.faces) : ∃ M : SimplicialComplex ℝ V,
      M.faces.Finite ∧ M.space = convexHull ℝ (s.val : Set V) := by
    obtain ⟨M, hM, hMs, _⟩ := SimplicialComplex.dtt
      (fun _ : Unit => s.val) (fun _ => J.indep s.property)
    exact ⟨M, hM, hMs.trans (by simp only [iUnion_const])⟩
  choose M hM hMs using ayf
  have hMK (s : J.faces) : (M s).space ⊆ K.space :=
    (hMs s).subset.trans ((J.convexHull_subset_space s.property).trans hJK.subset)
  have abXq (s : J.faces) :
      e5 e (fun z => (E.symm (q z) : X)) (M s).space := by
    have hqM := akv.restrict_finite (M s) (hM s) (hMK s)
    have roK (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C))
        (hmap : MapsTo (fun z => (q z : X)) (M s).space
          (v7 (ContinuousMap.id H) theta)) :
        e5 e (fun z => (E.symm (q z) : X)) (M s).space := by
      obtain ⟨qt, hqt, abXr⟩ := abXs hd theta
      exact abXj hd.domain.compatible
        (bw2 theta) (A theta lX) qt (qA theta lX)
        hqt abXr (hqA theta lX) (hA theta lX)
        (M s) (hM s) (fun z => (q z : X)) hqM hmap (fun z => (E.symm (q z) : X))
        (fun z => abXn theta lX (q z) (hmap z.property))
    rcases aiE s.val s.property with hold | hleft | hright
    · have fq := jw.iZB abXo (M s) (hM s) qR
        (hqR.mono (hMK s)) (fun z hz => hold ((hMs s).subset hz)) hqM
      exact fq.congr (fun z hz => (dZm (q z) (hold ((hMs s).subset hz))).symm)
    · exact roK (a : C) (by simp) (hleft.mono_left (hMs s).subset)
    · exact roK (b : C) (by simp) (hright.mono_left (hMs s).subset)
  apply dJD jw.bh2.cover jw.bh2.compatible
    K hK M hM
    ((continuous_subtype_val.comp E.symm.continuous).comp_continuousOn hq) abXq
  intro z hz
  obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp (hJK.symm.subset hz)
  exact mem_iUnion.mpr ⟨⟨s, hs⟩, (hMs ⟨s, hs⟩).symm.subset hzs⟩
theorem rn2
    {V α β : Type*} [Qe V] [Qk ℝ V]
    [FiniteDimensional ℝ V]
    {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (A : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 phi theta)
    (qA : ∀ theta ∈ ({(a : C), (b : C)} : Set C), (ℝ × ℝ) → X)
    (hqA : ∀ theta lX, e5 e (qA theta lX) Ann)
    (hA : ∀ theta lX (z : Ann), (A theta lX z : X) = qA theta lX z)
    (E : frontier (wQ phi a b) ≃ₜ frontier (wQ (ContinuousMap.id H) a b))
    (hfix : ∀ x : frontier (wQ phi a b), (x : X) ∈ frontier R → (E x : X) = x)
    (zW : ∀ theta lX (x : frontier (wQ phi a b))
      (hx : (x : X) ∈ v7 phi theta),
      (E x : X) = (bw2 theta ((A theta lX).symm ⟨x, hx⟩) : X))
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (gXR : V → X) (lzN : e5 d gXR K.space)
    (aCe : MapsTo gXR K.space (frontier (wQ (ContinuousMap.id H) a b))) :
    ∃ roL : V → X, e5 e roL K.space ∧
      ∀ z (hz : z ∈ K.space), roL z = (E.symm ⟨gXR z, aCe hz⟩ : X) := by
  classical
  by_cases hne : K.space.Nonempty
  · obtain ⟨z0, hz0⟩ := hne
    let q : V → frontier (wQ (ContinuousMap.id H) a b) := fun z =>
      if hz : z ∈ K.space then ⟨gXR z, aCe hz⟩ else ⟨gXR z0, aCe hz0⟩
    have abR (z : V) (hz : z ∈ K.space) : (q z : X) = gXR z := by
      simp only [q, dif_pos hz]
    have hq : e5 d (fun z => (q z : X)) K.space :=
      lzN.congr (fun z hz => (abR z hz).symm)
    refine ⟨fun z => (E.symm (q z) : X),
      abXm hd phi jw F ha hab hb
        cW A qA hqA hA E hfix zW K hK q hq, ?_⟩
    intro z hz
    simp only [q, dif_pos hz]
  · have hempty : K.space = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [hempty]
      exact ⟨continuousOn_empty _, fun x => False.elim x.property⟩
    · intro z hz
      exact False.elim (hne ⟨z, hz⟩)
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
theorem abXg
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (hI : alo e R)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ (eta : C(H, H)) (K : Set X) (bh8 : (ContinuousMap.id H).HomotopyRel eta B),
        Qc K ∧ K ⊆ interior R ∧
        (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ K →
          eta x = phi x) ∧
        aa8 e d (acD (Fin 1) (Fin 2) L eta) ∧
        Nonempty (phi.HomotopyRel eta B) ∧ eta ⁻¹' B = phi ⁻¹' B ∧
        cxi e eta a b ∧
        (∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
          alo e (wQ eta uv.1 uv.2)) ∧
        ∀ theta ∈ ({a, b} : Set ℝ),
          ∃ (A : Ann ≃ₜ v7 eta (theta : C)) (q : ℝ × ℝ → X),
            e5 e q Ann ∧ (∀ x : Ann, (A x : X) = q x) ∧
            ∀ side z, (A (dO.ab3 side z) : X) =
              (aU9 eta (theta : C) bh8 (aQb side)
                (beK side)
                (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
                  (by norm_num) (by norm_num) z) : X) := by
  obtain ⟨a, ha, b, hb, eta, K, bh8, hK, hKR, nT, jh, buz, hB, geometry,
      m8X⟩ := abXZ e d hd phi jw hI F0
  have csG := geometry.abX8 hd jh bh8
    (show 0 < a by linarith [ha.1]) (show a < b by linarith [ha.2, hb.1])
    (show b < p by linarith [hb.2]) m8X
  obtain ⟨A, _, _, _, _⟩ := csG a (Or.inl rfl)
  obtain ⟨B', _, _, _, _⟩ := csG b (Or.inr rfl)
  exact ⟨a, ha, b, hb, eta, K, bh8, hK, hKR, nT, jh, buz, hB,
    geometry, geometry.abVH hI A B', csG⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem gSC
    {E : Type*} {c : P2 → E} {Q : Set E} {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hcQ : ∀ p ∈ source, c p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1) :
    Q ∩ (c '' arm u) = {c (0, u), c (1, u)} := by
  ext x
  constructor
  · rintro ⟨hxQ, p, hp, rfl⟩
    have hpS : p ∈ source := ⟨hp.1, hp.2 ▸ hu⟩
    rcases (hcQ p hpS).mp hxQ with ht | ht
    · exact Or.inl (congrArg c (Prod.ext ht hp.2))
    · exact Or.inr (congrArg c (Prod.ext ht hp.2))
  · rintro (rfl | rfl)
    · exact ⟨(hcQ (0, u) ⟨by norm_num, hu⟩).mpr (Or.inl rfl),
        (0, u), ⟨by norm_num, rfl⟩, rfl⟩
    · exact ⟨(hcQ (1, u) ⟨by norm_num, hu⟩).mpr (Or.inr rfl),
        (1, u), ⟨by norm_num, rfl⟩, rfl⟩
theorem qUB
    {E : Type*} [Qe E] [Qk ℝ E] [FiniteDimensional ℝ E]
    {D U Q : Set E} {c : P2 → E}
    (hD : c8 P2 D (U ∪ c '' arm 0))
    (hDU : D ∩ Q = U)
    (hc : fF c source) (hci : InjOn c source)
    (hcQ : ∀ p ∈ source, c p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1)
    (kF : c '' aow true ⊆ D) :
    ∃ B V : Set E,
      B = D \ ((c '' aow true) \ c '' arm 1) ∧
      c8 P2 B (V ∪ c '' arm 1) ∧
      c8 ℝ V {c (0, 1), c (1, 1)} ∧
      V ∩ (c '' arm 1) = {c (0, 1), c (1, 1)} ∧
      B ∩ Q = V ∧ B ⊆ D ∧
      (c '' aow true) ∪ B = D ∧ B ∩ (c '' aow true) = c '' arm 1 ∧
      Disjoint B (c '' arm 0) := by
  have hQA : U ∪ c '' arm 0 = (D ∩ Q) ∪ c '' arm 0 := by rw [hDU]
  obtain ⟨V, hV, hB, hcover, agh, kS⟩ :=
    q2Z hD c hc hci hcQ kF hQA
  obtain ⟨_, _, _, dYT, _⟩ :=
    kic hD c true hc hci hcQ kF hQA
  let B := D \ ((c '' aow true) \ c '' arm 1)
  have hBQ : B ∩ Q = V := by
    rw [← kS]
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, Or.inl (hDU.subset ⟨hx.1.1, hx.2⟩)⟩
    · rintro ⟨hxB, hxU | hxC⟩
      · exact ⟨hxB, (hDU.superset hxU).2⟩
      · exact (disjoint_left.mp dYT hxB hxC).elim
  have acwk : c '' arm 1 ⊆ B := agh.symm.subset.trans inter_subset_right
  have fN5 : V ∩ (c '' arm 1) = {c (0, 1), c (1, 1)} := by
    rw [← hBQ, inter_assoc]
    have hEq : B ∩ (Q ∩ c '' arm 1) = Q ∩ c '' arm 1 :=
      inter_eq_right.mpr (inter_subset_right.trans acwk)
    rw [hEq]
    exact gSC (by norm_num) hcQ
  refine ⟨B, V, rfl, ?_, hV, fN5, hBQ, fun _ hx ↦ hx.1, hcover, ?_, dYT⟩
  · simpa only [B, aow, if_true, union_comm] using hB
  · simpa only [B, aow, if_true, inter_comm] using agh
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Q₀" => Set.ofPred (fun x : P2 => depth 8 x = -1)
local notation "Q₁" => Set.ofPred (fun x : P2 => depth 8 x = 1)
local notation "Rim" => Q₀ ∪ Q₁
theorem acqS
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R F : Set X}
    (hR : Qc R) (he : j3 e R) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann)
    (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (aBq : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (aQQ : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F ↔ depth 8 x = -1)
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F = {p})
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) true))
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false)) :
    (∀ x : (Ann ∩ g ⁻¹' (f '' Ann) : Set P2),
      ∃ y : (Ann ∩ g ⁻¹' (f '' Ann) : Set P2),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : P2) ∈ frontier Ann) ∨
    ∃ k : P2 → X, e5 e k Ann ∧
      IsEmbedding (fun x : Ann => k x) ∧ MapsTo k Ann R ∧ EqOn k f (frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      Ann ∩ k ⁻¹' (g '' Ann) ⊆ Ann ∩ f ⁻¹' (g '' Ann) ∧
      (∀ x ∈ Ann ∩ k ⁻¹' (g '' Ann), k x = f x) ∧
      Nat.card (ConnectedComponents (Ann ∩ k ⁻¹' (g '' Ann) : Set P2)) <
        Nat.card (ConnectedComponents (Ann ∩ f ⁻¹' (g '' Ann) : Set P2)) ∧
      (∃ W : Set X, IsOpen W ∧ frontier R ⊆ W ∧
        ∀ z ∈ W, z ∈ k '' Ann ↔ z ∈ f '' Ann) ∧
      (∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) true)) ∧
      (∀ x ∈ Ann \ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) false)) := by
  classical
  have lW : frontier Ann = Rim := Set.ext fun x => bzm x
  have apy : ∀ x ∈ Ann, ∀ y ∈ Ann, g x = f y → (x ∈ Rim ↔ y ∈ Rim) := by
    intro x hx y hy hxy
    rw [← lW,← aQQ x hx,← aBq y hy,hxy]
  obtain ⟨J,hJ,hJs⟩ := duB
  obtain ⟨⟨D'⟩,⟨C'⟩⟩ := keY he.compatible
    J J hJ hJ (hJs.symm ▸ hg) (hJs.symm ▸ hf) (hJs.symm ▸ hgi) (hJs.symm ▸ hfi)
    Rim Rim (by simpa only [hJs] using apy)
    (by simpa only [hJs,lW] using fq)
    (by simpa only [hJs,lW] using hinterior)
  have D : aIt Ann Ann g f Rim := hJs ▸ D'
  have C : aIt Ann Ann f g Rim := hJs ▸ C'
  by_cases agL : ∃ i, Disjoint (C.pieces i) Rim
  · obtain ⟨a,b,_,_,_,_,i2z,i2y⟩ :=
      acpL hfi hgi aZ8 a5U p hpoint
    obtain ⟨k,hk,hki,hkR,cW,kZ,hsub,aas,hcount,hagree,mD⟩ :=
      acqQ hR he hf hg hfi hgi hfR hgR
        aBq aQQ C D b a i2y i2z agL hinterior
    refine Or.inr ⟨k,hk,hki,hkR,cW,kZ,hsub,aas,hcount,hagree,?_,?_⟩
    · intro x hx hxg
      have hv := aas x ⟨hx.1,hxg⟩
      have ajL : f x ∈ g '' Ann := hv ▸ hxg
      obtain ⟨H⟩ := fq x hx ajL
      exact mD (k x) true ⟨hxg,⟨x,hx.1,rfl⟩⟩ (hv.symm ▸ H)
    · intro x hx hxg
      have hv := aas x ⟨hx.1,hxg⟩
      have ajL : f x ∈ g '' Ann := hv ▸ hxg
      obtain ⟨H⟩ := hinterior x hx ajL
      exact mD (k x) false ⟨hxg,⟨x,hx.1,rfl⟩⟩ (hv.symm ▸ H)
  · exact Or.inl (by simpa only [lW] using C.acqP agL)
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem acoC
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {Q S : Set X}
    (hQ : IsCompact Q) (hI : alo e Q)
    (hSQ : S ⊆ frontier Q)
    (hclopen : IsClopen ((Subtype.val : frontier Q → X) ⁻¹' S))
    (sph : oG e S) (x : X) (hx : x ∈ S) :
    let P := connectedComponentIn Q x
    IsCompact P ∧ j3 e P ∧ IsConnected P ∧ alo e P ∧
      S ⊆ P ∧ P ⊆ Q ∧ frontier P = S ∧ P ∩ frontier Q = S ∧
      Nonempty (adW e P S) ∧
      ∀ y ∈ P, connectedComponentIn Q y = P := by
  dsimp only
  have rzl : S ⊆ Q := hSQ.trans hI.1.closed.frontier_subset
  have hxQ := rzl hx
  have hcompact := Set.bnk hQ hxQ
  have xO := hI.connectedComponentIn hQ hxQ
  have hconnected := isConnected_connectedComponentIn_iff.mpr hxQ
  have hSP : S ⊆ connectedComponentIn Q x :=
    sph.isConnected.isPreconnected.subset_connectedComponentIn hx rzl
  have cW := hI.1.e42 hQ hxQ
  have naY : S ⊆ frontier (connectedComponentIn Q x) := by
    rw [cW]
    exact subset_inter hSP hSQ
  have acoD : IsClopen
      ((Subtype.val : frontier (connectedComponentIn Q x) → X) ⁻¹' S) := by
    let inc : frontier (connectedComponentIn Q x) → frontier Q :=
      Set.inclusion (fun _ hz ↦ (cW.subset hz).2)
    exact hclopen.preimage (show Continuous inc from continuous_inclusion _)
  obtain ⟨fq, hball⟩ := xO.rsy
    hcompact hconnected naY acoD sph
  exact ⟨hcompact, xO.1, hconnected, xO, hSP,
    connectedComponentIn_subset Q x, fq, cW.symm.trans fq, hball,
    fun _ hy ↦ (connectedComponentIn_eq hy).symm⟩
theorem acoE
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {Q S : Set X}
    (hQ : IsCompact Q) (hI : alo e Q)
    (hSQ : S ⊆ frontier Q) (sph : oG e S) (x : X) (hx : x ∈ S) :
    let P := connectedComponentIn Q x
    IsCompact P ∧ j3 e P ∧ IsConnected P ∧ alo e P ∧
      S ⊆ P ∧ P ⊆ Q ∧ frontier P = S ∧ P ∩ frontier Q = S ∧
      Nonempty (adW e P S) ∧
      ∀ y ∈ P, connectedComponentIn Q y = P :=
  acoC hQ hI hSQ
    (sph.qVo hI.1 hSQ) sph x hx
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def gYZ (r δ : ℝ) (i : Bool × Bool) : Set P2 :=
  {z | (sign i.1 * z.1 ∈ Ioc (r - δ) r) ∧
    (sign i.2 * z.2 ∈ Ioc (r - δ) r) ∧
    (sign i.1 * z.1 = r ∨ sign i.2 * z.2 = r)}
def bZa (r δ : ℝ) (i : Bool × Bool) : Set C3 := gYZ r δ i ×ˢ Icc 0 1
def d0C (r δ : ℝ) (i : Bool × Bool) : Set P2 :=
  if i.1 then Icc (-r + δ) (r - δ) ×ˢ {sign i.2 * r}
  else {sign i.2 * r} ×ˢ Icc (-r + δ) (r - δ)
def panel (r δ : ℝ) (i : Bool × Bool) : Set C3 := d0C r δ i ×ˢ Icc 0 1
theorem fyC (r δ : ℝ) (i : Bool × Bool) :
    gYZ r δ i ⊆ footprint r δ i :=
  fun _ hz => ⟨⟨hz.1.1.le,hz.1.2⟩,⟨hz.2.1.1.le,hz.2.1.2⟩,hz.2.2⟩
theorem aclH {r δ : ℝ} (hδ : 0 ≤ δ) (i : Bool × Bool) :
    bpI r i '' Ioo (-δ) δ = gYZ r δ i := by
  apply Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    have hclosed := gY0 (r := r) hδ i ⟨hs.1.le,hs.2.le⟩
    refine ⟨⟨?_,hclosed.1.2⟩,⟨?_,hclosed.2.1.2⟩,hclosed.2.2⟩
    · rw [(gY1 r i s).1]
      rcases le_total s 0 with h | h
      · rw [max_eq_left h]
        linarith [hs.1,hs.2]
      · rw [max_eq_right h]
        linarith [hs.2]
    · rw [(gY1 r i s).2]
      rcases le_total s 0 with h | h
      · rw [max_eq_left h]
        linarith [hs.1]
      · rw [max_eq_right h]
        linarith [hs.1,hs.2]
  · intro z hz
    exact ⟨sign i.2 * z.2 - sign i.1 * z.1,
      ⟨by linarith [hz.1.2,hz.2.1.1],by linarith [hz.1.1,hz.2.1.2]⟩,
      rxZ (fyC r δ i hz)⟩
theorem krm {r δ : ℝ} (hδ : 0 ≤ δ) (i : Bool × Bool) :
    bEl r i '' aclI δ = bZa r δ i := by
  change Prod.map (bpI r i) id '' (Ioo (-δ) δ ×ˢ Icc 0 1) = _
  rw [prodMap_image_prod,image_id,aclH hδ]
  rfl
private theorem rx0 (b : Bool) (x : ℝ) : |sign b * x| = |x| := by
  cases b <;> simp [sign]
private theorem rx1 (x : ℝ) : ∃ b, sign b * x = |x| := by
  by_cases hx : 0 ≤ x
  · exact ⟨false,by simp [sign,abs_of_nonneg hx]⟩
  · exact ⟨true,by simp [sign,abs_of_neg (lt_of_not_ge hx)]⟩
theorem aclJ {r δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ < r) (z : P2) :
    z ∈ ⋃ i, gYZ r δ i ↔
      z ∈ frontier (bbB r) ∧ r - δ < |z.1| ∧ r - δ < |z.2| := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hp : 0 < sign i.1 * z.1 := by linarith [hi.1.1]
    have hq : 0 < sign i.2 * z.2 := by linarith [hi.2.1.1]
    have iTD : |z.1| = sign i.1 * z.1 := (rx0 i.1 z.1).symm.trans (abs_of_pos hp)
    have ndU : |z.2| = sign i.2 * z.2 := (rx0 i.2 z.2).symm.trans (abs_of_pos hq)
    exact ⟨rx2 hδ hδr.le i (fyC r δ i hi),
      iTD.symm ▸ hi.1.1,ndU.symm ▸ hi.2.1.1⟩
  · rintro ⟨hz,hx,hy⟩
    have hr : 0 ≤ r := hδ.trans hδr.le
    obtain ⟨a,ha⟩ := rx1 z.1
    obtain ⟨b,hb⟩ := rx1 z.2
    have hh := (ndV hr z).mp hz
    have crL : |z.1| ≤ r := abs_le.mpr hh.1
    have hyle : |z.2| ≤ r := abs_le.mpr hh.2.1
    have j6 : |z.1| = r ∨ |z.2| = r := by
      rcases hh.2.2 with h | h | h | h
      · exact Or.inl (by rw [h,abs_neg,abs_of_nonneg hr])
      · exact Or.inl (by rw [h,abs_of_nonneg hr])
      · exact Or.inr (by rw [h,abs_neg,abs_of_nonneg hr])
      · exact Or.inr (by rw [h,abs_of_nonneg hr])
    apply mem_iUnion.mpr
    refine ⟨(a,b),?_⟩
    change (sign a * z.1 ∈ Ioc _ _) ∧ (sign b * z.2 ∈ Ioc _ _) ∧ _
    rw [ha,hb]
    exact ⟨⟨hx,crL⟩,⟨hy,hyle⟩,j6⟩
theorem aclK (r δ : ℝ) (z : P2) :
    z ∈ ⋃ i, d0C r δ i ↔
      ((z.1 = -r ∨ z.1 = r) ∧ z.2 ∈ Icc (-r + δ) (r - δ)) ∨
      (z.1 ∈ Icc (-r + δ) (r - δ) ∧ (z.2 = -r ∨ z.2 = r)) := by
  simp only [mem_iUnion,Prod.exists,Bool.exists_bool,d0C,sign,
    Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,mem_prod,mem_singleton_iff]
  tauto
theorem rx3 {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    frontier (bbB r) \ (⋃ i, gYZ r δ i) = ⋃ i, d0C r δ i := by
  ext z
  rw [mem_sdiff,aclJ hδ.le hδr,
    ndV (hδ.trans hδr).le,aclK]
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨hx,hy,j6⟩,hn⟩
    have cQ : |z.1| ≤ r - δ ∨ |z.2| ≤ r - δ := by
      by_contra h
      push Not at h
      exact hn ⟨⟨hx,hy,j6⟩,h.1,h.2⟩
    rcases j6 with h | h | h | h
    · refine Or.inl ⟨Or.inl h,?_⟩
      rcases cQ with hs | hs
      · rw [h,abs_neg,abs_of_pos (hδ.trans hδr)] at hs
        linarith
      · have hh := abs_le.mp hs
        constructor <;> linarith [hh.1,hh.2]
    · refine Or.inl ⟨Or.inr h,?_⟩
      rcases cQ with hs | hs
      · rw [h,abs_of_pos (hδ.trans hδr)] at hs
        linarith
      · have hh := abs_le.mp hs
        constructor <;> linarith [hh.1,hh.2]
    · refine Or.inr ⟨?_,Or.inl h⟩
      rcases cQ with hs | hs
      · have hh := abs_le.mp hs
        constructor <;> linarith [hh.1,hh.2]
      · rw [h,abs_neg,abs_of_pos (hδ.trans hδr)] at hs
        linarith
    · refine Or.inr ⟨?_,Or.inr h⟩
      rcases cQ with hs | hs
      · have hh := abs_le.mp hs
        constructor <;> linarith [hh.1,hh.2]
      · rw [h,abs_of_pos (hδ.trans hδr)] at hs
        linarith
  · rintro (⟨h,hlo,hhi⟩ | ⟨⟨hlo,hhi⟩,h⟩)
    · refine ⟨⟨?_,⟨by linarith,by linarith⟩,?_⟩,?_⟩
      · rcases h with h | h <;> rw [h] <;> constructor <;> linarith
      · exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
      · rintro ⟨_,_,hh⟩
        have hs : |z.2| ≤ r - δ := abs_le.mpr ⟨by linarith,hhi⟩
        linarith
    · refine ⟨⟨⟨by linarith,by linarith⟩,?_,Or.inr (Or.inr h)⟩,?_⟩
      · rcases h with h | h <;> rw [h] <;> constructor <;> linarith
      · rintro ⟨_,hh,_⟩
        have hs : |z.1| ≤ r - δ := abs_le.mpr ⟨by linarith,hhi⟩
        linarith
theorem i2b {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    arn r \ (⋃ i, bZa r δ i) = ⋃ i, panel r δ i := by
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    have hh : z.1 ∈ frontier (bbB r) \ (⋃ i, gYZ r δ i) := by
      refine ⟨hz.1,?_⟩
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hn (mem_iUnion.mpr ⟨i,hi,hz.2⟩)
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((rx3 hδ hδr).subset hh)
    exact mem_iUnion.mpr ⟨i,hi,hz.2⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hh := (rx3 hδ hδr).symm.subset
      (mem_iUnion.mpr ⟨i,hi.1⟩)
    refine ⟨⟨hh.1,hi.2⟩,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact hh.2 (mem_iUnion.mpr ⟨j,hj.1⟩)
theorem aclL {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    (⋃ i, rE r δ i) ∪ (⋃ i, panel r δ i) = arn r := by
  rw [← i2b hδ hδr]
  have hb : (⋃ i, rE r δ i) ⊆ arn r :=
    iUnion_subset (fun i => ejY hδ.le hδr.le i)
  have ho : (⋃ i, bZa r δ i) ⊆ ⋃ i, rE r δ i := by
    apply iUnion_mono
    intro i
    exact prod_mono (fyC r δ i) Subset.rfl
  ext z
  constructor
  · exact fun h => h.elim (fun hx => hb hx) (fun hx => hx.1)
  · intro hz
    by_cases hm : z ∈ ⋃ i, rE r δ i
    · exact Or.inl hm
    · exact Or.inr ⟨hz,fun h => hm (ho h)⟩
end PoincareMT.aY.dO.Annuli.aht.aAr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem af0.acle
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    interior (R \ U.map '' akT r) = interior R \ U.map '' aS6 r := by
  rw [sdiff_eq, interior_inter, interior_compl,
    af0.rxL U hr hr1]
  rfl
theorem af0.ndP
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (U.map '' aS6 r) ∩ (R \ U.map '' akT r) = U.map '' arn r := by
  rw [← af0.ejZ U hr hr1]
  ext x
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨⟨z,hz,rfl⟩,hn⟩
    exact ⟨⟨z,hz,rfl⟩,U.cwC (bHl hr1 hz),hn⟩
theorem af0.aclf
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr1 : r ≤ 1) :
    (U.map '' aS6 r) ∪ (R \ U.map '' akT r) = R := by
  ext x
  constructor
  · rintro (⟨z,hz,rfl⟩ | hx)
    · exact U.cwC (bHl hr1 hz)
    · exact hx.1
  · intro hx
    by_cases h : x ∈ U.map '' akT r
    · exact Or.inl (image_mono (d0B r) h)
    · exact Or.inr ⟨hx,h⟩
theorem af0.dvz
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    frontier (R \ U.map '' akT r) =
      (frontier R \ U.map '' akT r) ∪ U.map '' arn r := by
  rw [(af0.dKq U hR he hr hr1).isClosed.frontier_eq,
    af0.acle U hr hr1,
    he.closed.frontier_eq,
    ← af0.ndP U hr hr1]
  ext x
  simp only [mem_sdiff,mem_union,mem_inter_iff]
  tauto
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
private theorem aclx {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {z : C3} (hz : z ∈ arn r) :
    ∃ B bd : Set C3, c8 C3 B bd ∧ z ∈ B ∧ B ⊆ iG ∧
      Disjoint B (akT r) := by
  have hclosed := b3Q r hz
  have hbounds := bHl hr1.le hclosed
  have hnot : ¬ (-r < z.1.1 ∧ z.1.1 < r ∧ -r < z.1.2 ∧ z.1.2 < r) := by
    intro h
    apply hz.1.2
    simpa only [bbB, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo] using
      (show (-r < z.1.1 ∧ z.1.1 < r) ∧ (-r < z.1.2 ∧ z.1.2 < r) from
        ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  have ao6 : z.1.1 ≤ -r ∨ r ≤ z.1.1 ∨ z.1.2 ≤ -r ∨ r ≤ z.1.2 := by
    by_contra h
    push Not at h
    exact hnot ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have agg {a b c d : ℝ} (hab : a < b) (hcd : c < d)
      (hlo : -1 ≤ a ∧ -1 ≤ c) (hhi : b ≤ 1 ∧ d ≤ 1)
      (hzB : z.1.1 ∈ Icc a b ∧ z.1.2 ∈ Icc c d)
      (hout : b ≤ -r ∨ r ≤ a ∨ d ≤ -r ∨ r ≤ c) :
      ∃ B bd : Set C3, c8 C3 B bd ∧ z ∈ B ∧ B ⊆ iG ∧
        Disjoint B (akT r) := by
    have hball := ((aa2 hab).prod (aa2 hcd)).prod
      (aa2 (by norm_num : (0 : ℝ) < 1))
    refine ⟨_, _, hball, ⟨hzB, hbounds.2⟩, ?_, Set.disjoint_left.mpr ?_⟩
    · intro w hw
      exact ⟨⟨⟨hlo.1.trans hw.1.1.1, hw.1.1.2.trans hhi.1⟩,
        ⟨hlo.2.trans hw.1.2.1, hw.1.2.2.trans hhi.2⟩⟩, hw.2⟩
    · intro w hw ho
      have hi : (-r < w.1.1 ∧ w.1.1 < r) ∧ (-r < w.1.2 ∧ w.1.2 < r) := by
        simpa only [bbB, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo] using ho.1
      rcases hout with h | h | h | h
      · linarith [hw.1.1.2, hi.1.1]
      · linarith [hw.1.1.1, hi.1.2]
      · linarith [hw.1.2.2, hi.2.1]
      · linarith [hw.1.2.1, hi.2.2]
  rcases ao6 with h | h | h | h
  · exact agg (a := -1) (b := -r) (c := -1) (d := 1)
      (by linarith) (by norm_num) ⟨le_rfl, le_rfl⟩ ⟨by linarith, le_rfl⟩
      ⟨⟨hbounds.1.1.1, h⟩, hbounds.1.2⟩ (Or.inl le_rfl)
  · exact agg (a := r) (b := 1) (c := -1) (d := 1)
      hr1 (by norm_num) ⟨by linarith, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ⟨⟨h, hbounds.1.1.2⟩, hbounds.1.2⟩ (Or.inr (Or.inl le_rfl))
  · exact agg (a := -1) (b := 1) (c := -1) (d := -r)
      (by norm_num) (by linarith) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by linarith⟩
      ⟨hbounds.1.1, hbounds.1.2.1, h⟩ (Or.inr (Or.inr (Or.inl le_rfl)))
  · exact agg (a := -1) (b := 1) (c := r) (d := 1)
      (by norm_num) hr1 ⟨le_rfl, by linarith⟩ ⟨le_rfl, le_rfl⟩
      ⟨hbounds.1.1, h, hbounds.1.2.2⟩ (Or.inr (Or.inr (Or.inr le_rfl)))
theorem af0.acly
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    closure (interior (R \ U.map '' akT r)) = R \ U.map '' akT r := by
  have hclosed := (aht.af0.dKq U hR he hr hr1.le).isClosed
  apply Subset.antisymm hclosed.closure_interior_subset
  intro x hx
  by_cases hxt : x ∈ U.map '' aS6 r
  · have ayS : x ∈ U.map '' arn r :=
      (aht.af0.ejZ U hr hr1.le).subset ⟨hxt, hx.2⟩
    obtain ⟨z, hz, rfl⟩ := ayS
    obtain ⟨B, bd, hB, hzB, hBt, hBo⟩ := aclx hr hr1 hz
    have hi : InjOn U.map iG := by
      intro a ha b hb hab
      exact congrArg Subtype.val (U.embedding.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    obtain ⟨ball⟩ := bUI hB
      (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : C3 ≃L[ℝ] V3)
      U.pl hBt hi
    have kMU : U.map '' B ⊆ R \ U.map '' akT r := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨U.cwC (hBt hw), ?_⟩
      rintro ⟨v, hv, hvw⟩
      have heq := hi (bHl hr1.le (d0B r hv)) (hBt hw) hvw
      exact Set.disjoint_left.mp hBo hw (heq ▸ hv)
    exact closure_mono (interior_mono kMU)
      (ball.aJn.symm.subset (mem_image_of_mem U.map hzB))
  · have htc : IsClosed (U.map '' aS6 r) :=
      ((i19 r).image_of_continuousOn
        (aht.af0.ej0 U hr hr1.le).1.continuousOn).isClosed
    have hdense : x ∈ closure ((U.map '' aS6 r)ᶜ ∩ interior R) :=
      htc.isOpen_compl.inter_closure ⟨hxt, he.aJn.symm.subset hx.1⟩
    apply closure_mono (t := interior (R \ U.map '' akT r)) ?_ hdense
    apply (htc.isOpen_compl.inter isOpen_interior).subset_interior_iff.mpr
    intro y hy
    exact ⟨interior_subset hy.2, fun ho => hy.1 ((image_mono (d0B r)) ho)⟩
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ Geometry.aaU
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY.aqa
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
local notation "P2" => (ℝ × ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem aGT.aci1
    {E : Type*} {X ι : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K) (O : aqA X)
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : j3 e R) (cff : IsCompact R) (hR : IsConnected R)
    {S₀ S₁ : Set X} (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R)
    (hdis : Disjoint S₀ S₁) (x₀ : S₀) (x₁ : S₁)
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
      ∀ side : Bool,
      ∃ (B : Set X) (hBS : B ⊆ S₀) (A : Ann ≃ₜ B) (j : P2 → X),
        IsCompact B ∧ IsClosed B ∧
        e5 e j Ann ∧ (∀ z : Ann, j z = (A z : X)) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' a6b A) ∧
        (∀ z : Circle, (A (aU1 z) : X) =
          (h (if side then (((p / 2 : ℝ) : AddCircle p),
            AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
              (Fact.out : (0 : ℝ) < p).ne' z)
          else (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
            (Fact.out : (0 : ℝ) < p).ne' z, ((p / 2 : ℝ) : AddCircle p))) : X)) ∧
        ∃ retract : C(S₀, Circle), (∀ z, retract (eEB A hBS z) = z) ∧
        let marks : Bool → Set X := fun b => if b then S₁ else a6b A
        ∃ (g : (V1 × V2) → X) (original : C(source, R)),
          e5 e g source ∧ IsEmbedding (fun x : source => g x) ∧
          (∀ x : source, g x = (original x : X)) ∧
          (∀ x : source, g x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1) ∧
          (∀ b (z : Q2), g (endpoint b,z) ∈ marks b) ∧
          ∀ b, ¬ (a8s original b).Nullhomotopic := by
  obtain ⟨h,hvalue,kH⟩ := M.accA
    he cff hR hS₀ hS₁ hdis x₀ x₁ b8b bY8 hinj k₀ hcomm H F hF aos
  have bkR := he.i1s cff
    (hS₁ x₁.property) bY8
  refine ⟨h,hvalue,?_⟩
  intro side
  obtain ⟨B,hBS,A,j,hcB,gdU,hj,aOM,hopen,lP,retract,hret,
    g,f,hg,hgf,hmark,anv,_⟩ := kH side
  let marks : Bool → Set X := fun b => if b then S₁ else a6b A
  have hmarks : ∀ b, marks b ⊆ frontier R := by
    intro b
    cases b
    · exact (cM3 A).trans (hBS.trans hS₀)
    · exact hS₁
  have nce : ∀ b, IsOpen ((Subtype.val : frontier R → X) ⁻¹' marks b) := by
    intro b
    cases b
    · exact hopen
    · exact bkR
  have kqJ : Disjoint (marks false) (marks true) :=
    hdis.mono_left ((cM3 A).trans hBS)
  obtain ⟨L,_,_,r,C,s0,st,hs0,hreach,k,original,hk,hki,hkv,apy,hnon,kZ⟩ :=
    aciS O he marks hmarks kqJ
      g f hg hgf hmark anv
  obtain ⟨At⟩ := aci2
    k original hk hki hkv apy hnon kZ
  obtain ⟨A0⟩ := At.aci3 hreach he hmarks nce kqJ
  obtain ⟨j0,hj0,hji0,_,hv0,hp0,hm0,hn0⟩ := A0.aci5 hs0
  refine ⟨B,hBS,A,j,hcB,gdU,hj,aOM,hopen,lP,retract,hret,?_⟩
  exact aciQ j0 A0.original hj0 hji0 hv0 hp0 hm0 hn0
end PoincareMT.aY.aqa
end
