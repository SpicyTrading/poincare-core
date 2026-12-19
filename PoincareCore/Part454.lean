/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Preorder.Finite
import PoincareCore.Part453
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => BorelSpace
local notation:max "Qi" => NormedAddCommGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qd (Qc ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "Strip" => preimage (fun p : aW => p 1) (Ioo (0 : ℝ) 1)
theorem ugq
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9)
    (hp1 : Function.Periodic agM c9)
    (a0y : aKM P ad9 time)
    (A0 : agw (P.flow.metric time) ad9 agM)
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < auxiliary) :
    let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
    let c1 := anB Q (Q.circle.quotient delta) ∘ agM
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ eps : ℝ, 0 < eps →
      ∃ r : ℝ, r ∈ Icc lo hi ∧
      ∃ aie ajd : aZI,
        ContDiff ℝ 1 aie.map ∧ ContDiff ℝ 1 ajd.map ∧
        StrictMono aie.map ∧ StrictMono ajd.map ∧
        (∀ x : ℝ, 0 < deriv aie.map x) ∧ (∀ x : ℝ, 0 < deriv ajd.map x) ∧
        ∃ B : agw (Q.flow.metric time) (c0 ∘ aie.map) (c1 ∘ ajd.map),
          ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 B.map Strip ∧
          IntegrableOn (fun p => (r * xZ (Q.flow.metric time) B.map p 0 0 +
            r⁻¹ * xZ (Q.flow.metric time) B.map p 1 1) / 2) pJ ∧
          cav (Q.flow.metric time) B r <
            aMt (Q.flow.metric time) c0 c1 + eps := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
  let c1 := anB Q (Q.circle.quotient delta) ∘ agM
  have hc0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 1 c0 :=
    ((csI Q _).of_le (by simp)).comp
      (axj.of_le (by norm_num))
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 1 c1 :=
    ((csI Q _).of_le (by simp)).comp
      (aTx.of_le (by norm_num))
  have bO1 : Function.Periodic c0 c9 :=
    fun x => congrArg (anB Q (Q.circle.quotient 0)) (hp0 x)
  have bLF : Function.Periodic c1 c9 :=
    fun x => congrArg (anB Q (Q.circle.quotient delta)) (hp1 x)
  have hdisjoint : Disjoint (range c0) (range c1) :=
    ugp Q ad9 agM hdelta cQ
  obtain ⟨seed, -⟩ := juI Q time A0 delta
  obtain ⟨beta, aam, jG⟩ := ugr
    (Q.flow.metric time) hc0 hc1 bO1 bLF hdisjoint
  let level := aMt (Q.flow.metric time) c0 c1 + 1
  have oW : 0 < level := by
    dsimp only [level]
    linarith [otO seed]
  let lo := beta / level
  let hi := (2 * c9 * level) / circumference ^ 2
  have hlo : 0 < lo := div_pos aam oW
  have dms (eps : ℝ) (oQ : 0 < eps) :
      ∃ r : ℝ, r ∈ Icc lo hi ∧
      ∃ aie ajd : aZI,
        ContDiff ℝ 1 aie.map ∧ ContDiff ℝ 1 ajd.map ∧
        StrictMono aie.map ∧ StrictMono ajd.map ∧
        (∀ x : ℝ, 0 < deriv aie.map x) ∧ (∀ x : ℝ, 0 < deriv ajd.map x) ∧
        ∃ B : agw (Q.flow.metric time) (c0 ∘ aie.map) (c1 ∘ ajd.map),
          ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 B.map Strip ∧
          IntegrableOn (fun p => (r * xZ (Q.flow.metric time) B.map p 0 0 +
            r⁻¹ * xZ (Q.flow.metric time) B.map p 1 1) / 2) pJ ∧
          cav (Q.flow.metric time) B r <
            aMt (Q.flow.metric time) c0 c1 + eps := by
    have zL : 0 < min eps 1 := lt_min oQ zero_lt_one
    obtain ⟨A, hA⟩ := otP seed (half_pos zL)
    obtain ⟨r, hr, aie, ajd, hs0, hs1, hm0, hm1, hd0, hd1, B, hB, hBI, hBE⟩ :=
      agK.ugs A hc0 hc1 (half_pos zL)
    have hE : cav (Q.flow.metric time) B r <
        aMt (Q.flow.metric time) c0 c1 + min eps 1 := by linarith
    have hbelow : cav (Q.flow.metric time) B r < level :=
      hE.trans_le (add_le_add le_rfl (min_le_right eps 1))
    have hl : lo ≤ r := by
      apply (div_le_iff₀ oW).mpr
      have ugt := (jG aie ajd hs0 hs1 B r hr).trans hbelow.le
      have hh := mul_le_mul_of_nonneg_right ugt hr.le
      have heq : beta * r⁻¹ * r = beta := by field_simp
      rw [heq] at hh
      simpa only [mul_comm] using hh
    have hu : r ≤ hi := ugu
      P Q time ad9 axj hp0 a0y (Q.circle.quotient 0) aie B hB hr hbelow.le
    refine ⟨r, ⟨hl, hu⟩, aie, ajd, hs0, hs1, hm0, hm1, hd0, hd1, B, hB, hBI, ?_⟩
    exact hE.trans_le (add_le_add le_rfl (min_le_left eps 1))
  obtain ⟨r, hr, -⟩ := dms 1 zero_lt_one
  exact ⟨lo, hi, hlo, hr.1.trans hr.2, dms⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
theorem jxL
    {n : ℕ} (F : Fin n → Qa d6 d6)
    (lo : Fin n → ℝ → ℝ) (a b ua wa ub wb ra rb : Fin n → ℝ)
    (B : ∀ i, ajc (F i) (lo i) (a i) (b i)
      (ua i) (wa i) (ub i) (wb i) (ra i) (rb i))
    (cut : Fin (n + 1) → Set d6)
    (hleft : ∀ i, (B i).akV = cut i.castSucc)
    (hright : ∀ i, (B i).ajW = cut i.succ)
    (hsep : ∀ i j : Fin n, i.succ < j.castSucc → Disjoint (B i).carrier (B j).carrier)
    (hadj : ∀ i j : Fin n, i.succ = j.castSucc →
      (B i).carrier ∩ (B j).carrier = cut i.succ) :
    ∀ (p q : (i : Fin n) × (Fin (B i).interface.count × Bool)), p ≠ q →
      aqX
        ((B p.1).adI p.2) ((B q.1).adI q.2)
        ((B p.1).aa5 p.2) ((B q.1).aa5 q.2) := by
  have aj4 (i j : Fin n) (hij : i < j)
      (p : Fin (B i).interface.count × Bool) (q : Fin (B j).interface.count × Bool) :
      aqX ((B i).adI p)
        ((B j).adI q) ((B i).aa5 p) ((B j).aa5 q) := by
    by_cases hnext : i.succ = j.castSucc
    · apply lfq (B i) (B j) true false
      · simpa [(B i).aVu, hright] using hadj i j hnext
      · simp [(B i).aVu, (B j).aVu, hright, hleft, hnext]
    · have o8 : i.succ < j.castSucc := by
        apply Fin.mk_lt_mk.mpr
        have hlt : i.val < j.val := hij
        have hne : i.val + 1 ≠ j.val := fun h => hnext (Fin.ext h)
        omega
      apply aqX.disjoint
      rw [← (B i).aLP, ← (B j).aLP]
      exact (hsep i j o8).mono (fun _ hx => mem_iUnion.mpr ⟨p, hx⟩)
        (fun _ hx => mem_iUnion.mpr ⟨q, hx⟩)
  rintro ⟨i, p⟩ ⟨j, q⟩ hpq
  by_cases hij : i = j
  · subst j
    exact lfr (B i) p q
      (fun h => hpq (h ▸ rfl))
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact aj4 i j hlt p q
    · exact (aj4 j i hgt q p).symm
theorem lgO
    {I : Type*} (F : I → Qa Plane d6)
    (b : I → AffineBasis (Fin 3) ℝ Plane)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (aXV : ∀ i j, i ≠ j → aqX (F i) (F j) (b i) (b j))
    (M : I → vE)
    (hsupport : ∀ i, (M i).tobzA.support = convexHull ℝ (range (b i))) :
    (∀ (p q : (i : I) × (M i).Triangle), p ≠ q →
      aqX (F p.1) (F q.1)
        (acE (M p.1) p.2) (acE (M q.1) q.2)) ∧
    (⋃ p : (i : I) × (M i).Triangle,
      F p.1 '' convexHull ℝ (range (acE (M p.1) p.2))) =
        ⋃ i, F i '' convexHull ℝ (range (b i)) := by
  have aGe (i : I) (t : (M i).Triangle) :
      convexHull ℝ (range (acE (M i) t)) ⊆ convexHull ℝ (range (b i)) := by
    rw [← hsupport]
    exact aMZ (M i) t
  constructor
  · rintro ⟨i, t⟩ ⟨j, u⟩ hne
    by_cases hij : i = j
    · subst j
      apply jys (M i) (F i)
      · rw [hsupport]
        exact hsource i
      · exact fun h => hne (Sigma.ext rfl (heq_of_eq h))
    · exact jxR (F i) (F j) (b i) (b j)
        (acE (M i) t) (acE (M j) u)
        (hsource i) (hsource j) (aGe i t) (aGe j u) (aXV i j hij)
  · ext x
    constructor
    · rintro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨p.1, image_mono (aGe p.1 p.2) hp⟩
    · rintro hx
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hx
      rw [← hsupport i] at hz
      rw [vE.toPlaneComplex_support] at hz
      obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
      apply mem_iUnion.mpr
      refine ⟨⟨i, ⟨t, ht⟩⟩, z, ?_, hzx⟩
      simpa only [aJD] using hzt
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
theorem uNb
    {S T : vE} (hST : S.tobzA.caI T.tobzA)
    (s : S.Triangle) :
    ∃ t : T.Triangle,
      convexHull ℝ (range (acE S s)) ⊆
        convexHull ℝ (range (acE T t)) := by
  have hs : s.1 ∈ S.tobzA.bxK := S.cPp.mpr
    ⟨Finset.card_pos.mp (by rw [S.bkc _ s.2]; omega), s.1, s.2, subset_rfl⟩
  obtain ⟨q, hq, hsq⟩ := hST.2 s.1 hs
  obtain ⟨_, t, ht, hqt⟩ := T.cPp.mp hq
  refine ⟨⟨t, ht⟩, ?_⟩
  rw [aJD, aJD]
  exact hsq.trans (convexHull_mono (image_mono hqt))
theorem jxW
    {S T : vE} (hST : S.tobzA.caI T.tobzA)
    (F : Qa Plane d6)
    (b : AffineBasis (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (kS : ∀ t : T.Triangle, aqX
      (OpenPartialHomeomorph.refl d6) F (acE T t) b) :
    ∀ s : S.Triangle, aqX
      (OpenPartialHomeomorph.refl d6) F (acE S s) b := by
  intro s
  obtain ⟨t, ht⟩ := uNb hST s
  exact jxR _ F (acE T t) b
    (acE S s) b (subset_univ _) hsource ht (Subset.refl _) (kS t)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT
theorem lcL
    (ell : d6 →L[ℝ] ℝ) (hell : ell ≠ 0) :
    volume {w : d6 | ell w = 0} = 0 := by
  change volume (LinearMap.ker ell.toLinearMap : Set d6) = 0
  apply Measure.addHaar_submodule
  rw [Ne, LinearMap.ker_eq_top]
  intro hzero
  apply hell
  ext w
  exact congrArg (fun L : d6 →ₗ[ℝ] ℝ => L w) hzero
theorem uIv
    {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 d6) (q : d6)
    (ell : d6 →L[ℝ] ℝ) (hell : ell ≠ 0)
    (x y : I → d6) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hangle : ∀ i, g.agT q (x i) (y i) ∈ Ioo (0 : ℝ) Real.pi)
    (kH : ∀ (i : I) (a c : ℝ), 0 < a → 0 < c → 0 < ell (a • x i + c • y i))
    (asY : ∀ᵐ w : d6, 0 < ell w →
      ∃! i, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i) :
    (∑ i, g.agT q (x i) (y i)) = Real.pi := by
  let C (i : I) (w : d6) :=
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i
  let X : I ⊕ I → d6 := Sum.elim x (fun i => -x i)
  let Y : I ⊕ I → d6 := Sum.elim y (fun i => -y i)
  let D (i : I ⊕ I) (w : d6) :=
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • X i + c • Y i
  have mo {i : I} {w : d6} (hw : C i w) : 0 < ell w := by
    obtain ⟨a, c, ha, hc, rfl⟩ := hw
    exact kH i a c ha hc
  have hneg (i : I) (w : d6) : D (Sum.inr i) w ↔ C i (-w) := by
    constructor
    · rintro ⟨a, c, ha, hc, hw⟩
      refine ⟨a, c, ha, hc, ?_⟩
      simpa only [X, Y, Sum.elim_inr, smul_neg, neg_add_rev, neg_neg, add_comm]
        using congrArg Neg.neg hw
    · rintro ⟨a, c, ha, hc, hw⟩
      refine ⟨a, c, ha, hc, ?_⟩
      simpa only [X, Y, Sum.elim_inr, smul_neg, neg_add_rev, neg_neg, add_comm]
        using congrArg Neg.neg hw
  have w8 : ∀ᵐ w : d6, ell w ≠ 0 := by
    simpa only [ae_iff, not_not] using lcL ell hell
  have uIw := (Measure.measurePreserving_neg
    (volume : Measure d6)).quasiMeasurePreserving.ae asY
  have kL : ∀ᵐ w : d6, ∃! i, D i w := by
    filter_upwards [w8, asY, uIw] with w hw hp hn
    rcases lt_or_gt_of_ne hw with abH | erO
    · have aec : 0 < ell (-w) := by simpa only [map_neg] using neg_pos.mpr abH
      obtain ⟨i, hi, huniq⟩ := hn aec
      refine ⟨Sum.inr i, (hneg i w).mpr hi, ?_⟩
      intro j hj
      cases j with
      | inl j =>
        have hpos := mo hj
        exact False.elim (not_lt_of_ge abH.le hpos)
      | inr j => exact congrArg Sum.inr (huniq j ((hneg j w).mp hj))
    · obtain ⟨i, hi, huniq⟩ := hp erO
      refine ⟨Sum.inl i, hi, ?_⟩
      intro j hj
      cases j with
      | inl j => exact congrArg Sum.inl (huniq j hj)
      | inr j =>
        have hpos := mo ((hneg j w).mp hj)
        rw [map_neg] at hpos
        linarith
  have hsum := lcn g q X Y
    (fun i => by cases i with
      | inl i => exact hx i
      | inr i => exact neg_ne_zero.mpr (hx i))
    (fun i => by cases i with
      | inl i => exact hy i
      | inr i => exact neg_ne_zero.mpr (hy i))
    (fun i => by cases i with
      | inl i => exact hangle i
      | inr i => simpa only [X, Y, Sum.elim_inr, g.jlS] using hangle i)
    kL
  simp only [Fintype.sum_sum_type, X, Y, Sum.elim_inl, Sum.elim_inr,
    g.jlS] at hsum
  linarith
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
theorem h9r
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qa d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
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
    (hq : q.1 ∈ interior (⋃ i, (face i).carrier)) :
    avo g F b q.1 = 2 * Real.pi := by
  classical
  let J := {i : I // q.1 ∈ (face i).carrier}
  have aij (i : J) : ∃! k : Fin 3, F i.1 (b i.1 k) = q.1 :=
    (jlq face F b hsource o7 fq hinj hinter q i.1).mp i.2
  choose k hk ibe using aij
  let c (i : J) := (b i.1).reindex (Equiv.swap 0 (k i))
  have hrange (i : J) : range (c i) = range (b i.1) := by
    exact (Equiv.swap 0 (k i)).symm.surjective.range_comp (b i.1)
  have agu (i : J) : F i.1 (c i 0) = q.1 := by
    simpa only [c, AffineBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left] using hk i
  have iJ : ∀ᶠ z in 𝓝 q.1, ∀ i, z ∈ (face i).carrier → q.1 ∈ (face i).carrier := by
    rw [eventually_all]
    intro i
    by_cases hi : q.1 ∈ (face i).carrier
    · exact Eventually.of_forall (fun _ _ => hi)
    · filter_upwards [(face i).fF9.isClosed.isOpen_compl.mem_nhds hi] with z hz
      exact fun hm => False.elim (hz hm)
  have ab8 : q.1 ∈ interior (⋃ i : J, F i.1 '' convexHull ℝ (range (c i))) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [mem_interior_iff_mem_nhds.mp hq, iJ] with z hz dm9
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨⟨i, dm9 i hi⟩, ?_⟩
    rwa [hrange, ← o7]
  have hsum := uIs g
    (fun i : J => F i.1) c (fun i => hF i.1) (fun i => hFi i.1)
    (fun i => by rw [hrange]; exact hsource i.1)
    (fun i j hij => by
      rw [hrange, hrange, ← o7, ← o7]
      exact cW i.1 j.1 (fun heq => hij (Subtype.ext heq)))
    q.1 agu ab8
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
  have hzero (i : {i : I // ¬ q.1 ∈ (face i).carrier}) : term i.1 = 0 := by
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
    Finset.sum_eq_zero (fun i _ => hzero i)
  rw [hs0, add_zero] at hsplit
  have lg6 : (∑ i : J, term i.1) = 2 * Real.pi := by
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
open Set Filter MeasureTheory MeasureTheory.Measure InnerProductGeometry
open scoped ENNReal Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem uDg (x y : ℂ) :
    Convex ℝ {z : ℂ | ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • x + c • y} := by
  let L : (ℝ × ℝ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y
  have heq : {z : ℂ | ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • x + c • y} =
      L '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext z
    constructor
    · rintro ⟨a, c, ha, hc, hz⟩
      exact ⟨(a, c), ⟨ha, hc⟩, hz.symm⟩
    · rintro ⟨⟨a, c⟩, ⟨ha, hc⟩, hz⟩
      exact ⟨a, c, ha, hc, hz.symm⟩
  rw [heq]
  exact ((convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))).linear_image L.toLinearMap
private theorem uDh
    {I : Type*} [Fintype I] (x y : I → ℂ) (u v : ℂ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hangle : ∀ i, angle (x i) (y i) ∈ Ioo (0 : ℝ) Real.pi)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : angle u v ∈ Ioo (0 : ℝ) Real.pi)
    (asY : ∀ᵐ z : ℂ,
      ((∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • u + c • v) →
        ∃! i, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • x i + c • y i) ∧
      (∀ i, (∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • x i + c • y i) →
        ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • u + c • v)) :
    (∑ i, angle (x i) (y i)) = angle u v := by
  classical
  let C (x y : ℂ) : Set ℂ := {z | ‖z‖ < 1 ∧
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • x + c • y}
  have hconv (x y : ℂ) : Convex ℝ (C x y) := by
    have heq : C x y = Metric.ball (0 : ℂ) 1 ∩
        {z | ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • x + c • y} := by
      ext z
      simp only [C, mem_ofPred_eq, mem_inter_iff, Metric.mem_ball, dist_zero_right]
    rw [heq]
    exact (convex_ball (0 : ℂ) 1).inter (uDg x y)
  have hdisj : Pairwise (fun i j => AEDisjoint volume (C (x i) (y i)) (C (x j) (y j))) := by
    intro i j hij
    rw [AEDisjoint]
    apply measure_mono_null_ae
    · filter_upwards [asY] with z hz hboth
      obtain ⟨k, _, hk⟩ := hz.1 (hz.2 i hboth.1.2)
      exact (hij ((hk i hboth.1.2).trans (hk j hboth.2.2).symm)).elim
    · exact measure_empty
  have hcover : (⋃ i, C (x i) (y i)) =ᵐ[volume] C u v := by
    filter_upwards [asY] with z hz
    apply propext
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨hi.1, hz.2 i hi.2⟩
    · intro h
      obtain ⟨i, hi, _⟩ := hz.1 h.2
      exact mem_iUnion.mpr ⟨i, h.1, hi⟩
  have hsum : (∑ i, volume (C (x i) (y i))) = volume (C u v) := by
    calc
      _ = volume (⋃ i, C (x i) (y i)) := by
        symm
        simpa only [tsum_fintype] using measure_iUnion₀ hdisj
          (fun i => (hconv (x i) (y i)).nullMeasurableSet volume)
      _ = _ := measure_congr hcover
  have aeW (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
      (hxy : angle x y ∈ Ioo (0 : ℝ) Real.pi) :
      volume (C x y) = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (angle x y) := by
    simpa only [one_pow] using oDG
      (by norm_num : (0 : ℝ) < 1) hx hy hxy
  simp_rw [aeW _ _ (hx _) (hy _) (hangle _)] at hsum
  rw [aeW u v hu hv huv, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hangle i).1.le)] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  have hnonneg : 0 ≤ ∑ i, angle (x i) (y i) :=
    Finset.sum_nonneg (fun i _ => (hangle i).1.le)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal huv.1.le] at hreal
  linarith
theorem uDi
    {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 d6) (q : d6)
    (x y : I → d6) (u v : d6)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hangle : ∀ i, g.agT q (x i) (y i) ∈ Ioo (0 : ℝ) Real.pi)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : g.agT q u v ∈ Ioo (0 : ℝ) Real.pi)
    (asY : ∀ᵐ w : d6,
      ((∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • u + c • v) →
        ∃! i, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i) ∧
      (∀ i, (∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i) →
        ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • u + c • v)) :
    (∑ i, g.agT q (x i) (y i)) = g.agT q u v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : d6 → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (TangentSpace (𝓡 2) q) = 2 := finrank_euclideanSpace_fin
  let B := (g.orthonormalBasis q).reindex (finCongr hd)
  let J := B.repr.trans Complex.orthonormalBasisOneI.repr.symm
  let L : d6 ≃ₗ[ℝ] ℂ := J.toLinearEquiv
  have lcl (v w : d6) : angle (L v) (L w) = g.agT q v w :=
    (J.toLinearIsometry.angle_map v w).trans (jl4 g q v w).symm
  let E : d6 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let T : ℂ ≃L[ℝ] ℂ := L.symm.toContinuousLinearEquiv.trans E.toContinuousLinearEquiv
  have hT : QuasiMeasurePreserving T volume volume :=
    LinearMap.quasiMeasurePreserving volume T.toLinearEquiv.toLinearMap
      T.toLinearEquiv.isUnit_det'.ne_zero
  have bs7 : QuasiMeasurePreserving (fun z : ℂ => L.symm z) volume volume := by
    have hE : MeasurePreserving E.symm volume volume :=
      Complex.orthonormalBasisOneI.measurePreserving_repr
    have h := hE.quasiMeasurePreserving.comp hT
    have heq : E.symm ∘ T = fun z : ℂ => L.symm z := by
      funext z
      exact E.symm_apply_apply (L.symm z)
    rw [heq] at h
    convert h using 1
  have hcone (z : ℂ) (v w : d6) :
      (∃ a c : ℝ, 0 < a ∧ 0 < c ∧ L.symm z = a • v + c • w) ↔
        ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ z = a • L v + c • L w := by
    constructor
    · rintro ⟨a, c, ha, hc, heq⟩
      refine ⟨a, c, ha, hc, ?_⟩
      simpa only [L.apply_symm_apply, map_add, map_smul] using congrArg L heq
    · rintro ⟨a, c, ha, hc, heq⟩
      refine ⟨a, c, ha, hc, ?_⟩
      rw [heq, map_add, map_smul, map_smul, L.symm_apply_apply, L.symm_apply_apply]
  have bKX := bs7.ae asY
  simp only [hcone] at bKX
  have hne {w : d6} (hw : w ≠ 0) : L w ≠ 0 :=
    fun h => hw (L.injective (h.trans L.map_zero.symm))
  have hsum := uDh (fun i => L (x i)) (fun i => L (y i)) (L u) (L v)
    (fun i => hne (hx i)) (fun i => hne (hy i))
    (fun i => by simpa only [lcl] using hangle i)
    (hne hu) (hne hv) (by simpa only [lcl] using huv) bKX
  simpa only [lcl] using hsum
theorem uDj
    {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 d6) (q : d6)
    (x y : I → d6) (u v : d6)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hangle : ∀ i, g.agT q (x i) (y i) ∈ Ioo (0 : ℝ) Real.pi)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : g.agT q u v ∈ Ioo (0 : ℝ) Real.pi)
    (asY : ∀ᵐ w : d6,
      ((¬ ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • u + c • v) →
        ∃! i, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i) ∧
      (∀ i, (∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i) →
        ¬ ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • u + c • v)) :
    (∑ i, g.agT q (x i) (y i)) = 2 * Real.pi - g.agT q u v := by
  classical
  let X : I ⊕ Unit → d6 := Sum.elim x (fun _ => u)
  let Y : I ⊕ Unit → d6 := Sum.elim y (fun _ => v)
  have kL : ∀ᵐ w : d6, ∃! i, ∃ a c : ℝ,
      0 < a ∧ 0 < c ∧ w = a • X i + c • Y i := by
    filter_upwards [asY] with w hw
    by_cases hcone : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • u + c • v
    · refine ⟨Sum.inr (), hcone, ?_⟩
      intro j hj
      cases j with
      | inl j => exact False.elim (hw.2 j hj hcone)
      | inr j => cases j; rfl
    · obtain ⟨i, hi, huniq⟩ := hw.1 hcone
      refine ⟨Sum.inl i, hi, ?_⟩
      intro j hj
      cases j with
      | inl j => exact congrArg Sum.inl (huniq j hj)
      | inr j => exact False.elim (hcone hj)
  have hsum := lcn g q X Y
    (fun i => by cases i with | inl i => exact hx i | inr _ => exact hu)
    (fun i => by cases i with | inl i => exact hy i | inr _ => exact hv)
    (fun i => by cases i with | inl i => exact hangle i | inr _ => exact huv) kL
  simp only [Fintype.sum_sum_type, X, Y, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique] at hsum
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT
namespace bFA
theorem fLM
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T : Bool → ℝ} {S : ℝ} {U : Set d6}
    (C : bFA gamma sigma T S U) (e : Bool) :
    (fun t : ℝ => C.chart e (0, t * C.radius e)) '' Icc 0 1 ∪
      (fun t : ℝ => C.chart e (t * C.radius e, 0)) '' Icc 0 1 ⊆ frontier U := by
  have u7 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t * C.radius e ∈ Icc 0 (C.radius e) :=
    ⟨mul_nonneg ht.1 (C.radius_pos e).le, mul_le_of_le_one_left (C.radius_pos e).le ht.2⟩
  have hsource (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (t * C.radius e, 0) ∈ (C.chart e).source ∧
        (0, t * C.radius e) ∈ (C.chart e).source := by
    simpa only [awP, if_true, Prod.fst_zero, Prod.snd_zero,
      zero_add, one_mul, add_zero] using C.d7g e (true, true) _ (u7 t ht)
  rintro p (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact (C.iau e _ (hsource t ht).2).2 (Or.inl ⟨rfl, (u7 t ht).1⟩)
  · exact (C.iau e _ (hsource t ht).1).2 (Or.inr ⟨(u7 t ht).1, rfl⟩)
end bFA
namespace bWM
variable {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
  {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
  {C : bFA gamma sigma T S U}
  (D : bWM C b)
def piece : Bool ⊕ D.bPf → Set d6
  | .inl e => C.carrier e
  | .inr i => (D.awF i).rE.carrier
theorem dQt : (⋃ i, D.piece i) = D.carrier := by
  have h : (⋃ i, D.piece i) =
      (C.carrier false ∪ C.carrier true) ∪ ⋃ i, (D.awF i).rE.carrier := by
    ext p
    simp only [piece, mem_iUnion, Sum.exists, Bool.exists_bool, mem_union]
  rw [h, D.fLN]
  exact (union_assoc _ _ _).symm
theorem dQu (i : Bool ⊕ D.bPf) : Qe (D.piece i) := by
  cases i with
  | inl e => exact C.compact e
  | inr i => exact isCompact_iUnion fun j => ((D.awF i).rE.face j).gvA
theorem lfm (i : Bool ⊕ D.bPf) : D.piece i ⊆ closure U := by
  cases i with
  | inl e => exact C.occupied e
  | inr i => exact (D.iav i).trans D.occupied
theorem lfn
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) :
    ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧ ∀ i,
        frontier (D.piece i) ⊆ frontier U ∪ ⋃ l ∈ lines, {z | l z = 0} := by
  have hlocal (i : Bool ⊕ D.bPf) :
      ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
        (∀ l ∈ lines, Function.Surjective l) ∧
          frontier (D.piece i) \ frontier U ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
    cases i with
    | inl e =>
      obtain ⟨_, _, lines, aRR, hcap⟩ := lcN
        (C.radius_pos e) (C.chart e) (C.cap e) (C.positive e)
        (C.erR e) (C.erS e) (C.cHO e)
        (C.dQv e) (C.dQw e) (C.erT e) (C.erU e)
        (C.fLM e)
      exact ⟨lines, aRR, fun _ hp => (hcap hp.1).resolve_left hp.2⟩
    | inr i =>
      obtain ⟨lines, aRR, sW⟩ := iaw
        (D.awF i).frame (D.awF i).rE
      exact ⟨lines, aRR, fun _ hp =>
        (sW hp.1).resolve_left (fun h => hp.2 (D.iax cW i h))⟩
  obtain ⟨lines, aRR, hsub⟩ := Poincare.Topology.Plane.gvZ
    (fun i => frontier (D.piece i) \ frontier U) hlocal
  refine ⟨lines, aRR, ?_⟩
  intro i p hp
  by_cases h : p ∈ frontier U
  · exact Or.inl h
  · exact Or.inr (hsub (mem_iUnion.mpr ⟨i, hp, h⟩))
open Classical in
theorem lfo (hU : IsOpen U) (hcompact : Qe (closure U))
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) :
    ∃ (lines : List (d6 →ᵃ[ℝ] ℝ)) (core : vE),
      (∀ l ∈ lines, Function.Surjective l) ∧
      (∀ i, frontier (D.piece i) ⊆ frontier U ∪ ⋃ l ∈ lines, {z | l z = 0}) ∧
      core.tobzA.support = closure (U \ D.carrier) ∧
      core.tobzA.support ⊆ U ∧
      closure U = D.carrier ∪ core.tobzA.support ∧
      (∀ i, core.tobzA.support ∩ D.piece i ⊆
        frontier (D.piece i) ∩ ⋃ l ∈ lines, {z | l z = 0}) ∧
      ∃ (basis : AffineBasis (Fin 3) ℝ Plane) (cuts : List (Plane →ᵃ[ℝ] ℝ))
        (P : Finset ((vE.single basis basis.ind).ac7 cuts).Vertex → Prop),
        core = ((vE.single basis basis.ind).ac7 cuts).amV P ∧
        core.tobzA.support ⊆ interior (convexHull ℝ (range basis)) := by
  obtain ⟨lines, aRR, iay⟩ := D.lfn cW
  have lC : ∀ i, frontier (D.piece i) ⊆ frontier U ∪
      (chartAt d6 (0 : d6)) ⁻¹'
        (⋃ l ∈ lines, {z | l z = 0}) := by
    intro i
    simpa using iay i
  have hcover : ∀ p ∈ closure U ∩ frontier U, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ ⋃ i, D.piece i := by
    rw [D.dQt]
    exact fun p hp => D.iaz cW p hp.2
  obtain ⟨core, lP, _, _, lU, aMW, kS, fLO⟩ :=
    iaA (0 : d6)
      hU hcompact (by intro p _; simp) D.piece (fun i => (D.dQu i).isClosed)
      D.lfm (Subset.refl (frontier U)) lines aRR lC hcover
  refine ⟨lines, core, aRR, iay, ?_, ?_, ?_, ?_, fLO⟩
  · simpa only [D.dQt, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      image_id] using lP
  · simpa using lU
  · simpa [D.dQt] using aMW
  · intro i
    simpa using kS i
end bWM
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
namespace PoincareMT
namespace dam
theorem lgB
    {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
    {U : Set d6} {C : cHK alpha beta A B U}
    {corner : Bool → J} {sigma : ℝ → d6} {T : ℝ}
    (D : dam C corner sigma T) (i : Fin D.chain.count) :
    (D.chain.rE i).akz ⊆ sigma '' Icc 0 T := by
  apply (D.chain.gv3 i).trans
  have kL : (fun t => sigma (if D.reversed then T - t else t)) '' Icc 0 T =
      sigma '' Icc 0 T := by
    cases D.reversed
    · rfl
    · change (sigma ∘ fun t => T - t) '' Icc 0 T = _
      rw [image_comp, image_const_sub_Icc]
      simp only [sub_self, sub_zero]
  apply Subset.trans (image_mono (Icc_subset_Icc (C.radius_pos _).le
    (sub_le_self _ (C.radius_pos _).le)))
  exact kL.subset
end dam
namespace b0U
variable {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
  {C : dQC base alpha beta D A B U} (P : b0U C)
abbrev bPf := Fin P.bWN.chain.count ⊕
  (Fin P.a7B.chain.count ⊕ Fin P.a7C.chain.count)
def awF : P.bPf → bWH
  | .inl i => .bx6 P.bWN.chain i
  | .inr (.inl i) => .bx6 P.a7B.chain i
  | .inr (.inr i) => .bx6 P.a7C.chain i
theorem fLN : (⋃ i, (P.awF i).rE.carrier) =
    P.bWN.bands ∪ (P.a7B.bands ∪ P.a7C.bands) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rcases i with i | (i | i)
    · exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
    · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨i, hi⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, hi⟩))
  · rintro (hp | (hp | hp))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨.inr (.inl i), hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨.inr (.inr i), hi⟩
theorem iav (i : P.bPf) : (P.awF i).rE.carrier ⊆ P.carrier := by
  intro p hp
  apply Or.inr
  rw [← P.fLN]
  exact mem_iUnion.mpr ⟨i, hp⟩
theorem iax
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (i : P.bPf) : (P.awF i).rE.akz ⊆ frontier U := by
  rw [cW]
  rcases i with i | (i | i)
  · exact (P.bWN.lgB i).trans subset_union_left
  · exact (P.a7B.lgB i).trans
      (subset_union_left.trans subset_union_right)
  · exact (P.a7C.lgB i).trans
      (subset_union_right.trans subset_union_right)
end b0U
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
theorem lCR
    (P : a6Q.{u}) (lP : imT.{u}) :
    ∃ atS : ℝ, 0 < atS ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ atS →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qd (Qc ℝ (Fin 3)) M]
            [Qg (𝓡 3) ∞ M] [Qf M] [Qh M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
            (K : oz 3 M),
            ¬ Qe (univ : Set M) → bTx K 0 →
            ∃ cap : nJ (K.flow.metric 0),
              cap.epsilon = epsilon ∧ cap.aan = C ∧
              cap.connection = K.flow.connection 0 ∧
              ∀ x : M, x ∉ cap.core →
                ∃ N : amh K 0 epsilon, N.center = x := by
  obtain ⟨fSz, imU, _, aMn⟩ := paJ P lP
  obtain ⟨gCL, af6, cQ, hbounds⟩ := pbd P
  refine ⟨gCL, af6, ?_⟩
  intro epsilon hepsilon hest
  have aZV : epsilon ≤ 1 / 200 := hest.trans cQ
  obtain ⟨a2X, hd₀, lC7, apj⟩ :=
    pbj.{u} hepsilon aZV
  let delta := min a2X fSz
  have hd : 0 < delta := lt_min hd₀ imU
  have fSH : delta ≤ a2X := min_le_left _ _
  have v8f : delta ≤ fSz := min_le_right _ _
  have hde : delta ≤ epsilon := (fSH.trans lC7).trans (by linarith)
  obtain ⟨D, R, _, hD, hDR, _, cbC⟩ := aMn delta hd v8f
  obtain ⟨C, hC, hbound⟩ := hbounds R (by linarith)
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp mo
  obtain ⟨S, G, _, _⟩ := cbC K amp mo
  obtain ⟨H⟩ := apj G fSH
  have B := hbound K S H amp hest
  let cap := H.dTc aZV hC B
  refine ⟨cap, rfl, rfl, rfl, ?_⟩
  intro x hx
  exact cJb.im6 (G := G) hde (by linarith) x hx
theorem v8g
    (P : aJL.{u}) (lP : pbk P) :
    ∃ atS : ℝ, 0 < atS ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ atS →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qd (Qc ℝ (Fin 3)) M]
            [Qg (𝓡 3) ∞ M] [Qf M] [Qh M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
            (K : oz 3 M),
            ¬ Qe (univ : Set M) → bTx K 0 →
            ∃ cap : nJ (K.flow.metric 0),
              cap.epsilon = epsilon ∧ cap.aan = C ∧
              cap.connection = K.flow.connection 0 ∧
              ∀ x : M, x ∉ cap.core →
                ∃ N : amh K 0 epsilon, N.center = x := by
  exact lCR P.fjP lP
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
private abbrev ae3m
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) :
    ∀ k, (T k).aeb → ℝ :=
  fun k x => ((H.aAj T k).edist (H.aGj T k) x).toReal
def oVD
    (H : adv E)
    (T : ∀ k, aqf (H.segment k)) : Prop :=
  ∀ K tau : ℝ, 0 < tau -> ∀ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k x,
    (∀ y ∈ (H.aAj T k).ball x tau,
      (H.bCP T k).aF y ≤ K) ->
        (H.bCP T k).aah l x ≤ B
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  (H : adv E) (T : ∀ k, aqf (H.segment k))
  (A1 : ℝ) (k : ℕ) (U : Set (Qc ℝ (Fin 3))) (hU : IsOpen U)
  [Nonempty U] (e : U → H.aJJ T A1 k)
  (he : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
include he in
theorem jDc :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => (e x).val.val) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro x
  exact ((he x).comp (𝓡 3) (T k).aeb
    (c0U (H.aJJ T A1 k) (e x))).comp
      (𝓡 3) ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier
      (c0U (T k).aeb (e x).val)
variable (S : zS (E (k + H.shift)).flow
    (E (k + H.shift)).time epsilon)
  (R : btv (C := (E (k + H.shift)).flow.slice
      (E (k + H.shift)).time)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
  (w7 : ∀ x : U, (e x).val.val ∈ S.carrier)
  (tau : ℝ) (kB : 0 < tau)
  (ko : tau ≤ (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ * S.scale ^ 2 / 4)
def vkN :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    bY 3 U (Icc (-tau) 0) :=
  zS.loM S R
    ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩)
    (H.aez k) tau kB ko U hU (fun x : U => (e x).val.val)
    (H.jDc T A1 k U hU e he) w7
theorem vkO :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ (x : U) (v w : TangentSpace (𝓡 3) x),
      ((H.vkN T A1 k U hU e he S R w7
        tau kB ko).metric 0).inner x v w =
        (H.apK T A1 k).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro x v w
  let i₁ : H.aJJ T A1 k → (T k).aeb := Subtype.val
  let i₂ : (T k).aeb →
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier := Subtype.val
  have h₁ := c0U (H.aJJ T A1 k)
  have h₂ := c0U (T k).aeb
  have hderiv (z : TangentSpace (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (fun y : U => (e y).val.val) x z =
        mfderiv (𝓡 3) (𝓡 3) i₂ (i₁ (e x))
          (mfderiv (𝓡 3) (𝓡 3) i₁ (e x) (mfderiv (𝓡 3) (𝓡 3) e x z)) := by
    have fO := mfderiv_comp_apply x ((h₁ (e x)).mdifferentiableAt (by simp))
      ((he x).mdifferentiableAt (by simp)) z
    have kJ := mfderiv_comp_apply x ((h₂ (i₁ (e x))).mdifferentiableAt (by simp))
      (((he x).comp (𝓡 3) (T k).aeb (h₁ (e x))).mdifferentiableAt (by simp)) z
    exact kJ.trans (congrArg (mfderiv (𝓡 3) (𝓡 3) i₂ (i₁ (e x))) fO)
  change ((zS.loM S R _ _ tau kB ko
    U hU _ _ w7).metric 0).inner x v w = _
  rw [zS.vg5, hderiv, hderiv]
  rfl
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  (H : adv E)
theorem oUG (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (aSa : ℝ) (bhb : 0 < aSa)
    (hfloor : aSa ≤ Real.sqrt ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) * N.scale)
    {p : ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier}
    (hp : p ∈ N.carrier)
    (ju : |(N.dD p).2| ≤ 17 * N.epsilon⁻¹ / 24) :
    Qe (closure ((H.aBk k).ball p
      (aSa * N.epsilon⁻¹ / 200))) ∧
      closure ((H.aBk k).ball p (aSa * N.epsilon⁻¹ / 200)) ⊆
        {x | x ∈ N.carrier ∧ |(N.dD x).2| ≤ 3 * N.epsilon⁻¹ / 4} := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  let h := (N.dD p).2
  let w := N.epsilon⁻¹ / 48
  let R := (N.scale * Real.sqrt (1 - N.epsilon)) * w
  let K := N.cO '' (univ ×ˢ Icc (h - w) (h + w))
  have hQ : 0 < Q := H.aez k
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hw : 0 < w := div_pos hA (by norm_num)
  have hwA : w < N.epsilon⁻¹ - |(N.dD p).2| := by
    dsimp only [w]
    linarith only [ju, hA]
  have hlo : -N.epsilon⁻¹ < h - w := by
    dsimp only [h, w]
    linarith [(abs_le.mp ju).1]
  have hhi : h + w < N.epsilon⁻¹ := by
    dsimp only [h, w]
    linarith [(abs_le.mp ju).2]
  have hK : Qe K := N.cIn hlo hhi
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have xg : aSa / 2 ≤
      (Real.sqrt Q * N.scale) * Real.sqrt (1 - N.epsilon) := by
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul hfloor hroot (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (mul_nonneg (Real.sqrt_nonneg Q) N.iO.le)
  have aao : aSa * N.epsilon⁻¹ / 200 ≤ Real.sqrt Q * R := by
    have hm := mul_le_mul_of_nonneg_right xg hw.le
    dsimp only [R, w] at hm ⊢
    nlinarith only [hm, mul_pos bhb hA]
  have hball : (H.aBk k).ball p (Real.sqrt Q * R) =
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).ball p R := by
    have hh := M13.homothety_ball_image
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
      (H.aBk k) (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
      (M13.aNS _ Q hQ) p R
    simpa using hh.symm
  have bSx : (H.aBk k).ball p
      (aSa * N.epsilon⁻¹ / 200) ⊆ K := by
    intro x hx
    have hxR : x ∈ (H.aBk k).ball p (Real.sqrt Q * R) :=
      hx.trans_le (ENNReal.ofReal_le_ofReal aao)
    rw [hball] at hxR
    have hi := N.lpH hp hw hwA hxR
    exact ⟨N.dD x, ⟨mem_univ _, hi.2.1.le, hi.2.2.le⟩,
      N.aif hi.1⟩
  have hclosure := closure_minimal bSx hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure hclosure, hclosure.trans ?_⟩
  rintro x ⟨z, hz, rfl⟩
  have aVF : z ∈ N.acG :=
    ⟨mem_univ _, hlo.trans_le hz.2.1, hz.2.2.trans_lt hhi⟩
  refine ⟨N.acj aVF, ?_⟩
  rw [N.aib aVF]
  apply abs_le.mpr
  have hzl : h - w ≤ z.2 := hz.2.1
  have hzu : z.2 ≤ h + w := hz.2.2
  dsimp only [h, w] at hzl hzu
  constructor
  · linarith [(abs_le.mp ju).1]
  · linarith [(abs_le.mp ju).2]
variable (T : ∀ k, aqf (H.segment k)) (A1 : ℝ)
theorem vmo (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (aSa : ℝ) (bhb : 0 < aSa)
    (hfloor : aSa ≤ Real.sqrt ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) * N.scale)
    (abC : {x | x ∈ N.carrier ∧
        |(N.dD x).2| ≤ 3 * N.epsilon⁻¹ / 4} ⊆
      (Subtype.val : (T k).aeb →
        ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier) ''
          (H.aJJ T A1 k : Set (T k).aeb))
    (x : H.aJJ T A1 k)
    (hx : x.val.val ∈ N.carrier)
    (ju : |(N.dD x.val.val).2| ≤ 17 * N.epsilon⁻¹ / 24) :
    x ∈ baB (H.apK T A1 k) (aSa * N.epsilon⁻¹ / 200) := by
  obtain ⟨hcompact, hclosure⟩ :=
    H.oUG k N aSa bhb hfloor hx ju
  have eHp := oPv
    (H.aBk k) (T k).aeb (H.aJJ T A1 k) x
    hcompact (hclosure.trans abC)
  change IsCompact (closure ((H.apK T A1 k).ball x
    (aSa * N.epsilon⁻¹ / 200))) at eHp
  intro r hr
  apply eHp.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal hr.le)
theorem vl6 (hA1 : 0 < A1) (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (aSa : ℝ) (bhb : 0 < aSa)
    (hfloor : aSa ≤ Real.sqrt ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) * N.scale)
    (abC : {x | x ∈ N.carrier ∧
        |(N.dD x).2| ≤ 3 * N.epsilon⁻¹ / 4} ⊆
      (Subtype.val : (T k).aeb →
        ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier) ''
          (H.aJJ T A1 k : Set (T k).aeb))
    (q : H.aJJ T A1 k) (hcenter : N.center = q.val.val)
    {delta : ℝ} (hdelta : delta ≤ aSa * N.epsilon⁻¹ / 200)
    (hq : q ∈ aYY (H.apK T A1 k)
      (H.aAk T A1 hA1 k) delta)
    (x : H.aJJ T A1 k) (hx : x.val.val ∈ N.carrier)
    (ju : |(N.dD x.val.val).2| ≤ 2 * N.epsilon⁻¹ / 3) :
    x ∈ aYY (H.apK T A1 k)
      (H.aAk T A1 hA1 k) delta := by
  let f : H.aJJ T A1 k →
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier :=
    fun y => y.val.val
  let O := N.region (-(17 * N.epsilon⁻¹ / 24)) (17 * N.epsilon⁻¹ / 24)
  let K := f ⁻¹' O
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hO : IsPreconnected O := N.dRx (by linarith) (by linarith)
  have hrange : O ⊆ range f := by
    intro y hy
    have hh : |(N.dD y).2| ≤ 3 * N.epsilon⁻¹ / 4 := by
      have hh' := (abs_lt.mpr hy.2).le
      change |(N.dD y).2| ≤ 17 * N.epsilon⁻¹ / 24 at hh'
      linarith
    obtain ⟨z, hz, hzy⟩ := abC ⟨hy.1, hh⟩
    exact ⟨⟨z, hz⟩, hzy⟩
  have hf : Topology.IsInducing f :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hK : IsPreconnected K := by
    apply hf.isPreconnected_image.mp
    change IsPreconnected (f '' (f ⁻¹' O))
    rw [image_preimage_eq_of_subset hrange]
    exact hO
  have hqK : q ∈ K := by
    change q.val.val ∈ O
    rw [← hcenter]
    exact N.etg (by linarith only [hA]) (by positivity)
      N.aay
  have l7 : K ⊆ baB (H.apK T A1 k) delta := by
    intro y hy
    apply gxN (H.apK T A1 k) hdelta
    exact H.vmo T A1 k N aSa bhb hfloor abC
      y hy.1 (abs_lt.mpr hy.2).le
  have hxK : x ∈ K := by
    change x.val.val ∈ O
    refine ⟨hx, ?_, ?_⟩
    · linarith [(abs_le.mp ju).1]
    · linarith [(abs_le.mp ju).2]
  change x ∈ connectedComponentIn (baB (H.apK T A1 k) delta)
    (H.aAk T A1 hA1 k)
  rw [connectedComponentIn_eq hq]
  exact hK.subset_connectedComponentIn hqK l7 hxK
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem oT5
    (H : adv E) (T : ∀ k, aqf (H.segment k))
    (A1 : ℝ) (hA1 : 0 < A1) (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.measurableSpace
    letI := G.f9.borelSpace
    letI := G.f9.t3Space
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∃ V : ℝ, 0 < V ∧ G.adP.e6 univ ≤ ENNReal.ofReal V := by
  let := G.f9.topologicalSpace
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t3Space
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  obtain ⟨V, hV, hbound⟩ := H.oTX T A1
  refine ⟨8 * V, mul_pos (by norm_num) hV, ?_⟩
  have abE := G.u8P (ENNReal.ofReal V)
    (fun k => hbound (phi k))
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_ofNat] using abE
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
theorem vlU :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 →
        ∀ {A1 delta : ℝ} (k : ℕ) (x : H.aJJ T A1 k),
          0 < delta → x ∈ baB (H.apK T A1 k) delta →
          ∀ {i : ℤ}, i ∈ (T k).chain.shape.active →
            (x : (T k).aeb).val ∈ ((T k).chain.b9 i).carrier →
            H.baG T k i < delta / 48 →
            ((H.aAj T k).edist (H.aGj T k)
              (x : (T k).aeb)).toReal < A1 - delta / 2 := by
  obtain ⟨fO5, bx1, d8A, hW⟩ := oUx.{u}
  obtain ⟨aLY, aja, _hRsmall, hR⟩ := etF.{u}
  obtain ⟨cIl, hEpos, _hEsmall, hE⟩ :=
    jDj.{u}
  let l8 := min fO5 (min aLY cIl)
  refine ⟨l8, lt_min bx1 (lt_min aja hEpos),
    (min_le_left _ _).trans d8A, ?_⟩
  intro epsilon C A E H T cQ A1 delta k x hdelta bpT i hi hx jg
  have cRK : epsilon ≤ fO5 := cQ.trans (min_le_left _ _)
  have cz0 : epsilon ≤ aLY :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have eKH : epsilon ≤ cIl :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let S := H.segment k
  have hTR : (T k).aeb.1 ⊆ S.aGk.carrier :=
    (T k).fOR.trans
      (hR (E (k + H.shift)) S (H.aez k) cz0).2.1
  have j6 := hE (E (k + H.shift)) S (H.aez k) eKH
  have hzero : S.path 0 ∉ (T k).aeb :=
    fun h => j6.1 ((T k).fOR h)
  have hone : S.path 1 ∉ (T k).aeb :=
    fun h => j6.2 ((T k).fOR h)
  obtain ⟨W⟩ := hW H T cRK k
  obtain ⟨v, hv, hvT, jDk, dRF⟩ :=
    vlV H T k W
      (cRK.trans d8A) hi (x : (T k).aeb) hx
  have hnorm := H.vlW k
  have he : 0 ≤ 8 * H.baG T k i :=
    mul_nonneg (by norm_num) (H.gyB T k i).le
  have hL : 0 < 3 * delta / 4 := by positivity
  have aed : 8 * H.baG T k i + 3 * delta / 4 < delta := by
    linarith
  obtain ⟨y, bsp⟩ := vlX
    (H.aBk k) (T k).aeb (H.aJJ T A1 k)
    (H.aGj T k) x hTR S.byp S.aGk.cmc
    hnorm.1 hnorm.2 hzero hone
    ⟨S.cRH.le, S.lower_lt_upper.le.trans S.cRI.le⟩ hv
    rfl hvT jDk bpT he hL aed dRF
  change (H.aAj T k).edist (H.aGj T k) (x : (T k).aeb) +
      ENNReal.ofReal (3 * delta / 4) ≤
    (H.aAj T k).edist (H.aGj T k) (y : (T k).aeb) +
      ENNReal.ofReal (8 * H.baG T k i) at bsp
  have d4L := H.ePX T k (H.aGj T k)
    (x : (T k).aeb)
  have dld := H.ePX T k (H.aGj T k)
    (y : (T k).aeb)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨dld, ENNReal.ofReal_ne_top⟩) bsp
  rw [ENNReal.toReal_add d4L ENNReal.ofReal_ne_top,
    ENNReal.toReal_add dld ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hL.le, ENNReal.toReal_ofReal he] at hreal
  have gug : ((H.aAj T k).edist (H.aGj T k)
      (y : (T k).aeb)).toReal < A1 :=
    ENNReal.toReal_lt_of_lt_ofReal y.property
  linarith
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
theorem oUK (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M)
    {f : Qc ℝ (Fin 3) → U} {x : Qc ℝ (Fin 3)}
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x) :
    (ag0 g U).c7 f x =
      g.c7 (Subtype.val ∘ f) x := by
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : U → M) (f x) :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := U) (n := 1)).mdifferentiable
      one_ne_zero (f x)
  ext v w
  change g.inner (f x : M)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v))
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x w)) =
    g.inner (f x : M)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ f) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ f) x w)
  rw [mfderiv_comp x hi hf]
  rfl
namespace adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vk2 (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (aBE : ℝ) (k : ℕ)
    {f : Qc ℝ (Fin 3) → H.aJJ T aBE k}
    {x : Qc ℝ (Fin 3)}
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x) :
    (H.apK T aBE k).c7 f x =
      (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ •
        ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).c7
          (fun y => (f y).val.val) x := by
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : H.aJJ T aBE k → (T k).aeb) (f x) :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := H.aJJ T aBE k)
      (n := 1)).mdifferentiable one_ne_zero (f x)
  change (ag0 (H.aAj T k)
    (H.aJJ T aBE k)).c7 f x = _
  rw [oUK _ _ hf]
  change (ag0 (H.aBk k)
    (T k).aeb).c7 (Subtype.val ∘ f) x = _
  rw [oUK _ _ (hi.comp x hf)]
  ext v w
  rfl
end adv
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
noncomputable def aD8 (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) (k : ℕ) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    PartialDiffeomorph (𝓡 3) (𝓡 3) G.f9.carrier
      ((E (phi (G.subsequence k) + H.shift)).flow.slice
        (E (phi (G.subsequence k) + H.shift)).time).carrier ∞ := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let i := phi (G.subsequence k)
  let e₁ := gyu (H.aJJ T A1 i)
    ⟨H.aAk T A1 hA1 i⟩
  let e₂ := gyu (T i).aeb ⟨H.aGj T i⟩
  exact ((G.fgD k).trans e₁).trans e₂
@[simp] theorem dnU (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) (k : ℕ) :
    (H.aD8 T A1 hA1 phi G k).source = G.exhaustion k := by
  change (G.exhaustion k ∩ (G.embedding k) ⁻¹' (univ : Set _) ∩
    (fun x => (G.embedding k x).val) ⁻¹' (univ : Set _)) = G.exhaustion k
  simp only [preimage_univ, inter_univ]
@[simp] theorem lqh (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) (k : ℕ)
    (x : G.f9.carrier) :
    H.aD8 T A1 hA1 phi G k x = (G.embedding k x).val.val := rfl
set_option maxHeartbeats 2400000 in
@[simp] theorem jDl (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) (k : ℕ) :
    (H.aD8 T A1 hA1 phi G k).target =
      (fun x => (G.embedding k x).val.val) '' G.exhaustion k := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  rw [← (H.aD8 T A1 hA1 phi G k).toPartialEquiv.image_source_eq_target]
  rw [H.dnU]
  rfl
set_option maxHeartbeats 2400000 in
@[simp] theorem lp2 (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) (k : ℕ) :
    H.aD8 T A1 hA1 phi G k G.base =
      (H.segment (phi (G.subsequence k))).path (H.segment (phi (G.subsequence k))).lower := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  rw [H.lqh, G.ay7]
  rfl
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem gyL (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (k : ℕ)
    (D : aO (H.apK T A1 k))
    (x : H.aJJ T A1 k) :
    D.aF x =
      (E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, x.val.val⟩ /
        (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ := by
  rw [c1a (H.aAj T k)
    (H.aJJ T A1 k) D (H.bCP T k) x,
    H.etH, H.b57]
theorem vl3 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ (A1 : ℝ) (k : ℕ)
          (D : aO (H.apK T A1 k))
          (x : H.aJJ T A1 k),
          8 * (max C 2) ^ 2 ≤ D.aF x := by
  obtain ⟨l8, hpos, cQ, wD⟩ := etF.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon A1 k D x
  have h := ((wD (E (k + H.shift)) (H.segment k)
    (H.aez k) hepsilon).2.2 x.val.val
      ((T k).fOR x.val.property)).1
  rw [H.gyL T A1 k D x]
  exact (le_div_iff₀ (H.aez k)).mpr h
theorem oT3 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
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
          ∀ (D₀ : aO G.adP) (q : G.f9.carrier),
            8 * (max C 2) ^ 2 ≤ D₀.aF q := by
  obtain ⟨l8, hpos, cQ, jG⟩ :=
    vl3.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 phi G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀ q
  let D (k : ℕ) : aO (H.apK T A1 (phi k)) :=
    Classical.choice (ctC (H.apK T A1 (phi k)))
  exact G.u8J D D₀ q _ (Eventually.of_forall
    (fun k => jG H T hepsilon A1 (phi (G.subsequence k))
      (D (G.subsequence k)) (G.embedding k q)))
theorem vl4
    (H : adv E) (T : ∀ k, aqf (H.segment k))
    (A1 : ℝ) (k : ℕ) (D : aO (H.apK T A1 k))
    (x : H.aJJ T A1 k)
    (J : zS (E (k + H.shift)).flow (E (k + H.shift)).time epsilon)
    (hcenter : J.center = x.val.val) (hepsilon : epsilon < 1 / 2) :
    (E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ * J.scale ^ 2 =
      (D.aF x)⁻¹ := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have ifU := iG.c0X
    (bPt J hepsilon)
    ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
  change J.scale ^ 2 * (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, J.center⟩ = 1 at ifU
  have aiA : (Q * J.scale ^ 2) * D.aF x = 1 := by
    rw [H.gyL T A1 k D x, ← hcenter]
    change (Q * J.scale ^ 2) *
      ((E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, J.center⟩ / Q) = 1
    calc
      _ = J.scale ^ 2 * (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, J.center⟩ := by field_simp
      _ = 1 := ifU
  exact eq_inv_of_mul_eq_one_left aiA
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vkc (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ)
    (cQ : epsilon ≤ (1 / 1000 : ℝ))
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (hepsilon : N.epsilon = epsilon)
    (hcenter : N.center = (H.segment k).path (H.segment k).lower)
    (hNT : N.carrier ⊆ (T k).aeb)
    {x : ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier}
    (hx : x ∈ N.carrier) :
    (H.aAj T k).edist (H.aGj T k) ⟨x, hNT hx⟩ <
      ENNReal.ofReal ((3 / 2 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹) := by
  let g := (E (k + H.shift)).flow.metric (E (k + H.shift)).time
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have bSY : 0 < N.scale := N.iO
  have hε : 0 < epsilon := hepsilon ▸ N.epsilon_pos
  have agt : 0 < epsilon⁻¹ := inv_pos.mpr hε
  have hA : (1000 : ℝ) ≤ epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right cQ agt.le
    rw [mul_inv_cancel₀ hε.ne'] at h
    linarith only [h]
  have hroot : Real.sqrt (1 + epsilon) ≤ (1.1 : ℝ) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + epsilon by linarith only [hε])
    nlinarith only [hsq, cQ, Real.sqrt_nonneg (1 + epsilon)]
  have hconstant : Real.sqrt 2 * (Real.pi + 1) ≤ (10 : ℝ) := by
    have yT : Real.sqrt 2 ≤ (2 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h := mul_le_mul_of_nonneg_right yT
      (show 0 ≤ Real.pi + 1 by linarith [Real.pi_pos])
    nlinarith only [h, Real.pi_lt_four]
  have ju : |(N.dD x).2| < epsilon⁻¹ := by
    simpa only [hepsilon] using abs_lt.mpr (N.aa3 x hx).2
  have hcN : N.center ∈ N.carrier :=
    N.abQ N.aay
  have hc0 : (N.dD N.center).2 = 0 :=
    (N.bqW hcN).mp N.aay
  have xg : Real.sqrt (1 + epsilon) *
      (|(N.dD x).2| + Real.sqrt 2 * (Real.pi + 1)) <
        (3 / 2 : ℝ) * epsilon⁻¹ := by
    apply (mul_le_mul_of_nonneg_right hroot (by positivity)).trans_lt
    nlinarith only [ju, hconstant, hA]
  have z8 : adk g N.carrier N.center x <
      ENNReal.ofReal ((3 / 2 : ℝ) * N.scale * epsilon⁻¹) := by
    have h := N.cma hcN hx
    rw [hc0, sub_zero, hepsilon] at h
    apply h.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hm := mul_lt_mul_of_pos_left xg N.iO
    nlinarith only [hm]
  obtain ⟨L, ⟨γ, hγ, h0, h1, hγN, rfl⟩, tO⟩ := sInf_lt_iff.mp z8
  have hγT : γ '' Icc (0 : ℝ) 1 ⊆ (T k).iG.carrier :=
    hγN.trans hNT
  have hhom := M13.dkN g (H.aBk k)
    (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
    (M13.aNS g Q hQ) γ 0 1 hγ
  change (H.aBk k).pathELength γ 0 1 =
    ENNReal.ofReal (Real.sqrt Q) * g.pathELength γ 0 1 at hhom
  have aao : Real.sqrt Q * ((3 / 2 : ℝ) * N.scale * epsilon⁻¹) =
      (3 / 2 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹ := by
    calc
      _ = (3 / 2 : ℝ) * (Real.sqrt Q * N.scale) * epsilon⁻¹ := by ring
      _ = _ := by rw [H.fhq k N hcenter]
  have aiA : (H.aBk k).pathELength γ 0 1 <
      ENNReal.ofReal ((3 / 2 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹) := by
    rw [hhom, ← aao, ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
    exact ENNReal.mul_right_strictMono
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
      ENNReal.ofReal_ne_top tO
  rw [aAj, a2Z]
  change adk (H.aBk k) (T k).iG.carrier
    ((H.segment k).path (H.segment k).lower) x < _
  rw [← hcenter]
  have hle : adk (H.aBk k) (T k).iG.carrier N.center x ≤
      (H.aBk k).pathELength γ 0 1 :=
    sInf_le ⟨γ, hγ, h0, h1, hγT, rfl⟩
  exact hle.trans_lt aiA
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vke
    (P : kD.{u}) :
    ∃ l8 κ : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧ 0 < κ ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E)
        (T : ∀ k, aqf (H.segment k)) (aBE : ℝ) (dRC : 0 < aBE),
        epsilon ≤ l8 → ∀ k (D : aO (H.apK T aBE k)),
          ∀ r : ℝ, 0 < r → r ≤ 1 →
            ∀ q ∈ aYY (H.apK T aBE k)
              (H.aAk T aBE dRC k) r,
              (∀ x ∈ (H.apK T aBE k).ball q r,
                |D.iQ x| ≤ r⁻¹ ^ 2) →
              ENNReal.ofReal (κ * r ^ 3) ≤ (H.apK T aBE k).e6
                ((H.apK T aBE k).ball q r) := by
  obtain ⟨l8, hpos, cQ, ifT⟩ :=
    jC6 P
  refine ⟨l8, fOF, hpos, cQ,
    vgG, ?_⟩
  intro epsilon C A E H T aBE dRC hepsilon k D r hr _hrone q hq kq
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have oTZ : epsilon ≤ (1 / 200 : ℝ) :=
    (hepsilon.trans cQ).trans (by norm_num)
  have kF : epsilon < 1 / 2 := oTZ.trans_lt (by norm_num)
  obtain ⟨J, fOT⟩ := ifT (E (k + H.shift)) (H.segment k)
    (H.aez k) hepsilon (T k) q.val.val q.val.property
  let s := Real.sqrt Q * J.scale
  have hs : 0 < s := mul_pos (Real.sqrt_pos.mpr hQ) J.iO
  have hscalar : D.aF q =
      (H.bCQ k).aF q.val.val := by
    calc
      _ = (H.bCP T k).aF q.val :=
        c1a (H.aAj T k)
          (H.aJJ T aBE k) D (H.bCP T k) q
      _ = _ := H.etH T k q.val
  have ifU := iG.c0X
    (bPt J kF) ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
  change J.scale ^ 2 * (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, J.center⟩ = 1 at ifU
  have aiA : s ^ 2 * D.aF q = 1 := by
    rw [hscalar, H.b57]
    change (Real.sqrt Q * J.scale) ^ 2 *
      ((E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, q.val.val⟩ / Q) = 1
    rw [← fOT, mul_pow, Real.sq_sqrt hQ.le, div_eq_mul_inv]
    calc
      _ = (Q * Q⁻¹) * (J.scale ^ 2 * (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, J.center⟩) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hQ.ne', one_mul]; exact ifU
  have aV6 : q ∈ (H.apK T aBE k).ball q r := by
    change (H.apK T aBE k).edist q q < ENNReal.ofReal r
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hr
  have vkf : D.iQ q ≤ r⁻¹ ^ 2 :=
    (le_abs_self _).trans (kq q aV6)
  have etI : D.aF q ≤ 3 * r⁻¹ ^ 2 := by
    have h := D.b82 q
    norm_num only [Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left vkf (by norm_num))
  have hbound : (1 : ℝ) ≤ s ^ 2 * (3 * r⁻¹ ^ 2) := by
    calc
      1 = s ^ 2 * D.aF q := aiA.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left etI (sq_nonneg s)
  have vkg : r ^ 2 ≤ 3 * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hbound (sq_nonneg r)
    calc
      r ^ 2 ≤ (s ^ 2 * (3 * r⁻¹ ^ 2)) * r ^ 2 := by simpa only [one_mul] using h
      _ = (3 * s ^ 2) * (r⁻¹ ^ 2 * r ^ 2) := by ring
      _ = 3 * s ^ 2 := by
        rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one]
  have bn5 : r ≤ 2 * s :=
    (sq_le_sq₀ hr.le (mul_nonneg (by norm_num) hs.le)).mp
      (by nlinarith only [vkg, sq_nonneg s])
  have z9 := zS.vgH J Q hQ
    oTZ hr bn5
  change ENNReal.ofReal (fOF * r ^ 3) ≤
    (H.aBk k).e6
      ((H.aBk k).ball J.center r) at z9
  rw [fOT] at z9
  have l7 : q ∈ baB (H.apK T aBE k) r :=
    jBq _ _ _ hq
  have aE4 : (H.apK T aBE k).e6
      ((H.apK T aBE k).ball q r) =
      (H.aBk k).e6
        ((H.aBk k).ball q.val.val r) :=
    u9p (H.aBk k)
      (T k).aeb (H.aJJ T aBE k) q l7
  rw [aE4]
  exact z9
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF.aqf
variable {epsilon C A D0 D : ℝ}
  {E : amR.{u} epsilon C A D0 D}
  {S : a70 E}
theorem vjT (T : aqf S)
    (cQ : epsilon ≤ (1 / 1000 : ℝ)) (f : aZ → ℝ)
    (hf : Continuous f) (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    {gamma : ℝ → (E.flow.slice E.time).carrier}
    (kN : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc (0 : ℝ) 1))
    (h0 : gamma 0 ∈ (T.aeb : Set _))
    (kH : gamma 0 ∉ (T.list.node 0).2.avK f)
    (kO : ∀ t ∈ Icc (0 : ℝ) 1, gamma t ∉
      closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier))
    (tO : (E.flow.metric E.time).pathELength gamma 0 1 <
      ENNReal.ofReal (((T.list.node 0).2.scale * Real.sqrt (1 - epsilon)) *
        (27 * epsilon⁻¹ / 32))) :
    MapsTo gamma (Icc (0 : ℝ) 1) (T.aeb : Set _) := by
  let N := (T.list.node 0).2
  have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
  have oQ : N.epsilon = epsilon := T.list.cgy (by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega)
  have aYS : 0 < epsilon := oQ ▸ N.epsilon_pos
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr aYS
  obtain ⟨hK, hKV⟩ := T.vkl (by norm_num : (7 / 8 : ℝ) < 1)
  have hcover : (T.aeb : Set _) ⊆ T.gyH (7 / 8) ∪
      N.region (-epsilon⁻¹) (-((7 / 8 : ℝ) * epsilon⁻¹)) ∪
        closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier) := by
    intro x hx
    rcases T.oT2 cQ (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8)
        hx with (hk | hf') | hl
    · exact Or.inl (Or.inl hk)
    · exact Or.inl (Or.inr hf')
    · exact Or.inr (subset_closure hl.1)
  by_contra bqV
  obtain ⟨s, hs, htail, hprefix⟩ :=
    kN.continuousOn.vdr
      (F := N.region (-epsilon⁻¹) (-((7 / 8 : ℝ) * epsilon⁻¹))) T.aeb.isOpen
      hK.isClosed hKV isClosed_closure hcover
      h0 kO bqV
  · have hsF : gamma s ∈ N.avK f := by
      refine ⟨htail.1, ?_⟩
      have hb := (abs_lt.mp (hbound (N.dD (gamma s)).1)).1
      linarith only [htail.2.2, hb, hA]
    have hconn := isPreconnected_Icc.image gamma
      (kN.continuousOn.mono (Icc_subset_Icc le_rfl hs.2))
    obtain ⟨y, ⟨t, ht, rfl⟩, cW⟩ := hconn.fOp
      ⟨s, right_mem_Icc.mpr hs.1, rfl⟩ hsF ⟨0, left_mem_Icc.mpr hs.1, rfl⟩ kH
    have r7 : gamma t ∈ range (fun q => N.cO (q, f q)) :=
      (T.gyI f hf hbound).2.1 ▸ ⟨cW, hprefix ht⟩
    obtain ⟨q, hq⟩ := r7
    have hdom : f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [oQ]
      have hb := abs_lt.mp (hbound q)
      constructor <;> linarith [hb.1, hb.2]
    have htN : gamma t ∈ N.carrier :=
      hq ▸ N.btu (q, f q) hdom
    have fOU : (N.dD (gamma t)).2 = f q := by
      rw [← hq, N.b1l (q, f q) hdom]
    have aby : 27 * epsilon⁻¹ / 32 <
        N.epsilon⁻¹ - |(N.dD (gamma t)).2| := by
      rw [oQ, fOU]
      linarith [hbound q]
    have hnot : gamma s ∉ N.region
        ((N.dD (gamma t)).2 - 27 * epsilon⁻¹ / 32)
        ((N.dD (gamma t)).2 + 27 * epsilon⁻¹ / 32) := by
      intro hh
      rw [fOU] at hh
      have hb := (abs_lt.mp (hbound q)).1
      linarith only [hh.2.1, htail.2.2, hb]
    have acH : ENNReal.ofReal ((N.scale * Real.sqrt (1 - N.epsilon)) *
        (27 * epsilon⁻¹ / 32)) ≤
          (E.flow.metric E.time).edist (gamma t) (gamma s) := by
      apply le_of_not_gt
      intro iJ
      exact hnot (N.lpH htN (by positivity) aby iJ)
    let : Bundle.RiemannianBundle
        (TangentSpace (𝓡 3) : (E.flow.slice E.time).carrier → Type _) :=
      ⟨(E.flow.metric E.time).toRiemannianMetric⟩
    have uj : (E.flow.metric E.time).edist (gamma t) (gamma s) ≤
        (E.flow.metric E.time).pathELength gamma 0 1 :=
      (Manifold.riemannianEDist_le_pathELength
        (kN.mono (Icc_subset_Icc ht.1 hs.2)) rfl rfl ht.2).trans
          (Manifold.pathELength_mono ht.1 hs.2)
    rw [oQ] at acH
    exact (not_lt_of_ge (acH.trans uj)) tO
end PoincareMT.nF.aqf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.aqf
variable {epsilon C A D0 D : ℝ}
  {E : amR.{u} epsilon C A D0 D}
  {S : a70 E}
theorem oUM (T : aqf S)
    (f : aZ → ℝ) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hbound : ∀ q, |f q| < epsilon⁻¹ / 32) :
    at2 (T.aeb : Set _)
      (range (fun q => (T.list.node 0).2.cO (q, f q)))
      T.iG.cylinder.asu := by
  have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
  have aaD : (0 : ℤ) ∈ T.list.active := by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega
  have oQ : (T.list.node 0).2.epsilon = epsilon := T.list.cgy aaD
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr (oQ ▸ (T.list.node 0).2.epsilon_pos)
  have hdom (q : aZ) : f q ∈
      Ioo (-(T.list.node 0).2.epsilon⁻¹) (T.list.node 0).2.epsilon⁻¹ := by
    rw [oQ]
    have h := abs_lt.mp (hbound q)
    constructor <;> linarith [h.1, h.2]
  have hNT : (T.list.node 0).2.carrier ⊆ (T.aeb : Set _) := by
    intro x hx
    rw [T.etD]
    exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hlen, hx⟩
  have agG : at2 (T.aeb : Set _)
      (T.list.node 0).2.lK T.iG.cylinder.asu := by
    change at2 T.iG.carrier
      (T.list.node 0).2.lK T.iG.cylinder.asu
    have h := T.iG.bTb 0 T.lqj.1
    simpa only [T.ePY.2] using h
  exact ((gyJ (T.list.node 0).2 f hf hdom).ePZ hNT).trans agG
end PoincareMT.nF.aqf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.aqf
variable {epsilon C A D0 D : ℝ}
  {E : amR.{u} epsilon C A D0 D}
  {S : a70 E}
theorem vkW (T : aqf S)
    (f : aZ → ℝ) (hf : Continuous f)
    (hbound : ∀ q, |f q| < epsilon⁻¹ / 32)
    {gamma : ℝ → (E.flow.slice E.time).carrier} {a b : ℝ} (hab : a ≤ b)
    (kN : ContinuousOn gamma (Icc a b))
    (hT : MapsTo gamma (Icc a b) (T.aeb : Set _))
    (ha : gamma a ∈ range (fun q => (T.list.node 0).2.cO (q, f q)))
    (hb : gamma b ∉ (T.list.node 0).2.avK f) :
    ∃ t ∈ Icc a b,
      gamma t ∈ range (fun q => (T.list.node 0).2.cO (q, f q)) ∧
      MapsTo gamma (Icc t b) ((T.list.node 0).2.avK f)ᶜ := by
  let N := (T.list.node 0).2
  have ach : T.iG.chain.b9 0 = N := congrFun T.ePY.2 0
  have oQ : N.epsilon = epsilon := by
    rw [← ach, T.iG.chain.aaX 0 T.lqj.1, T.aaX]
  have aYS : 0 < epsilon := oQ ▸ N.epsilon_pos
  have hdom (q : aZ) : f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [oQ]
    have hh := abs_lt.mp (hbound q)
    constructor <;> linarith [hh.1, hh.2, inv_pos.mpr aYS]
  have hmap : Continuous (fun q : aZ => N.cO (q, f q)) := by
    rw [← continuousOn_univ]
    exact N.acz.continuousOn.comp
      (continuous_id.prodMk hf).continuousOn (fun q _ => ⟨mem_univ _, hdom q⟩)
  have hclosed : IsClosed (range (fun q : aZ => N.cO (q, f q))) :=
    (isCompact_range hmap).isClosed
  obtain ⟨t, ht, htS, aw7⟩ :=
    Poincare.oRG hclosed hab kN hT ha
  refine ⟨t, ht, htS, ?_⟩
  intro v hv ceM
  rcases eq_or_lt_of_le hv.1 with heq | hlt
  · subst v
    exact (ne_of_lt ceM.2) ((N.dBX f hdom).mp htS).2
  · have hcomp := aw7 v ⟨hlt, hv.2⟩
    have j6 : gamma b ∈ connectedComponentIn
        ((T.aeb : Set _) \
          range (fun q : aZ => N.cO (q, f q))) (gamma b) :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨gamma v, hcomp⟩)
    rw [connectedComponentIn_eq hcomp] at j6
    have abH := (T.gyI f hf hbound).2.2 (gamma v) ceM
    change gamma b ∈ connectedComponentIn
      (T.iG.carrier \ range (fun q => (T.list.node 0).2.cO (q, f q)))
        (gamma v) at j6
    rw [abH] at j6
    exact hb j6
end PoincareMT.nF.aqf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
theorem voY :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D0 D : ℝ}
        {E : amR.{u} epsilon C A D0 D}
        {S : a70 E} (T : aqf S),
        epsilon ≤ oB → ∀ (f : aZ → ℝ),
          (∀ q, |f q| < epsilon⁻¹ / 32) →
          ∀ (N : d9 (E.flow.metric E.time)), N.epsilon = epsilon →
            N.center ∈ (T.aeb : Set _) →
            N.center ∉ (T.list.node 0).2.avK f →
            Disjoint N.carrier
              (closure ((T.list.node ((T.list.nodes.length - 1 : ℕ) : ℤ)).2.carrier)) →
            at2 (T.aeb : Set _) N.lK
              T.iG.cylinder.asu := by
  obtain ⟨gyO, dkz, _, bvO⟩ := vpt.{u}
  refine ⟨min gyO (1 / 1000), lt_min dkz (by norm_num), min_le_right _ _, ?_⟩
  intro epsilon C A D0 D E S T hepsilon f hbound N oQ hcenter kH yP
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr (oQ ▸ N.epsilon_pos)
  have lP : N.center ∈ T.gyH (3 / 4) := by
    rcases T.oT2 (hepsilon.trans (min_le_right _ _))
        (le_refl (3 / 4 : ℝ)) hcenter with (lP | fO) | hlast
    · exact lP
    · exfalso
      apply kH
      refine ⟨fO.1, ?_⟩
      have hb := (abs_lt.mp (hbound ((T.list.node 0).2.dD N.center).1)).1
      linarith only [fO.2.2, hb, hA]
    · exact False.elim (Set.disjoint_left.mp yP
        (N.abQ N.aay) (subset_closure hlast.1))
  obtain ⟨i, hi, z, hz, hzc⟩ := mem_iUnion₂.mp lP
  have aaD : (i : ℤ) ∈ T.list.active := by
    change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    have := Finset.mem_range.mp hi
    omega
  let P := (T.list.node (i : ℤ)).2
  have fhw : P.epsilon = epsilon := T.list.cgy aaD
  have aVF : z.2 ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ := by
    rw [fhw]
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hcP : N.center ∈ P.carrier := hzc ▸ P.btu z aVF
  have mJ : |(P.dD N.center).2| ≤ 3 * P.epsilon⁻¹ / 4 := by
    rw [← hzc, P.b1l z aVF, fhw]
    exact abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨q, hq⟩ : ∃ q : aZ, N.cO (q, 0) = N.center := by
    simpa only [← N.bkT, mem_range] using N.aay
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [oQ]
    exact ⟨neg_lt_zero.mpr hA, hA⟩
  have hNP : at2 P.carrier N.lK P.lK := by
    rw [← N.bkT]
    apply bvO _ _ P.connection P N
      (fhw.trans_le (hepsilon.trans (min_le_left _ _)))
      (oQ.trans_le (hepsilon.trans (min_le_left _ _))) 0 hzero q
    · rwa [hq]
    · rwa [hq]
  have hPT : P.carrier ⊆ (T.aeb : Set _) := by
    intro x hx
    rw [T.etD]
    exact mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have vpu : (i : ℤ) ∈ T.iG.chain.shape.active := by
    rw [T.ePY.1]
    exact aaD
  have vpv : at2 (T.aeb : Set _)
      P.lK T.iG.cylinder.asu := by
    change at2 T.iG.carrier
      (T.list.node (i : ℤ)).2.lK T.iG.cylinder.asu
    have h := T.iG.bTb (i : ℤ) vpu
    simpa only [T.ePY.2] using h
  exact (hNP.ePZ hPT).trans vpv
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Poincare.Gluing
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afiK :
    Qi (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiL :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance endpointServiceBilinAdd :
    Qi Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiM :
    NormedSpace ℝ Bilin := ContinuousLinearMap.toNormedSpace
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "V" => aDa F W history zG ajo
  ajD al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afiN : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afiO : Qd E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afiP : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
private local instance afiQ : Qf G.limit.carrier.carrier :=
  G.limit.carrier.measurableSpace
private local instance afiR : Qh G.limit.carrier.carrier :=
  G.limit.carrier.borelSpace
private local instance afiS : T2Space G.limit.carrier.carrier :=
  G.limit.carrier.t2Space
private local instance afiT : T3Space G.limit.carrier.carrier :=
  G.limit.carrier.t3Space
private local instance afiU :
    SecondCountableTopology G.limit.carrier.carrier := G.limit.carrier.abd
private local instance afiV : ConnectedSpace G.limit.carrier.carrier :=
  G.limit.connectedSpace
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
variable
  (hbad : ∀ k, ¬ ajR (F k) (zG k)
    ((history k).history.forward (zG k) (ajo k) (ajD k))
    (F k).parameters.epsilon (F k).parameters.C)
  (b6Z :
    let seq := aDa F W history zG ajo
      ajD al4 alf
    ∀ j : ℕ, ∀ᶠ k in atTop,
    ∀ (C : l5.{u}) {cu8 : Set C.carrier}, IsOpen cu8 →
    ∀ {a : ℝ} (ha : a ∈ Ico (-((j : ℝ) + 1)) 0),
    ∀ E0 : rJ (F (G.subsequence k)) C (zG (G.subsequence k))
        (seq.scale (G.subsequence k)) (Icc a 0) cu8,
      (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ cu8,
        ((F (G.subsequence k)).connection
          (zG (G.subsequence k) + s / seq.scale (G.subsequence k))).aF
            (E0.forward s hs x) ≤ ((j : ℝ) + 1) * seq.scale (G.subsequence k)) →
      let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
      let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
      let a9j := zG (G.subsequence k) + a / seq.scale (G.subsequence k)
      ∀ (aAm : a9j ∈ (F (G.subsequence k)).lG),
      ∀ [Nonempty ((F (G.subsequence k)).slice a9j).carrier],
      ∀ (i : Fin ((F (G.subsequence k)).event a9j aAm).w6) (contact : C.carrier),
        contact ∈ cu8 →
        E0.forward a bottom contact ∈
          (((F (G.subsequence k)).event a9j aAm).caps i).carrier →
        (∀ x ∈ cu8, ((F (G.subsequence k)).metric a9j).edist
          (E0.forward a bottom contact) (E0.forward a bottom x) ≤
            ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (seq.scale (G.subsequence k)))) →
        ∀ y ∈ cu8,
          ((F (G.subsequence k)).connection
            (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))).aF
              (E0.forward 0 zero y) = seq.scale (G.subsequence k) →
          ajR (F (G.subsequence k))
            (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))
            (E0.forward 0 zero y) (F (G.subsequence k)).parameters.epsilon
            (F (G.subsequence k)).parameters.C)
include hbad b6Z in
theorem xyc
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : ℕ → afC S.constants) (O : ∀ k, adG (F k))
    (hH : 0 < H) (hfinite : H ≠ ⊤)
    (awR : ∀ k, (F k).n5 = S.setup.n5)
    (aPY : ∀ k, (F k).aj5 = S.constants)
    (bli : ∀ k, (F k).parameters.epsilon = S.setup.epsilon ∧
      (F k).parameters.C = S.setup.C)
    (hBase : ∀ k, zG k ∈ Ico (wO (p k).i) (O k).H)
    (awX : ∀ k, ai7 (F k))
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (aGp : ∀ k, ∀ t ∈ abg (O k) ∩
        Ico (wO ((p k).i - 1)) (O k).H,
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ gE : RiemannianMetric 3 G.limit.rS.carrier, ∃ DE : aO gE,
        mC gE ∧ (∀ x, DE.aaO x) ∧
        ∃ η : ℕ → ℕ, StrictMono η ∧ StrictMono (fun k => G.subsequence (σ (η k))) ∧
          ∃ ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier
              ((F (G.subsequence (σ (η k)))).slice
                (zG (G.subsequence (σ (η k))) +
                  -H.toReal / (V).scale (G.subsequence (σ (η k))))).carrier ∞,
            (∀ k, (ψ k).source = G.exhaustion.space k) ∧
            (∀ k, 0 < (V).scale (G.subsequence (σ (η k))) ∧
              zG (G.subsequence (σ (η k))) +
                -H.toReal / (V).scale (G.subsequence (σ (η k))) ∈
                  (F (G.subsequence (σ (η k)))).vO ∧
              zG (G.subsequence (σ (η k))) +
                -H.toReal / (V).scale (G.subsequence (σ (η k))) ∈
                  Ico 0 (zG (G.subsequence (σ (η k))))) ∧
            ∃ cb1 : ℝ, 0 < cb1 ∧ (∀ x, DE.iQ x ≤ cb1) ∧
            let ix9 := 2 * max 1 (3 * cb1)
            1 ≤ ix9 ∧ ∀ radius : ℝ, 0 < radius →
              let ddJ := (G.limit.flow.metric 0).ball G.limit.base radius
              ∀ᶠ k : ℕ in atTop, ddJ ⊆ G.exhaustion.space (σ (η k)) ∧
                ∃ e0 : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
                    (zG (G.subsequence (σ (η k)))) ((V).scale (G.subsequence (σ (η k))))
                    (Icc (-H.toReal) 0) ddJ,
                  EqOn (ψ k) (e0.forward (-H.toReal)
                    ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩) ddJ ∧
                  (∀ s (hs : s ∈ Icc (-H.toReal) 0)
                    (hsG : s ∈ Icc (-G.exhaustion.time (σ (η k))) 0), ∀ x ∈ ddJ,
                    e0.forward s hs x = (history (G.subsequence (σ (η k)))).history.forward
                      (zG (G.subsequence (σ (η k))) +
                        s / (V).scale (G.subsequence (σ (η k))))
                      (bei G (σ (η k)) s hsG)
                      ((G.embedding (σ (η k))).forward s hsG x)) ∧
                  (∀ s (hs : s ∈ Icc (-H.toReal) 0)
                    (hsG : s ∈ Icc (-G.exhaustion.time (σ (η k))) 0), ∀ x ∈ ddJ,
                    ∀ v w : TangentSpace (𝓡 3) x,
                      e0.abL s hs x v w =
                        (G.embedding (σ (η k))).abL s hsG x v w) ∧
                  (∀ x ∈ ddJ,
                    ((F (G.subsequence (σ (η k)))).connection
                      (zG (G.subsequence (σ (η k))) +
                        -H.toReal / (V).scale (G.subsequence (σ (η k))))).aF
                      (e0.forward (-H.toReal)
                        ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩ x) ≤
                          ix9 * (V).scale (G.subsequence (σ (η k)))) ∧
                  (∀ x ∈ ddJ, ∀ v : TangentSpace (𝓡 3) x,
                    e0.abL 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ x v v ≤
                      2 * (G.limit.flow.metric 0).inner x v v) ∧
                  ((⟨zG (G.subsequence (σ (η k))) +
                      0 / (V).scale (G.subsequence (σ (η k))),
                      e0.forward 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ G.limit.base⟩ :
                      Σ t, ((F (G.subsequence (σ (η k)))).slice t).carrier) =
                    ⟨zG (G.subsequence (σ (η k))),
                      (history (G.subsequence (σ (η k)))).history.forward
                        (zG (G.subsequence (σ (η k))))
                        (ajo (G.subsequence (σ (η k))))
                        (ajD (G.subsequence (σ (η k))))⟩) := by
  classical
  obtain ⟨d, K, hd, hK, hc, A, adD⟩ := xPH F W history
    zG ajo ajD al4 alf G hbad b6Z P S B p O hH hfinite
    awR aPY bli hBase awX nO aCi auz aGp
  have eVu : ∀ j, ∀ᶠ k : ℕ in atTop,
      (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U j,
        |((A j k).connection s).iQ x| ≤ K j) ∧
      ∃ ht : -H.toReal + d j / 4 ∈ Icc (-G.exhaustion.time k) 0,
        ∀ (x : U j) (v w : TangentSpace (𝓡 3) x),
          ((A j k).metric (-H.toReal + d j / 4)).inner x v w =
            (G.embedding k).abL (-H.toReal + d j / 4) ht x.val
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : U j → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : U j → G.limit.rS.carrier) x w) := by
    intro j
    filter_upwards [adD j] with k hk
    obtain ⟨hI, _hspace, b, _hb, e, _hmap, _hnorm, bBT, _hmetric, hold⟩ := hk
    have ha : -H.toReal + d j / 4 ∈ Icc (-(H.toReal + d j / 2)) 0 :=
      ⟨by linarith only [hd j], (hc j).1⟩
    exact ⟨bBT, hI ⟨le_rfl, (hc j).1⟩,
      fun x v w => hold _ ha _ x v w⟩
  obtain ⟨j, hj, N, _centers, R, ρ, Φ, z4, hcover, _hcharts,
    σ, hσ, coeff, fRi, qO, hpoint, hsymm, afR⟩ :=
    xPn G P d K hd hK hc A eVu
  have hρ : ∀ m i, 0 < ρ m i := fun m i => (z4 m i).1
  have hρR : ∀ m i, ρ m i < R m i := by
    intro m i
    linarith only [hρ m i, (z4 m i).2.1]
  have hsource : ∀ m i, (Φ m i).source = Metric.ball 0 (R m i) :=
    fun m i => (z4 m i).2.2.1
  have jG : ∀ m i, ∃ a : ℝ, 0 < a ∧
      ∀ z ∈ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) (ρ m i),
        ∀ v : E, a * ‖v‖ ^ 2 ≤ coeff m i z v v := by
    intro m i
    obtain ⟨a, b, ha, _hb, hab⟩ := afR m i
    exact ⟨a, ha, fun z hz v => (hab z hz v).1⟩
  let Wb := fun z : Σ m, Fin (N m + 1) => Metric.ball (0 : E) (ρ z.1 z.2)
  let hWb : ∀ z, IsOpen (Wb z) := fun _ => Metric.isOpen_ball
  let : ∀ z, Nonempty (Piece Wb z) :=
    fun z => ⟨⟨0, Metric.mem_ball_self (hρ z.1 z.2)⟩⟩
  let : ∀ z, ChartedSpace E (Piece Wb z) :=
    fun z => (hWb z).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ z, IsManifold (𝓡 3) ∞ (Piece Wb z) :=
    fun z => (hWb z).isOpenEmbedding_subtypeVal.isManifold_singleton
  obtain ⟨Fc, Ag, _hcenter, hcoeff, yA, hold, lV⟩ :=
    xNN F W history zG ajo ajD al4
      alf G d K hd hc A adD j N R ρ hρ hρR Φ hsource hcover σ hσ coeff
      fRi qO hpoint hsymm jG
  obtain ⟨gE, DE, hcomplete, _hfloor, yZ, _hterminalSlots, _hterminalFlat,
    hinner, hconnected, a4A, L, _hdL, _hLclock, ifL, xPI⟩ :=
    xOM F W history zG ajo ajD al4
      alf G P hfinite awX d K hd (fun m => (hK m).le) hc A adD
      j N R ρ hρ hρR Φ hsource hcover σ hσ coeff fRi qO
      Fc hcoeff Ag yA hold lV
  refine ⟨σ, hσ, gE, DE, hcomplete, yZ, ?_⟩
  exact xOl F W history zG ajo
    ajD al4 alf G P S nO aCi (fun k => (bli k).1)
    (fun k => (bli k).2) auz hfinite d K hd hc A adD
    j N hj R ρ hρR Φ hsource hcover σ hσ coeff fRi qO gE DE hcomplete
    yZ hinner hconnected L ifL xPI a4A
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "V" => aDa F W history zG ajo
  ajD al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afje : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afjf : Qd
    (Qc ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afjg : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
variable (sigma dqF : ℕ → ℕ)
local notation "X" => G.limit.rS.carrier
local notation "qIndex" => (fun k => sigma (dqF k))
local notation "n" => (fun k => G.subsequence (sigma (dqF k)))
local notation "Q" => (fun k => aew.scale
  (aDa F W history zG ajo ajD al4 alf)
  (G.subsequence (sigma (dqF k))))
local notation "c" => (-H.toReal)
local notation "g" => (G.limit.flow.metric 0)
theorem xyd
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (controls : ddw V H) (hfinite : H ≠ ⊤)
    (oO : StrictMono sigma) (fXH : StrictMono dqF)
    (p : ℕ → afC S.constants) (O : ∀ k, adG (F k))
    (awR : ∀ k, (F k).n5 = S.setup.n5)
    (aPY : ∀ k, (F k).aj5 = S.constants)
    (hC : ∀ k, (F k).parameters.C = S.setup.C)
    (hBase : ∀ k, zG k ∈ Ico (wO (p k).i) (O k).H)
    (awX : ∀ k, ai7 (F k))
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (aGp : ∀ k, ∀ t ∈ abg (O k) ∩
        Ico (wO ((p k).i - 1)) (O k).H,
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    (hbad : ∀ k, ¬ ajR (F k) (zG k)
      ((history k).history.forward (zG k) (ajo k) (ajD k))
      (F k).parameters.epsilon (F k).parameters.C)
    (psi : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) X
      ((F (n k)).slice (zG (n k) + c / Q k)).carrier ∞)
    (L : ℝ) (hL : 1 ≤ L)
    (ahJ : ∀ R : ℝ, 0 < R →
      let U := (g).ball G.limit.base R
      ∀ᶠ k : ℕ in atTop, U ⊆ G.exhaustion.space (qIndex k) ∧
        ∃ e0 : rJ (F (n k)) G.limit.rS
            (zG (n k)) (Q k) (Icc c 0) U,
          EqOn (psi k) (e0.forward c ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩) U ∧
          (∀ s (hs : s ∈ Icc c 0) (hsG : s ∈ Icc (-G.exhaustion.time (qIndex k)) 0),
            ∀ x ∈ U, e0.forward s hs x = (history (n k)).history.forward
              (zG (n k) + s / Q k)
              (bei G (qIndex k) s hsG)
              ((G.embedding (qIndex k)).forward s hsG x)) ∧
          (∀ s (hs : s ∈ Icc c 0) (hsG : s ∈ Icc (-G.exhaustion.time (qIndex k)) 0),
            ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
              e0.abL s hs x v w = (G.embedding (qIndex k)).abL s hsG x v w) ∧
          (∀ x ∈ U,
            ((F (n k)).connection (zG (n k) + c / Q k)).aF
              (e0.forward c ⟨le_rfl, neg_nonpos.mpr ENNReal.toReal_nonneg⟩ x) ≤ L * Q k) ∧
          (∀ x ∈ U, ∀ v : TangentSpace (𝓡 3) x,
            e0.abL 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ x v v ≤
              2 * (g).inner x v v) ∧
          ((⟨zG (n k) + 0 / Q k,
              e0.forward 0 ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, le_rfl⟩ G.limit.base⟩ :
              Σ t, ((F (n k)).slice t).carrier) =
            ⟨zG (n k), (history (n k)).history.forward
              (zG (n k)) (ajo (n k)) (ajD (n k))⟩))
    (b6Z : ∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ (C0 : l5.{u}) {U0 : Set C0.carrier}, IsOpen U0 →
      ∀ {a : ℝ} (ha : a ∈ Ico (-((j : ℝ) + 1)) 0),
      ∀ e : rJ (F (n k)) C0 (zG (n k)) (Q k) (Icc a 0) U0,
        (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U0,
          ((F (n k)).connection (zG (n k) + s / Q k)).aF
            (e.forward s hs x) ≤ ((j : ℝ) + 1) * Q k) →
        let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
        let zero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.2.le, le_rfl⟩
        let a9j := zG (n k) + a / Q k
        ∀ (aAm : a9j ∈ (F (n k)).lG),
        ∀ [Nonempty ((F (n k)).slice a9j).carrier],
        ∀ (i : Fin ((F (n k)).event a9j aAm).w6) (contact : C0.carrier),
          contact ∈ U0 →
          e.forward a bottom contact ∈ (((F (n k)).event a9j aAm).caps i).carrier →
          (∀ x ∈ U0, ((F (n k)).metric a9j).edist
            (e.forward a bottom contact) (e.forward a bottom x) ≤
              ENNReal.ofReal (((j : ℝ) + 1) / Real.sqrt (Q k))) →
          ∀ y ∈ U0,
            ((F (n k)).connection (zG (n k) + 0 / Q k)).aF
              (e.forward 0 zero y) = Q k →
            ajR (F (n k)) (zG (n k) + 0 / Q k)
              (e.forward 0 zero y) (F (n k)).parameters.epsilon (F (n k)).parameters.C) :
    ∃ T : ℝ, 0 < T ∧ H.toReal < T ∧
      ∃ rho : ℕ → ℕ, ∃ jD : StrictMono rho,
        rho = G.subsequence ∘ sigma ∘ dqF ∧
        cu5 (bJA V rho jD) T := by
  obtain ⟨d, Bold, hd, _hdH, _hshort, jVj, sources⟩ :=
    xOt F W history zG ajo
      ajD al4 alf G sigma dqF P S B controls hfinite oO fXH
      p O awR aPY hC hBase awX nO aCi auz aGp hbad
      psi L hL ahJ b6Z
  let T := H.toReal + d
  have hT : 0 < T := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hd
  have hHT : H.toReal < T := lt_add_of_pos_right _ hd
  let q := sigma ∘ dqF
  have hq : StrictMono q := oO.comp fXH
  let rho := G.subsequence ∘ q
  have jD : StrictMono rho := G.ahP.comp hq
  refine ⟨T, hT, hHT, rho, jD, rfl, ?_⟩
  apply xPN F W history zG ajo ajD
    al4 alf G hfinite q hq hT
    (jVj.trans (le_max_right (13 * max (4 * L) 1) Bold))
  intro R hR err zL
  filter_upwards [sources R hR err zL] with k hk
  obtain ⟨b, _hb, E, hsource, _hzero, _hpsi, hmap, _hinner, _hscalar,
    hbound, _hquadratic, _hpoint, atN⟩ := hk
  refine ⟨hsource, b, ?_, E, ?_, ?_, ?_⟩
  · change b < -(H.toReal + d)
    linarith only [atN, hd]
  · intro s hs0 hsG hsE x hx
    exact hmap s hs0 hsE hsG x hx
  · intro s hs x hx
    exact (hbound s hs x hx).1
  · intro s hs x hx
    exact (hbound s hs x hx).2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ae2
variable {M : Type*} [Qb M]
  [Qd (Qc ℝ (Fin 3)) M] {U : Set M}
theorem ycD (P : ae2 U) (hU : IsOpen U)
    (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : IsOpen (P.tail side a) := by
  have hcont := P.yF.continuousOn.snd
  cases side
  · have heq : P.tail false a = U ∩ (fun x => (P.inverse x).2) ⁻¹' Iio a := by
      ext x
      exact P.a3d false ha
    rw [heq]
    exact hcont.isOpen_inter_preimage hU isOpen_Iio
  · have heq : P.tail true a = U ∩ (fun x => (P.inverse x).2) ⁻¹' Ioi a := by
      ext x
      exact P.a3d true ha
    rw [heq]
    exact hcont.isOpen_inter_preimage hU isOpen_Ioi
theorem ycE (P : ae2 U)
    (hU : IsOpen U) (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hclosed : IsClosed (P.aN3 side a)) :
    frontier (P.aN3 side a) ⊆ P.coordinate '' (univ ×ˢ ({a} : Set ℝ)) := by
  intro x hx
  have hxS : x ∈ P.aN3 side a := hclosed.closure_eq ▸ hx.1
  have hxU := ((P.bDv side ha).mp hxS).1
  have hnot : x ∉ P.tail side a := by
    intro eWa
    exact hx.2 (interior_mono (P.jWs side ha)
      ((P.ycD hU side ha).interior_eq.symm ▸ eWa))
  have heq : (P.inverse x).2 = a := by
    have hle := ((P.bDv side ha).mp hxS).2
    have hstrict := P.a3d side ha (x := x)
    cases side
    · exact le_antisymm hle (le_of_not_gt (fun h => hnot (hstrict.mpr ⟨hxU, h⟩)))
    · exact le_antisymm (le_of_not_gt (fun h => hnot (hstrict.mpr ⟨hxU, h⟩))) hle
  exact ⟨P.inverse x, ⟨mem_univ _, heq⟩, P.z7 hxU⟩
end PoincareMT.ae2
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {U : Set M}
theorem ycF (N : d9 g)
    (P : ae2 U) (hU : IsOpen U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hclosed : IsClosed (P.aN3 side a)) (hNU : N.carrier ⊆ U) :
    N.IsSeparating := by
  have hSU := N.abQ.trans hNU
  obtain ⟨δ, hδ, nW, tW, _, _⟩ :=
    P.cSx N.ctY hSU
  have aBe : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  have fn8 : 1 - δ ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hδ.1, hδ.2]
  let c : ℝ := if side then δ else 1 - δ
  have hc : c ∈ Ioo (0 : ℝ) 1 := by
    cases side
    · exact fn8
    · exact aBe
  apply N.pSc P hU side hc
    (P.l7w side ha hc hclosed) hNU
  intro x hx
  apply (P.bDv side hc).mpr
  refine ⟨hSU hx, ?_⟩
  cases side
  · exact le_of_not_gt (fun h => disjoint_left.mp tW
      ((P.a3d true fn8).mpr ⟨hSU hx, h⟩) hx)
  · exact le_of_not_gt (fun h => disjoint_left.mp nW
      ((P.a3d false aBe).mpr ⟨hSU hx, h⟩) hx)
end PoincareMT.d9
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem ycG (e : av6 K)
    {X : Set (E.extended.slice T).carrier}
    (iG : auu (E.extended.metric T) X)
    (hX : IsClosed X) (cW : Qe (frontier X))
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X)
    (N : d9 (E.extended.metric T))
    (hepsilon : N.epsilon ≤ 1 / 200) (hNU : N.carrier ⊆ iG.carrier) :
    ∃ (P : ae2 iG.carrier) (side : Bool),
      P.asu = N.lK ∧
      IsClosed (P.aN3 side (1 / 2)) ∧
      ∃ k : ℕ, Subtype.val '' e.tail k ⊆ P.aN3 side (1 / 2) := by
  obtain ⟨side, a, k, ha, _, _, hclosed, _, dqu⟩ :=
    e.l7y hX cW iG n htail
  have hsep := N.ycF
    iG.cylinder iG.rO side ha hclosed hNU
  let dTp : auu (E.extended.metric T) (Subtype.val '' e.tail n) :=
    { iG with aCA := htail.trans iG.aCA }
  obtain ⟨dmN, hdir⟩ := e.izf n dTp
  have ao6 : dmN = side := by
    obtain ⟨j, _, hj⟩ := hdir a ha
    obtain ⟨x, hx⟩ := (e.ec2 (max j k)).nonempty
    have fO := ((iG.cylinder.a3d dmN ha).mp
      (hj _ (le_max_left _ _) hx)).2
    have kJ := ((iG.cylinder.a3d side ha).mp
      (dqu _ (le_max_right _ _) hx)).2
    cases dmN <;> cases side <;> first | rfl | exact False.elim (lt_asymm fO kJ)
  subst dmN
  have hUeq : iG.carrier = (iG.chain.aeA : Set (E.extended.slice T).carrier) :=
    iG.aCZ_chain_union
  have hP : ∃ P : ae2 iG.carrier, P.asu = N.lK := by
    rw [hUeq]
    exact iG.chain.pWb N
      iG.aBZ hepsilon (hUeq ▸ hNU) hsep
  obtain ⟨P, gJa⟩ := hP
  obtain ⟨bcM, a98, b, hb, izp⟩ :=
    iG.cylinder.pWa P side ha hclosed
  obtain ⟨l, _, hl⟩ := hdir b hb
  exact ⟨P, bcM, gJa, a98, l, (hl l le_rfl).trans izp⟩
end PoincareMT.av6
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
  [Qd (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qf M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem x9I (Q : arM H)
    (K : aRs Q.extension) (e : av6 K)
    (Y : aKh (Q.extension.extended.metric T))
    (hY : Y.carrier = K.component)
    (ycu : Y.cap.epsilon = anJ * H.epsilon)
    (ycv : Y.cap.aan ≤ 2 * H.constant)
    (q : ℝ) {p : (Q.extension.extended.slice T).carrier}
    (hp : p ∈ Y.cap.carrier) (dAR : Q.arD p ≤ q)
    {x : (Q.extension.extended.slice T).carrier} (hx : x ∈ K.component)
    (ae8 : H.r₀⁻¹ ^ 2 < Q.arD x)
    (tW : 2 * H.constant * q ≤ Q.arD x) :
    ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x := by
  rcases Q.jXv K e hx ae8 with
    ach | ⟨D, ycw, ycx, _, aj8⟩
  · exact ach
  · have l7W (z) : Y.cap.connection.aF z = Q.arD z := by
      rw [Q.bcI]
      exact Y.cap.connection.aMm _ z
    have hpR : 0 < Q.arD p := by
      rw [← l7W]
      exact Y.cap.ahx p hp
    have ycy (y) (hy : y ∈ Y.cap.carrier) :
        Q.arD y < 2 * H.constant * q := by
      have h := Y.cap.cSp hp hy
      rw [l7W y, l7W p] at h
      exact h.trans_le ((mul_le_mul_of_nonneg_right ycv hpR.le).trans
        (mul_le_mul_of_nonneg_left dAR
          (mul_nonneg (by norm_num) H.an2.le)))
    have atQ : x ∉ Y.cap.carrier := fun hxC => (ycy x hxC).not_ge tW
    have ycz := Q.pWd D q ycx
      ⟨x, D.aWy aj8, tW⟩
    have aKQ : p ∉ D.carrier := fun hpD => (ycz p hpD).not_ge dAR
    have cIG : connectedComponent x = K.component := by
      rw [K.arX] at hx ⊢
      exact (connectedComponent_eq hx).symm
    have l7X : D.vQ ⊆ Y.carrier := by
      rw [hY, ← cIG]
      exact D.a3e.trans
        (D.aNT.isPreconnected.subset_connectedComponent
          (D.aWy aj8))
    have kS := D.ycA Y l7X ⟨aj8, atQ⟩
    have hnot : ¬ Y.cap.carrier ⊆ D.carrier := fun h => aKQ (h hp)
    have xO : connectedComponent Y.cap.tZ.center = K.component := by
      have hc : Y.cap.tZ.center ∈ K.component := hY ▸ Y.dbn
        (Y.cap.aEz (Y.cap.tZ.abQ
          Y.cap.tZ.aay))
      rw [K.arX] at hc ⊢
      exact (connectedComponent_eq hc).symm
    have amp : ¬ Qe (connectedComponent Y.cap.tZ.center) :=
      xO.symm ▸ e.l7l
    obtain ⟨nZ, aso⟩ := Y.cap.ycB
      D amp kS hnot
    rcases Y.cap.ycC D
        Y.cap.aBZ (ycw.trans ycu.symm) nZ aso with
      aor | ⟨heq, hcompact⟩
    · exact (hnot aor).elim
    · exact (amp (heq ▸ hcompact)).elim
end PoincareMT.arM
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qd (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem x9J
    (Q : arM H)
    (A : aKf.{u}) (hA : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (rho : ℝ) (jD : 0 < rho) (hconstant : 2 ≤ H.constant)
    (lP : ∃ x ∈ K.component, Q.arD x ≤ rho⁻¹ ^ 2)
    (awx : ∀ x ∈ K.component,
      2 * H.constant * rho⁻¹ ^ 2 ≤ Q.arD x →
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x) :
    ∃ horn : apt Q.extension (anJ * H.epsilon),
      horn.carrier ⊆ K.component ∧
      (∃ n : ℕ, Subtype.val '' e.tail n ⊆ horn.carrier) ∧
      Disjoint horn.carrier {x | Q.arD x ≤ rho⁻¹ ^ 2} ∧
      (∀ x ∈ horn.aa4,
        Q.arD x < 8 * H.constant * rho⁻¹ ^ 2) ∧
      cJ9 horn (rho / (2 * H.constant)) := by
  have hε : anJ * H.epsilon ≤ 1 / 200 := hA.trans A.b2j
  have kF : anJ * H.epsilon < 1 / 2 := hε.trans_lt (by norm_num)
  have hqpos : 0 < rho⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr jD)
  have oW : rho⁻¹ ^ 2 < 4 * H.constant * rho⁻¹ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hconstant hqpos.le]
  obtain ⟨n, X, hclosed, hconn, xO, htail, _, hbound,
    ⟨x, hx, bEx⟩, cW, _⟩ :=
    Q.jXw K e (4 * H.constant * rho⁻¹ ^ 2)
      (by obtain ⟨y, hy, hyR⟩ := lP; exact ⟨y, hy, hyR.trans_lt oW⟩)
  have l7A : ∀ y ∈ X,
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = y := by
    intro y hy
    apply awx y (xO hy)
    nlinarith [hbound y hy, mul_pos H.an2 hqpos]
  obtain ⟨R⟩ := Q.l7z A hA K e X hconn n htail l7A
  let iG := R.iG
  have iAv : iG.carrier ⊆ K.component := by
    intro y hy
    rw [iG.aCZ_chain_union] at hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    have hcenter := xO (R.fhU i.val i.property)
    have heq : connectedComponent (iG.chain.b9 i.val).center = K.component := by
      rw [K.arX] at hcenter ⊢
      exact (connectedComponent_eq hcenter).symm
    rw [← heq]
    exact (iG.chain.b9 i.val).bhJ hyi
  have fZQ : ∀ y ∈ iG.carrier,
      2 * H.constant * rho⁻¹ ^ 2 < Q.arD y := by
    intro y hy
    rw [iG.aCZ_chain_union] at hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    let N := iG.chain.b9 i.val
    have hNε : N.epsilon ≤ 1 / 200 :=
      (iG.chain.aaX i.val i.property).trans_le iG.aBZ
    have hcenter := hbound N.center (R.fhU i.val i.property)
    have hratio := N.gJO
      (Q.extension.extended.connection T) hNε
      (N.abQ N.aay) hyi
    rw [← Q.bcI] at hratio
    linarith
  have l7B : ∀ y ∈ iG.carrier,
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = y := by
    intro y hy
    exact awx y (iAv hy) (fZQ y hy).le
  have bRQ : x ∈ iG.carrier := iG.aCA hx
  rw [iG.aCZ_chain_union] at bRQ
  obtain ⟨i, hxi⟩ := mem_iUnion.mp bRQ
  obtain ⟨S, hS, aap⟩ := iG.chain.selected i.val i.property
  obtain ⟨N, hN, _⟩ := R.ayI hS
  have o7 : (iG.chain.b9 i.val).carrier = N.carrier :=
    aap.aCZ.trans (congrArg d9.carrier hN)
  have hNU : N.carrier ⊆ iG.carrier := by
    rw [← o7, iG.aCZ_chain_union]
    exact subset_iUnion (fun j : {j // j ∈ iG.chain.shape.active} =>
      (iG.chain.b9 j.val).carrier) i
  have hsep : (N.atU kF).IsSeparating := by
    have h := R.fPF S (R.ayI hS)
    rwa [hN] at h
  have aj7 : ∀ y ∈ N.lK,
      Q.arD y < 8 * H.constant * rho⁻¹ ^ 2 := by
    intro y hy
    have hyi : y ∈ (iG.chain.b9 i.val).carrier :=
      o7.symm ▸ N.abQ hy
    have hratio := (iG.chain.b9 i.val).gJO
      (Q.extension.extended.connection T)
      ((iG.chain.aaX i.val i.property).trans_le iG.aBZ) hyi hxi
    rw [← Q.bcI, bEx] at hratio
    nlinarith
  obtain ⟨horn, fq, hsub, k, hk⟩ :=
    e.l7x iG hclosed cW n htail hε N hNU hsep l7B
  refine ⟨horn, hsub.trans iAv, ⟨k, hk⟩, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro y hy iAu
    have h := fZQ y (hsub hy)
    have aflr : Q.arD y ≤ rho⁻¹ ^ 2 := iAu
    nlinarith [mul_le_mul_of_nonneg_right hconstant hqpos.le]
  · intro y hy
    exact aj7 y (fq ▸ hy)
  · intro y hy
    have h := aj7 y (fq ▸ hy)
    have cSy : 2 * H.constant ≤ H.constant ^ 2 := by nlinarith [H.an2]
    have hmul := mul_le_mul_of_nonneg_right cSy hqpos.le
    have hid : (rho / (2 * H.constant))⁻¹ ^ 2 =
        4 * H.constant ^ 2 * rho⁻¹ ^ 2 := by
      rw [inv_div, div_eq_mul_inv]
      ring
    rw [← Q.bcI, hid]
    linarith
end PoincareMT.arM
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T} (horn : apt E epsilon)
theorem l7t
    (A : aKf.{u}) (hεpos : 0 < epsilon)
    (hA : epsilon ≤ A.l8)
    (N : d9 (E.extended.metric T)) (hN : N.epsilon ≤ 1 / 200)
    (hsub : N.carrier ⊆ horn.carrier)
    (K : Set (E.extended.slice T).carrier) (hKsub : K ⊆ horn.carrier)
    (cW : frontier K = N.lK) (hint : (interior K).Nonempty) :
    ¬ Qe K := by
  obtain ⟨Q⟩ := horn.ybZ A hεpos hA
  have hε := hA.trans A.b2j
  obtain ⟨_, _, _, _, _, hsep⟩ := horn.l7u hε N hN
    (hsub (N.abQ N.aay))
  exact Q.iG.l7t
    (Q.aaX.trans_le hε) N hN (hsub.trans Q.aCA) hsep K
    (hKsub.trans Q.aCA) cW hint
end PoincareMT.apt
namespace PoincareMT.bcK
variable {F : uO.{u}} {T epsilon delta rho : ℝ}
  {E : awo F T} {horn : apt E epsilon}
  {N : aIR E delta}
theorem ybW (cut : bcK horn N rho)
    (A : aKf.{u}) (hεpos : 0 < epsilon)
    (hA : epsilon ≤ A.l8) (hdelta : delta ≤ 1 / 200)
    (hN : N.carrier ⊆ horn.carrier) :
    (∃ D : bk1 (N.atU (hdelta.trans_lt (by norm_num))),
      D.tail = cut.carrier) ∨
    (∃ D : bk1 (N.reversed.atU (hdelta.trans_lt (by norm_num))),
      D.tail = cut.carrier) := by
  let kF : delta < 1 / 2 := hdelta.trans_lt (by norm_num)
  rcases cut.yb0 kF hN with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨K, hK, hKsub, cW, hint⟩ := h
    exact False.elim (horn.l7t A hεpos hA
      (N.atU kF) hdelta hN K hKsub cW hint hK)
end PoincareMT.bcK
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qd (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qf M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem ycd
    (Q : arM H)
    (A : aKf.{u}) (hA : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (rho : ℝ) (jD : 0 < rho) (eyg : rho < H.r₀)
    (hconstant : 1 ≤ H.constant) (cQ : H.constant ≤ 99)
    (lP : ∃ x ∈ K.component, Q.arD x ≤ rho⁻¹ ^ 2) :
    ∃ horn : apt Q.extension (anJ * H.epsilon),
      horn.carrier ⊆ K.component ∧
      Disjoint horn.carrier {x | Q.arD x ≤ rho⁻¹ ^ 2} ∧
      (∃ n : ℕ, Subtype.val '' e.tail n ⊆ horn.carrier) ∧
      cJ9 horn (rho / (2 * H.constant)) ∧
      ∀ x ∈ horn.aa4,
        Q.arD x < 8 * H.constant * rho⁻¹ ^ 2 := by
  have hε : anJ * H.epsilon ≤ 1 / 200 := hA.trans A.b2j
  have kF : anJ * H.epsilon < 1 / 2 := hε.trans_lt (by norm_num)
  have hqpos : 0 < rho⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr jD)
  have pWm : H.r₀⁻¹ ^ 2 < rho⁻¹ ^ 2 := by
    have hi := (inv_lt_inv₀ H.cnQ jD).mpr eyg
    nlinarith [inv_pos.mpr H.cnQ, inv_pos.mpr jD]
  have oW : rho⁻¹ ^ 2 < 2 * H.constant * rho⁻¹ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hconstant hqpos.le]
  obtain ⟨n, X, hclosed, hconn, xO, htail, _, hbound,
    ⟨x, hx, bEx⟩, cW, _⟩ :=
    Q.jXw K e (2 * H.constant * rho⁻¹ ^ 2)
      (by obtain ⟨y, hy, hyR⟩ := lP; exact ⟨y, hy, hyR.trans_lt oW⟩)
  have l7A : ∀ y ∈ X,
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = y := by
    intro y hy
    exact Q.pWe cQ K e
      (xO hy) (pWm.trans (oW.trans_le (hbound y hy)))
  obtain ⟨R⟩ := Q.l7z A hA K e X hconn n htail l7A
  let iG := R.iG
  have l6L : iG.epsilon = anJ * H.epsilon := R.aaX
  have iAv : iG.carrier ⊆ K.component := by
    intro y hy
    rw [iG.aCZ_chain_union] at hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    have hcenter := xO (R.fhU i.val i.property)
    have heq : connectedComponent (iG.chain.b9 i.val).center = K.component := by
      rw [K.arX] at hcenter ⊢
      exact (connectedComponent_eq hcenter).symm
    rw [← heq]
    exact (iG.chain.b9 i.val).bhJ hyi
  have fZQ : ∀ y ∈ iG.carrier, rho⁻¹ ^ 2 < Q.arD y := by
    intro y hy
    rw [iG.aCZ_chain_union] at hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    let N := iG.chain.b9 i.val
    have hNε : N.epsilon ≤ 1 / 200 :=
      (iG.chain.aaX i.val i.property).trans_le iG.aBZ
    have hcenter := hbound N.center (R.fhU i.val i.property)
    have hratio := N.gJO
      (Q.extension.extended.connection T) hNε
      (N.abQ N.aay) hyi
    rw [← Q.bcI] at hratio
    nlinarith [mul_le_mul_of_nonneg_right hconstant hqpos.le]
  have l7B : ∀ y ∈ iG.carrier,
      ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = y := by
    intro y hy
    exact Q.pWe cQ K e (iAv hy)
      (pWm.trans (fZQ y hy))
  have bRQ : x ∈ iG.carrier := iG.aCA hx
  rw [iG.aCZ_chain_union] at bRQ
  obtain ⟨i, hxi⟩ := mem_iUnion.mp bRQ
  obtain ⟨S, hS, aap⟩ := iG.chain.selected i.val i.property
  have hsource := R.ayI hS
  obtain ⟨N, hN, _⟩ := hsource
  have o7 : (iG.chain.b9 i.val).carrier = N.carrier := by
    exact aap.2.2.2.1.trans (congrArg d9.carrier hN)
  have aaW : (iG.chain.b9 i.val).lK = N.lK := by
    exact aap.2.2.2.2.1.trans (congrArg d9.lK hN)
  have hNU : N.carrier ⊆ iG.carrier := by
    rw [← o7, iG.aCZ_chain_union]
    exact subset_iUnion (fun j : {j // j ∈ iG.chain.shape.active} =>
      (iG.chain.b9 j.val).carrier) i
  have hsep : (N.atU kF).IsSeparating := by
    have h := R.fPF S (R.ayI hS)
    rwa [hN] at h
  have aj7 : ∀ y ∈ N.lK,
      Q.arD y < 4 * H.constant * rho⁻¹ ^ 2 := by
    intro y hy
    have hyi : y ∈ (iG.chain.b9 i.val).carrier := by
      rw [o7]
      exact N.abQ hy
    have hratio := (iG.chain.b9 i.val).gJO
      (Q.extension.extended.connection T)
      ((iG.chain.aaX i.val i.property).trans_le iG.aBZ) hyi hxi
    rw [← Q.bcI, bEx] at hratio
    nlinarith
  obtain ⟨horn, fq, hsub, k, hk⟩ :=
    e.l7x iG hclosed cW n htail hε N hNU hsep l7B
  refine ⟨horn, hsub.trans iAv,
    disjoint_left.mpr (fun y hy iAu => (fZQ y (hsub hy)).not_ge iAu),
    ⟨k, hk⟩, ?_, ?_⟩
  · intro y hy
    rw [fq] at hy
    rw [← Q.bcI]
    have hC : H.constant ≤ H.constant ^ 2 := by
      nlinarith [sq_nonneg (H.constant - 1)]
    have hid : (rho / (2 * H.constant))⁻¹ ^ 2 =
        4 * H.constant ^ 2 * rho⁻¹ ^ 2 := by
      rw [inv_div, div_eq_mul_inv]
      ring
    rw [hid]
    nlinarith [aj7 y hy, mul_le_mul_of_nonneg_right hC hqpos.le]
  · intro y hy
    rw [fq] at hy
    have mo := mul_pos H.an2 hqpos
    nlinarith [aj7 y hy]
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
  [Qd (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qf M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem yb6 (Q : arM H)
    (aHs : anJ * H.epsilon ≤ 1 / 200)
    (K : aRs Q.extension) (e : av6 K)
    (X : Set (Q.extension.extended.slice T).carrier)
    (iG : auu (Q.extension.extended.metric T) X)
    (q : ℝ) (hq : H.r₀⁻¹ ^ 2 < q) (hconstant : 1 ≤ H.constant)
    (hclosed : IsClosed X) (xO : X ⊆ K.component)
    (cW : ∀ x ∈ frontier X, Q.arD x = q)
    (k : ℕ) (htail : Subtype.val '' e.tail k ⊆ X)
    (nW : ∃ x ∈ K.component, Q.arD x < 4 * H.constant * q) :
    ∃ (n : ℕ) (Z : Set (Q.extension.extended.slice T).carrier),
      IsClosed Z ∧ IsConnected Z ∧ Qe (frontier Z) ∧
      Z ⊆ interior X ∧ Subtype.val '' e.tail n ⊆ Z ∧
      (∀ x ∈ Z, 4 * H.constant * q ≤ Q.arD x) ∧
      (∃ x ∈ Z, Q.arD x = 4 * H.constant * q) ∧
      (∀ x ∈ Z, ∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x) ∧
      ∀ N : aIR Q.extension (anJ * H.epsilon), N.center ∈ Z →
        N.carrier ⊆ interior X ∧ ∀ x ∈ N.carrier,
          ∃ P : aIR Q.extension (anJ * H.epsilon), P.center = x := by
  obtain ⟨n, Z, b4N, gJP, _, dVi, _, eyf, cka, cAi, _⟩ :=
    Q.jXw K e (4 * H.constant * q) nW
  have hqpos : 0 < q := lt_of_le_of_lt (sq_nonneg _) hq
  have oW : q < 4 * H.constant * q := by
    nlinarith [mul_le_mul_of_nonneg_right hconstant hqpos.le]
  have hdisjoint : Disjoint Z (frontier X) := by
    refine disjoint_left.mpr fun x hx hxf => ?_
    exact (oW.trans_le (eyf x hx)).ne' (cW x hxf)
  have hZX : Z ⊆ interior X := by
    apply Poincare.Topology.beV
      gJP.isPreconnected hdisjoint
    obtain ⟨p, hp⟩ := (e.bJe (max n k)).nonempty
    have hpZ : p.val ∈ Z := dVi ⟨p, e.nested (le_max_left _ _) hp, rfl⟩
    have hpX : p.val ∈ X := htail ⟨p, e.nested (le_max_right _ _) hp, rfl⟩
    refine ⟨p.val, hpZ, ?_⟩
    by_contra hni
    exact disjoint_left.mp hdisjoint hpZ ⟨subset_closure hpX, hni⟩
  refine ⟨n, Z, b4N, gJP, cAi, hZX, dVi, eyf, cka, ?_, ?_⟩
  · intro x hx
    apply Q.pWi aHs K e X iG q hclosed xO
      cW (interior_subset (hZX hx)) (hq.trans (oW.trans_le (eyf x hx)))
    have hmul : 0 < H.constant * q := mul_pos H.an2 hqpos
    linarith [eyf x hx]
  · intro N hN
    exact Q.yb7
      aHs K e X iG q
      hq hconstant hclosed xO cW N (interior_subset (hZX hN)) (eyf _ hN)
end PoincareMT.arM
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T} (horn : apt E epsilon)
theorem yem
    {delta : ℝ} (N : aIR E delta) (hdelta : delta < 1 / 2)
    (hN : N.carrier ⊆ horn.carrier) (C : bk1 (N.atU hdelta))
    {p : (E.extended.slice T).carrier}
    (edk : p ∈ connectedComponent N.center) (hpC : p ∉ C.tail)
    (hpH : p ∉ horn.carrier) : C.tail ⊆ horn.carrier := by
  obtain ⟨U, V, hUo, hVo, hUc, _, hdis, hcover, _, _, _, _, _, hVH, _⟩ :=
    horn.pW3 N hdelta hN
  have hV : V ⊆ horn.carrier := subset_closure.trans hVH
  have btb : C.tail ⊆ U ∪ V := by
    rw [hcover]
    exact fun x hx => ⟨C.l8d hx,
      disjoint_left.mp C.l7o hx⟩
  rcases C.jXN.isPreconnected.subset_or_subset hUo hVo hdis btb with h | h
  · have hpU : p ∈ U := by
      have ffo : p ∈ U ∪ V := by
        rw [hcover]
        exact ⟨edk, fun hs => hpH (hN (N.abQ hs))⟩
      exact ffo.resolve_right (fun hv => hpH (hV hv))
    have hUC : U ⊆ C.tail := by
      rw [C.arX]
      apply hUc.isPreconnected.subset_connectedComponentIn
        (h (C.dDZ C.dDY))
      intro x hx
      exact (hcover ▸ (show x ∈ U ∪ V from Or.inl hx)).2
    exact False.elim (hpC (hUC hpU))
  · exact h.trans hV
end PoincareMT.apt
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E} (e : av6 K)
theorem yej
    {epsilon delta rho constant h : ℝ} (horn : apt E epsilon)
    (N P : aIR E delta) (hdelta : delta ≤ 1 / 200)
    (kF : delta < 1 / 2) (C : bk1 (N.atU kF))
    (D : bcK horn P rho)
    (jD : 0 < rho) (hconstant : 0 < constant) (hh : 0 < h)
    (hhd : h ≤ rho * delta) (hhC : h ≤ rho / (2 * constant))
    (oW : (E.extended.connection T).aF N.center = h⁻¹ ^ 2)
    (fq : ∀ x ∈ horn.aa4,
      (E.extended.connection T).aF x < 32 * constant * rho⁻¹ ^ 2)
    (hP : P.carrier ⊆ horn.carrier) (nZ : (N.carrier ∩ P.carrier).Nonempty)
    {p : (E.extended.slice T).carrier}
    (edk : p ∈ connectedComponent N.center) (hpC : p ∉ C.tail)
    (hpH : p ∉ horn.carrier)
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ C.tail) :
    ∃ m, n ≤ m ∧ Subtype.val '' e.tail m ⊆ D.carrier := by
  have hNH : N.carrier ⊆ horn.carrier :=
    horn.yeh N hdelta jD hconstant hh
      hhd hhC oW fq (nZ.mono (inter_subset_inter_right _ hP))
  exact e.pV5 D n
    (htail.trans (horn.yem N kF hNH C
      edk hpC hpH))
end PoincareMT.av6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.bk1
variable {M : Type u} [Qb M]
  [Qd (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qf M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {N P : d9 g}
theorem yee
    (C : bk1 N) (D : bk1 P)
    (connection : aO g) (rho : ℝ)
    (ach : Disjoint N.carrier P.carrier)
    (lP : N.center ∈ boZ connection rho)
    (hC : Disjoint {x | connection.aF x ≤ rho⁻¹ ^ 2} (closure C.tail))
    (hD : Disjoint {x | connection.aF x ≤ rho⁻¹ ^ 2} (closure D.tail)) :
    Disjoint C.tail D.tail ∨ C.tail ⊆ D.tail ∨ D.tail ⊆ C.tail := by
  by_cases hdis : Disjoint C.tail D.tail
  · exact Or.inl hdis
  obtain ⟨x, hxC, hxD⟩ := not_disjoint_iff.mp hdis
  obtain ⟨p, hp, hNp⟩ := lP
  have hpN : p ∈ connectedComponent N.center := by
    rw [← connectedComponent_eq hNp]
    exact mem_connectedComponent
  have hcomp : connectedComponent N.center = connectedComponent P.center :=
    (connectedComponent_eq (C.l8d hxC)).trans
      (connectedComponent_eq (D.l8d hxD)).symm
  exact C.yef D ach
    ⟨hpN, disjoint_left.mp hC hp⟩ ⟨hcomp ▸ hpN, disjoint_left.mp hD hp⟩
theorem yeg {ι : Type v}
    (connection : aO g) (rho : ℝ)
    (N : ι → d9 g) (cuts : ∀ i, bk1 (N i)) (s : Finset ι)
    (ach : (s : Set ι).Pairwise fun i j => Disjoint (N i).carrier (N j).carrier)
    (lP : ∀ i ∈ s, (N i).center ∈ boZ connection rho)
    (kO : ∀ i ∈ s, Disjoint {x | connection.aF x ≤ rho⁻¹ ^ 2}
      (closure (cuts i).tail)) :
    ∃ t : Finset ι, t ⊆ s ∧
      (t : Set ι).Pairwise (fun i j => Disjoint (cuts i).tail (cuts j).tail) ∧
      (∀ i ∈ s, ∃ j ∈ t, (cuts i).tail ⊆ (cuts j).tail) ∧
      (⋃ i ∈ t, (cuts i).tail) = ⋃ i ∈ s, (cuts i).tail := by
  classical
  let t := s.filter fun i => Maximal (· ∈ s.image (fun j => (cuts j).tail)) (cuts i).tail
  have hts : t ⊆ s := Finset.filter_subset _ _
  have aDj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (cuts i).tail ≠ (cuts j).tail := by
    intro i hi j hj hij heq
    have hs : (N i).lK = (N j).lK :=
      (cuts i).frontier_eq.symm.trans ((congrArg frontier heq).trans (cuts j).frontier_eq)
    exact disjoint_left.mp (ach hi hj hij)
      ((N i).abQ (N i).aay)
      ((N j).abQ (hs ▸ (N i).aay))
  have hdis : (t : Set ι).Pairwise fun i j => Disjoint (cuts i).tail (cuts j).tail := by
    intro i hi j hj hij
    have his := hts hi
    have hjs := hts hj
    rcases (cuts i).yee (cuts j) connection rho
      (ach his hjs hij) (lP i his) (kO i his) (kO j hjs) with h | h | h
    · exact h
    · exact False.elim (aDj i his j hjs hij
        ((Finset.mem_filter.mp hi).2.eq_of_subset (Finset.mem_image.mpr ⟨j, hjs, rfl⟩) h))
    · exact False.elim (aDj j hjs i his hij.symm
        ((Finset.mem_filter.mp hj).2.eq_of_subset (Finset.mem_image.mpr ⟨i, his, rfl⟩) h))
  have hcover : ∀ i ∈ s, ∃ j ∈ t, (cuts i).tail ⊆ (cuts j).tail := by
    intro i hi
    obtain ⟨V, hV, hmax⟩ := (s.image (fun j => (cuts j).tail)).exists_le_maximal
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    obtain ⟨j, hj, hjV⟩ := Finset.mem_image.mp hmax.1
    refine ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, ?_⟩
    · simpa only [hjV] using hmax
    · simpa only [hjV] using hV
  refine ⟨t, hts, hdis, hcover, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hts hi, hxi⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, hij⟩ := hcover i hi
    exact mem_iUnion₂.mpr ⟨j, hj, hij hxi⟩
end PoincareMT.bk1
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aho
theorem x60
    (g9 : kD.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ (A : aKf.{u})
        {M : Type u} [Qb M]
        [Qd (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qf M] [Qh M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        anJ * H.epsilon ≤ A.l8 →
        (∀ hΩ : H.reference.anV.Nonempty,
          ∀ x : ((H.bA6 g9 hΩ).extended.slice T).carrier,
            H.r₀⁻¹ ^ 2 < ((H.bA6 g9 hΩ).extended.connection T).aF x →
              jVz (H.bA6 g9 hΩ) x
                (anJ * H.epsilon) (2 * H.constant)) →
        Nonempty (bjx H) := by
  obtain ⟨εH, hεH, cQ, cTB⟩ := av6.x0I.{u}
  have xg := cf6
  have htwo := gIN
  refine ⟨εH / anJ, div_pos hεH xg, ?_, ?_⟩
  · apply le_trans _ cQ
    exact (div_le_iff₀ xg).2 (by nlinarith)
  intro A M _ _ _ _ _ _ _ _ F T H hε hA ae8
  classical
  by_cases hΩ : H.reference.anV.Nonempty
  · let E := H.bA6 g9 hΩ
    have dEg : ∀ x : (E.extended.slice T).carrier,
        H.r₀⁻¹ ^ 2 < (E.extended.connection T).aF x →
          aRg (F := E.extended) T x
            (anJ * H.epsilon) (2 * H.constant) := ae8 hΩ
    obtain ⟨jG, kZ⟩ := H.x66 g9
    refine ⟨{
      jVA := H.l4B g9
      pOO := H.xZL g9
      extension := E
      bek := H.eVZ g9
      eVz := H.x67 g9
      gIP := H.x68 g9
      iyp := H.x69 g9
      l2C := H.x7a g9
      pOP := H.pT4 g9
      eVA := E.extended.metric T
      l2D := rfl
      arD := (E.extended.connection T).aF
      bcI := rfl
      dBA := jG
      fYN := kZ
      l2E := H.x7b g9
      cCz := H.fol g9
      pOQ := H.x7c g9
      iyq := H.x7d g9
      jVB := H.x7g g9
      jVC := H.x7h g9
      pOR := H.x7i g9
      l2F := H.x7j g9 hΩ
      l2G := fun x => ⟨x7k E x, rfl⟩
      l2H := fun K e => cTB E K e A
        (mul_pos xg H.epsilon_pos) (mul_pos (by norm_num) H.an2)
        (by nlinarith [(le_div_iff₀ xg).1 hε]) hA jG kZ dEg
      iyr := dEg
    }⟩
  · exact ⟨H.xZN (Set.not_nonempty_iff_eq_empty.mp hΩ)⟩
end PoincareMT.aho
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
theorem xaN
    (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ {g₀ : k5}
      (E : agj g₀)
      (t : ℕ → ℝ) (x : ℕ → cZ)
      (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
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
        IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
        ∀ y ∈ N.aa4, ∃ V : Set L.limit.carrier.carrier,
          IsOpen V ∧ y ∈ V ∧ ∀ᶠ k in atTop, ∀ w ∈ V,
            let f : L.limit.rS.carrier → cZ := fun z =>
              ((L.embedding k).forward 0
                ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
            ∃ r : ℝ, 0 < r ∧
              aem (E.flow.metric (t (L.subsequence k)))
                (E.flow.connection (t (L.subsequence k)))
                  ((E.flow.metric (t (L.subsequence k))).ball (f w) r) = r⁻¹ ^ 2 ∧
              closure ((E.flow.metric (t (L.subsequence k))).ball (f w) r) ⊆ f '' N.carrier ∧
              IsCompact (closure ((E.flow.metric (t (L.subsequence k))).ball (f w) r)) := by
  obtain ⟨a2X, fSH, hscalar⟩ := xcm P.curvature
  let epsilon := min a2X (1 / 100)
  have he : 0 < epsilon := lt_min fSH (by norm_num)
  have aZV : epsilon ≤ 1 / 24 := (min_le_right _ _).trans (by norm_num)
  have xcn : 8 < epsilon⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ he]
    have h := min_le_right a2X (1 / 100 : ℝ)
    dsimp only [epsilon]
    nlinarith
  refine ⟨epsilon / 4, div_pos he (by norm_num), ?_⟩
  intro g₀ E t x ht hR L j
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro N cQH hcompact hU y hy
  let : MetricSpace L.limit.carrier.carrier :=
    Proofs.M09.btR (L.limit.flow.metric 0)
  have bxk (r : ℝ) (hr : 0 < r) :
      (L.limit.flow.metric 0).ball y r = Metric.ball y r := by
    ext z
    change (L.limit.flow.metric 0).edist y z < ENNReal.ofReal r ↔ dist z y < r
    rw [← Proofs.M09.ebu (L.limit.flow.metric 0), edist_dist, dist_comm]
    exact ENNReal.ofReal_lt_ofReal_iff hr
  obtain ⟨r₀, hr₀, dUq⟩ :=
    Metric.mem_nhds_iff.mp (N.rO.mem_nhds (N.aoY hy))
  let S := N.tZ.scale⁻¹ ^ 2
  have hS : 0 < S := sq_pos_of_pos (inv_pos.mpr N.tZ.iO)
  let d := min r₀ (1 / (4 * Real.sqrt S))
  have hd : 0 < d := lt_min hr₀ (by positivity)
  let V := Metric.ball y d
  have hinner : (L.limit.flow.metric 0).ball y d ⊆ N.carrier := by
    rw [bxk d hd]
    exact (Metric.ball_subset_ball (min_le_left _ _)).trans dUq
  obtain ⟨km, hjm, d7⟩ := fWl
    P E t x ht hR L j (closure N.carrier) hcompact hU 3 (by norm_num)
  have agz : closure N.tZ.carrier ⊆ L.exhaustion.space j :=
    (closure_mono N.aEz).trans hU
  have hde : N.tZ.epsilon ≤ epsilon / 4 := by
    rw [N.aA0]
    exact cQH
  have amm := xbu P E.atlas E t x ht hR L
    N.tZ j agz epsilon he hde
  have ifR : y ∈ N.tZ.lK := N.ar5 ▸ hy
  obtain ⟨⟨q, s⟩, hs, hpoint⟩ := N.tZ.amF ▸ ifR
  have hs0 : s = 0 := hs.2
  subst s
  refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self hd, ?_⟩
  filter_upwards [eventually_ge_atTop km, amm] with k hkm xco
  intro w hw
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (L.embedding k).iO
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  let phi := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero htime
  let f : L.limit.carrier.carrier → cZ := fun z =>
    ((L.embedding k).forward 0 hzero z).val
  have hsource : N.carrier ⊆ phi.source := fun z hz =>
    L.exhaustion.avu (hjm.trans hkm) (hU (subset_closure hz))
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f N.carrier := phi.contMDiffOn_toFun.mono hsource
  have hnorm (z : L.limit.carrier.carrier) (hz : z ∈ N.carrier)
      (v : TangentSpace (𝓡 3) z) :
      (E.flow.metric (t (L.subsequence k))).cV (f z)
          (mfderiv (𝓡 3) (𝓡 3) f z v) ≤
        (2 / Real.sqrt Q) * (L.limit.flow.metric 0).cV z v := by
    have h := (abs_le.mp (d7 k hkm z (subset_closure hz) v)).2
    change Q * (E.flow.metric (t (L.subsequence k))).inner (f z)
        (mfderiv (𝓡 3) (𝓡 3) f z v) (mfderiv (𝓡 3) (𝓡 3) f z v) -
      (L.limit.flow.metric 0).inner z v v ≤ 3 * (L.limit.flow.metric 0).inner z v v at h
    have hbound := lN.gGB (L.limit.flow.metric 0)
      (E.flow.metric (t (L.subsequence k))) f z v hQ (by norm_num : (0 : ℝ) ≤ 4)
      (by linarith)
    rw [Real.sqrt_div (by norm_num) Q] at hbound
    norm_num at hbound
    exact hbound
  have hmap := lN.pAC (L.limit.flow.metric 0)
    (E.flow.metric (t (L.subsequence k))) f N.rO hf
    (div_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr hQ)) y hinner hnorm
  have hwball : w ∈ (L.limit.flow.metric 0).ball y d := (bxk d hd).symm ▸ hw
  have xcp := hmap ⟨w, hwball, rfl⟩
  have aao : (2 / Real.sqrt Q) * d ≤ 1 / (2 * Real.sqrt (S * Q)) := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right r₀ (1 / (4 * Real.sqrt S)))
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg Q))
    have heq : (2 / Real.sqrt Q) * (1 / (4 * Real.sqrt S)) =
        1 / (2 * Real.sqrt (S * Q)) := by
      rw [Real.sqrt_mul hS.le]
      field_simp
      ring
    exact hmul.trans_eq heq
  obtain ⟨patch, jU, o7, lZ⟩ := xco
  have ckH : patch.coordinate (q, 0) = f y := by
    rw [jU]
    exact congrArg f hpoint
  have iJ : f w ∈ (E.flow.metric (t (L.subsequence k))).ball
      (patch.coordinate (q, 0)) (1 / (2 * Real.sqrt (S * Q))) := by
    rw [ckH]
    exact xcp.trans_le (ENNReal.ofReal_le_ofReal aao)
  have hfloor := hscalar epsilon he (min_le_left _ _) E.atlas
    (E.flow.metric (t (L.subsequence k))) (E.flow.connection (t (L.subsequence k)))
    (S * Q) (mul_pos hS hQ) _ patch q lZ
    (E.bk5 _ (ht (L.subsequence k)) _)
  have bFH : Continuous (E.flow.connection (t (L.subsequence k))).aF :=
    (Proofs.M09.b1D P.curvature
      (E.flow.connection (t (L.subsequence k)))).continuous
  obtain ⟨r, hr, _, jg, aRG, iun⟩ :=
    patch.xcq E.atlas
      (E.flow.metric (t (L.subsequence k))) (E.flow.connection (t (L.subsequence k)))
      (E.complete _ (ht (L.subsequence k))) bFH (S * Q) (mul_pos hS hQ)
      he aZV xcn lZ q hfloor (f w) iJ
  exact ⟨r, hr, jg,
    aRG.trans (o7.trans (image_mono N.aEz)), iun⟩
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
theorem gGj
    (g : RiemannianMetric 3 cZ) (hcomplete : mC g) :
    Tendsto (acJ g) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  obtain ⟨r, _, hR⟩ := pxO g hcomplete R
  exact (eventually_ge_atTop r).mono
    (fun u hu => hR.le.trans ((aRr g).monotone hu))
theorem lRe
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (hcomplete : mC g) (hsec : D.ahW)
    {c : ℝ} (hc : 0 < c) {K : Set cZ} (hK : Qe K)
    (hfloor : ∀ x, x ∉ K → c ≤ D.aF x)
    {r : ℝ} (hr : 0 < r) : arC g r ^ 2 ≤ 2 / c := by
  have itA (u : ℝ) (hu : 0 < u) : bGi g u ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cnw g hu).le)
        (gGk D nY hsec hu)
    · exact (az8 g u).le
  have hscalar (u : ℝ) (hu : 0 < u) : D.aF (u • e 2) =
      2 * (1 - aCS g u ^ 2) / arC g u ^ 2 -
        4 * bGi g u / arC g u := by
    rw [itB D nY hu]
    calc
      _ = 2 * (cB5 g u / aEZ g u) +
          4 * (a0W g u / ai8 g u) := by ring
      _ = _ := by
        rw [fWd g hu,
          gGl g hu]
        ring
  have j6 : ∀ᶠ u in atTop,
      c ≤ 2 * (1 - aCS g u ^ 2) / arC g u ^ 2 -
        4 * bGi g u / arC g u := by
    obtain ⟨B, hB, hbound⟩ := hK.isBounded.exists_pos_norm_le
    filter_upwards [eventually_gt_atTop B] with u hu
    have hu0 : 0 < u := hB.trans hu
    rw [← hscalar u hu0]
    apply hfloor
    intro hmem
    have hh := hbound (u • e 2) hmem
    have heq : ‖u • e 2‖ = u := by
      simp [e, norm_smul, Real.norm_eq_abs, abs_of_pos hu0]
    rw [heq] at hh
    exact not_le_of_gt hu hh
  exact w23
    (fun u hu => cnw g hu)
    (fun u hu => ewC g hu)
    (fun u hu => fme g hu)
    (fun u _ => bGj g u)
    (fun u _ => cTf g u)
    (gGj g hcomplete) itA hc j6 hr
end PoincareMT.lN.Uniqueness
namespace PoincareMT.agj
open lN.Uniqueness
theorem w24
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {t r : ℝ}
    (ht : t ∈ Ico 0 E.flow.base.lifetime) (hr : 0 < r) :
    arC (E.flow.metric t) r ^ 2 ≤ 4 * (1 - t) := by
  obtain ⟨K, hK, hfloor⟩ := E.w25 P ht
  have htone : t < 1 := E.aNY ▸ ht.2
  have hc : 0 < 1 / (2 * (1 - t)) := by positivity
  have h := lRe (E.flow.connection t)
    (E.apb t ht) (E.complete t ht) (E.bk5 t ht)
    hc hK (fun x hx => (hfloor x hx).le) hr
  convert h using 1
  field_simp
  ring
theorem w26
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {t : ℝ}
    (ht : t ∈ Ico 0 E.flow.base.lifetime) {x : cZ} (hx : x ≠ 0)
    (v : cZ) (hv : inner ℝ x v = 0) :
    (E.flow.metric t).inner x v v ≤ 4 * (1 - t) * (‖v‖ ^ 2 / ‖x‖ ^ 2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrad := E.w24 P ht hr
  have gwC : ‖x‖ ^ 2 * aEZ (E.flow.metric t) ‖x‖ ≤
      4 * (1 - t) := by
    simpa only [arC, mul_pow,
      Real.sq_sqrt (a1W (E.flow.metric t) ‖x‖).le] using hrad
  rw [lRf (E.flow.metric t) (E.apb t ht) hx,
    hv, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  calc
    _ = (‖x‖ ^ 2 * aEZ (E.flow.metric t) ‖x‖) *
        (‖v‖ ^ 2 / ‖x‖ ^ 2) := by field_simp [hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right gwC (div_nonneg (sq_nonneg _) (sq_nonneg _))
theorem w27
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {x : cZ} (hx : x ≠ 0)
    (v : cZ) (hv : v ≠ 0) (horth : inner ℝ x v = 0) :
    Tendsto (fun t => (E.flow.metric t).inner x v v) (𝓝[<] 1) (𝓝 0) := by
  apply squeeze_zero'
    (Eventually.of_forall (fun t => ((E.flow.metric t).pos x v hv).le))
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with t ht htpos
    exact E.w26 P
      ⟨htpos.le, E.aNY.symm ▸ ht⟩ hx v horth
  · have hcont : Continuous (fun t : ℝ => 4 * (1 - t) * (‖v‖ ^ 2 / ‖x‖ ^ 2)) := by
      fun_prop
    simpa only [sub_self, mul_zero, zero_mul] using
      (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
private theorem w28 (x : cZ) :
    ∃ v : cZ, v ≠ 0 ∧ inner ℝ x v = 0 := by
  let e (i : Fin 3) : cZ := EuclideanSpace.single i 1
  by_cases hx : x 0 = 0
  · refine ⟨e 0, ?_, ?_⟩
    · intro heq
      have h := congrArg (fun v : cZ => v 0) heq
      simp [e] at h
    · simp [e, EuclideanSpace.inner_single_right, hx]
  · refine ⟨(-x 1) • e 0 + x 0 • e 1, ?_, ?_⟩
    · intro heq
      have h := congrArg (fun v : cZ => v 1) heq
      apply hx
      simpa [e] using h
    · simp [e, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
      ring
theorem pxP
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {x : cZ} (hx : x ≠ 0) :
    Tendsto (fun t => (E.flow.connection t).aF x) (𝓝[<] 1) atTop := by
  obtain ⟨v, hv, horth⟩ := w28 x
  exact E.w21 P x v hv
    (E.w27 P hx v hv horth)
end PoincareMT.agj
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry CategoryTheory Limits
namespace PoincareMT.aY.aeQ
universe u
local notation "V3" => (Fin 3 → ℝ)
set_option maxHeartbeats 4000000 in
theorem bgl.aaz7
    {E X κ : Type u} {A ι ν : Type*}
    [Qi E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    [Qb X] [T2Space X] [Qb A] [LocallyPathConnectedSpace A]
    [Fintype κ] [DecidableEq κ] [Finite ν] {e : ι → Qa X V3} {R aXC : Set X}
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJK : J ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (g : E → X) (hg : e5 e g K.space) (hgR : MapsTo g K.space R)
    (F : X → E) (hFc : Continuous F) (hFK : MapsTo F R K.space)
    (hFg : ∀ x ∈ K.space, F (g x) = x) (hgF : ∀ x ∈ R, g (F x) = x)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hmark : ∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ J.space)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (hSR : (⋃ i,S i) ⊆ interior R)
    (B : bgl K g (⋃ i,S i))
    (Q : K.acf 3 → Qa X V3)
    (a : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (ha : ∀ s, EqOn ((Q s) ∘ g) (a s) (convexHull ℝ (s.1 : Set E)))
    (kO : Disjoint (⋃ i,S i) (g '' K.vertices))
    (arx : ∀ s, a4S (Q s) (⋃ i,S i) g s.1 (a s))
    (O : κ → Set X) (W : ∀ i, (A × unitInterval) ≃ₜ closure (O i))
    (hO : ∀ i, IsOpen (O i)) (hCR : ∀ i, closure (O i) ⊆ R)
    (hSO : ∀ i, S i ⊆ O i)
    (hcenter : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aa9 : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hCC : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (aoW : aXC = R \ ⋃ i,O i) (hQ : Qe aXC) (akn : j3 e aXC)
    (hno : ank e F aXC)
    (Sb : ν → Set X) (sSb : ∀ i, oG e (Sb i))
    (c3Z : Pairwise fun i j => Disjoint (Sb i) (Sb j))
    (cW : frontier aXC = frontier R ∪ ⋃ i,Sb i)
    (hR : Qe R) (aZc : j3 e R) (hRc : IsConnected R) :
    Fintype.card κ + 1 ≤ Module.finrank (ZMod 2) (a3x.homology R 1) +
      4 * Nat.card (K.acf 3) + J.vertices.ncard := by
  classical
  let M := ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))
  obtain ⟨_,_,_,_,hzero⟩ := B.aaz0 K J hK hJK hpure
    g hg hgR F hFc hFK hFg hgF hF hmark S sS hdis hSR Q a hmap ha kO arx
    O W hO hCR hSO hcenter aa9 hCC aoW hQ akn hno Sb sSb c3Z cW M
  choose Y hY using fun i => aamg (W i)
    ((hSO i).trans subset_closure) (hcenter i)
  let W' (i) : (S i × unitInterval) ≃ₜ closure (O i) :=
    ((Y i).symm.prodCongr (Homeomorph.refl unitInterval)).trans (W i)
  have aaz8 (i) (z) : (W' i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1 :=
    aa9 i ((Y i).symm z.1,z.2)
  obtain ⟨D,hD,hcount⟩ := aaz9 R aXC hR aZc hRc
    S sS O W' aoW hQ akn hO hCR hCC aaz8
  have hz : {v | IsZero (a3x.homology (D v) 1)}.ncard ≤
      4 * Nat.card (K.acf 3) + J.vertices.ncard := hzero D hD
  omega
end PoincareMT.aY.aeQ
end
section
set_option backward.isDefEq.respectTransparency true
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
local notation "Q0" => afz.trans ahg
theorem ab5S
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)}) :
    let R := rG phi ⁻¹' AddCircle.nV p a b
    (∀ side : Bool, ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty ((q5 phi).HomotopyRel
        (q5 psi) (interior (if side then (interior R)ᶜ else R))ᶜ) ∧
      MapsTo (rG psi) (if side then (interior R)ᶜ else R)
        (AddCircle.nV p (if side then b else a) (if side then a + p else b)) ∧
      IsLocallyInjective (fun x : ↥(if side then (interior R)ᶜ else R) => q5 psi x)) →
    ∃ g : H0 ≃ₜ H0,
      bbz e d (bjS (Fin 0) (Fin 3) L0 g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel ⟨g, g.continuous⟩ B0) := by
  intro R rP
  let : Fact (0 < p) := ⟨by norm_num⟩
  let phase : C(X0, C0) := ⟨fun x => (Q0 x).2, (Q0).continuous.snd⟩
  have hopen : IsOpenMap phase := isOpenMap_snd.comp (Q0).isOpenMap
  have zW (psi : C(H0, H0)) : phase.comp (q5 psi) =
      rG psi := by
    ext x
    exact bw3 psi x
  have hcomp : (interior R)ᶜ =
      rG phi ⁻¹' AddCircle.nV p b (a + p) :=
    ejM p (rG phi) ha hab hb cW
  have hN (side : Bool) : (univ : Set X0) ∩ (phase.comp (q5 phi)) ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b) =
        (if side then (interior R)ᶜ else R) := by
    rw [zW, univ_inter]
    cases side
    · rfl
    · exact hcomp.symm
  apply ab5U hd phi F phase hopen
    hab (by linarith : b < a + p)
  · intro side
    dsimp only
    rw [hN side]
    cases side
    · exact he
    · exact he.dHL
  · intro side
    dsimp only
    rw [hN side, zW]
    cases side
    · exact cW
    · exact he.cLC.trans cW
  · intro side
    dsimp only
    obtain ⟨psi, aad, aXE, hmap, hinj⟩ := rP side
    refine ⟨psi, aad, ?_, ?_, ?_⟩
    · rwa [hN side]
    · intro x hx
      change (Q0 (q5 psi x)).2 ∈ _
      rw [bw3]
      exact hmap ((hN side).subset hx)
    · exact hinj.comp_right (Homeomorph.setCongr (hN side)).continuous
        (Homeomorph.setCongr (hN side)).injective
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
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "Q0" => afz.trans ahg
theorem aa8.rso
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3} {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi)) :
    aa8 e d
      (⟨fun x : (univ : Set X0) => (⟨q5 phi x, mem_univ _⟩ : (univ : Set X0)),
        by fun_prop⟩ : C((univ : Set X0), (univ : Set X0))) := by
  have transfer {S T : Set X0} (hS : S = univ) (hT : T = univ)
      (f : C(S, T)) (hf : aa8 e d f)
      (hval : ∀ x : S, (f x : X0) = q5 phi x) :
      aa8 e d
        (⟨fun x : (univ : Set X0) => (⟨q5 phi x, mem_univ _⟩ : (univ : Set X0)),
          by fun_prop⟩ : C((univ : Set X0), (univ : Set X0))) := by
    subst S
    subst T
    convert hf using 1
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (hval x).symm
  exact transfer br7 br7 _ jw (fun _ => rfl)
theorem ab5K
    {N : Set X0} (phi : C(H0, H0)) {u v : ℝ} :
    (⋃ side : Bool, N ∩ aau phi ⁻¹'
      AddCircle.nV p (if side then v else u) (if side then u + p else v)) = N := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  apply le_antisymm (iUnion_subset fun _ => inter_subset_left)
  intro x hx
  let t := AddCircle.equivIco p u (aau phi x)
  have ht : ((t : ℝ) : C0) = aau phi x := AddCircle.coe_equivIco
  by_cases htv : (t : ℝ) ≤ v
  · exact mem_iUnion.mpr ⟨false, hx, t, ⟨t.property.1, htv⟩, ht⟩
  · exact mem_iUnion.mpr ⟨true, hx, t, ⟨(not_le.mp htv).le, t.property.2.le⟩, ht⟩
theorem naV
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {N : Set X0} {phi : C(H0, H0)} {u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hv : v < p)
    (geometry : cFe e N phi u v) :
    ∀ side : Bool,
      let T := fun side : Bool => N ∩ aau phi ⁻¹'
        AddCircle.nV p (if side then v else u) (if side then u + p else v)
      T side ⊆ (interior (T (!side)))ᶜ := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let T := fun side : Bool => N ∩ aau phi ⁻¹'
    AddCircle.nV p (if side then v else u) (if side then u + p else v)
  have h10 : T true ⊆ (interior (T false))ᶜ := by
    intro x hx hi
    have hxN : x ∈ interior N := interior_mono inter_subset_left hi
    exact (kpU (aau phi)
      hu huv (by simpa using hv) (geometry.aHW false).2.1 x hxN).mp hx hi
  have h01 : T false ⊆ (interior (T true))ᶜ := by
    have hreg : closure (interior (T false)) = T false :=
      (geometry.aHW false).1.aJn
    rw [← hreg]
    apply closure_minimal _ isOpen_interior.isClosed_compl
    intro x hx hi
    exact h10 (interior_subset hi) hx
  intro side
  cases side
  · exact h01
  · exact h10
theorem fys.ab5L
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    {N : Set X0} {phi : C(H0, H0)} {u v a b alpha beta : ℝ}
    (hu : 0 < u) (huv : u < v) (hv : v < p)
    (geometry : cFe e N phi u v)
    (family : ∀ side : Bool,
      fys e d phi
        (N ∩ aau phi ⁻¹'
          AddCircle.nV p (if side then v else u) (if side then u + p else v))
        (if side then v else u) (if side then u + p else v) a b alpha beta) :
    ∃ (n : Bool → ℕ) (P : (Σ side : Bool, Fin (n side)) → Set X0),
      (⋃ i, P i) = N ∧
      (∀ i, Qe (P i) ∧ j3 e (P i) ∧
        Nonempty (adW e (P i) (frontier (P i))) ∧
        frontier (P i) = P i ∩ frontier (N ∩ aau phi ⁻¹'
          AddCircle.nV p (if i.1 then v else u) (if i.1 then u + p else v))) ∧
      (∀ i j, i ≠ j → P i ∩ P j ⊆ frontier (P i) ∩ frontier (P j)) ∧
      (∀ side : Bool, (⋃ i : Fin (n side), P ⟨side, i⟩) =
        N ∩ aau phi ⁻¹'
          AddCircle.nV p (if side then v else u) (if side then u + p else v)) ∧
      (∀ side : Bool, Pairwise (fun i j : Fin (n side) => Disjoint (P ⟨side, i⟩) (P ⟨side, j⟩))) ∧
      ∀ i, rsq e d phi (P i)
        (if i.1 then v else u) (if i.1 then u + p else v) a b alpha beta := by
  classical
  choose n P hdis hcover aDX using family
  let T := fun side : Bool => N ∩ aau phi ⁻¹'
    AddCircle.nV p (if side then v else u) (if side then u + p else v)
  have hPT (side : Bool) (i : Fin (n side)) : P side i ⊆ T side :=
    (subset_iUnion (P side) i).trans (hcover side).subset
  have l11 : (⋃ i : Σ side : Bool, Fin (n side), P i.1 i.2) = N := by
    rw [iUnion_sigma]
    simp_rw [hcover]
    exact ab5K phi
  have hsep := naV hu huv hv geometry
  have adq (i j : Σ side : Bool, Fin (n side)) (hne : i ≠ j) :
      P i.1 i.2 ∩ P j.1 j.2 ⊆ frontier (P i.1 i.2) := by
    intro x hx
    by_cases hs : i.1 = j.1
    · rcases i with ⟨s, i⟩
      rcases j with ⟨t, j⟩
      dsimp at hs
      subst t
      exact False.elim (disjoint_left.mp (hdis s (fun h => hne (by cases h; rfl))) hx.1 hx.2)
    · have kH : i.1 = !j.1 := Bool.eq_not_of_ne hs
      rw [(aDX i.1 i.2).2.1.closed.frontier_eq]
      refine ⟨hx.1, ?_⟩
      intro hint
      have rsr := interior_mono (hPT i.1 i.2) hint
      rw [kH] at rsr
      exact hsep j.1 (hPT j.1 j.2 hx.2) rsr
  refine ⟨n, fun i => P i.1 i.2, l11,
    fun i => ⟨(aDX i.1 i.2).1, (aDX i.1 i.2).2.1,
      (aDX i.1 i.2).2.2.1, (aDX i.1 i.2).2.2.2.1⟩,
    ?_, hcover, hdis, fun i => (aDX i.1 i.2).2.2.2.2.2⟩
  intro i j hne x hx
  exact ⟨adq i j hne hx, adq j i hne.symm ⟨hx.2, hx.1⟩⟩
def kqc {ι κ : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (phi : C(H0, H0)) (N : Set X0) (u v a b alpha beta : ℝ) : Prop :=
  ∃ (n : Bool → ℕ) (P : (Σ side : Bool, Fin (n side)) → Set X0)
    (H : ∀ i, ((Icc (if i.1 then v else u) (if i.1 then u + p else v) ×ˢ Icc a b) ×ˢ
      Icc alpha beta) ≃ₜ P i) (g : C(X0, X0)),
    (⋃ i, P i) = N ∧
    (∀ side : Bool, (⋃ i : Fin (n side), P ⟨side, i⟩) =
      N ∩ aau phi ⁻¹'
        AddCircle.nV p (if side then v else u) (if side then u + p else v)) ∧
    (∀ side : Bool, Pairwise (fun i j : Fin (n side) => Disjoint (P ⟨side, i⟩) (P ⟨side, j⟩))) ∧
    (∀ i, Qe (P i) ∧ j3 e (P i) ∧
      Nonempty (adW e (P i) (frontier (P i))) ∧
      frontier (P i) = P i ∩ frontier (N ∩ aau phi ⁻¹'
        AddCircle.nV p (if i.1 then v else u) (if i.1 then u + p else v))) ∧
    (∀ i j, i ≠ j → P i ∩ P j ⊆ frontier (P i) ∩ frontier (P j)) ∧
    aa8 e d
      (⟨fun x : (univ : Set X0) => (⟨g x, mem_univ _⟩ : (univ : Set X0)),
        by fun_prop⟩ : C((univ : Set X0), (univ : Set X0))) ∧
    (∀ i (x : P i), g x = cxq ((H i).symm x)) ∧
    (∀ i (x : P i), (x : X0) ∈ interior (P i) ↔
      ((H i).symm x : E3) ∈ interior
        ((Icc (if i.1 then v else u) (if i.1 then u + p else v) ×ˢ Icc a b) ×ˢ Icc alpha beta)) ∧
    (∀ x ∉ N, g x = q5 phi x) ∧
    ∃ G : (q5 phi).HomotopyRel g (interior N)ᶜ,
      (∀ i t (x : P i), G (t, (x : X0)) ∈ cxq ''
        ((Icc (if i.1 then v else u) (if i.1 then u + p else v) ×ˢ Icc a b) ×ˢ Icc alpha beta)) ∧
      ∀ t x, x ∈ ⋃ side : Bool, frontier (N ∩ aau phi ⁻¹'
        AddCircle.nV p (if side then v else u) (if side then u + p else v)) →
        G (t, x) = q5 phi x
theorem fys.ab5M
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    {N : Set X0} {phi : C(H0, H0)} {u v a b alpha beta : ℝ}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (hu : 0 < u) (huv : u < v) (hv : v < p)
    (geometry : cFe e N phi u v)
    (family : ∀ side : Bool,
      fys e d phi
        (N ∩ aau phi ⁻¹'
          AddCircle.nV p (if side then v else u) (if side then u + p else v))
        (if side then v else u) (if side then u + p else v) a b alpha beta) :
    kqc e d phi N u v a b alpha beta := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨n, P, oL, hP, adq, hcover, hdis, bxN⟩ :=
    fys.ab5L hu huv hv geometry family
  choose H f hf oA hrange hinterior fq J ab5N using bxN
  obtain ⟨g, hg, aEK, cpx, G, hG⟩ := rsn
    (q5 phi) jw.rso P
    (fun i => (hP i).1.isClosed) (fun i j hij => (adq i j hij).trans inter_subset_left)
    f hf J
  have hPN (i) : P i ⊆ N := (subset_iUnion P i).trans oL.subset
  let GR : (q5 phi).HomotopyRel g (interior N)ᶜ :=
    { G.toHomotopy with
      prop' := by
        intro t x hx
        apply G.prop t x
        intro hxP
        obtain ⟨i, hi⟩ := mem_iUnion.mp hxP
        exact hx (interior_mono (hPN i) hi) }
  have hsep := naV hu huv hv geometry
  refine ⟨n, P, H, g, oL, hcover, hdis, hP, adq, hg,
    fun i x => (aEK i x).trans (oA i x), hinterior,
    fun x hx => cpx x (by simpa only [oL] using hx), GR,
    fun i t x => (hG i t x) ▸ ab5N i t x, ?_⟩
  intro t x hx
  apply G.prop t x
  intro hxP
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxP
  obtain ⟨side, byb⟩ := mem_iUnion.mp hx
  have hPi : x ∈ P i := interior_subset hi
  by_cases kH : side = i.1
  · subst side
    exact disjoint_left.mp disjoint_interior_frontier hi ((hP i).2.2.2.symm.subset ⟨hPi, byb⟩)
  · have bCC : i.1 = !side := Bool.eq_not_of_ne (Ne.symm kH)
    have hPT : P i ⊆ N ∩ aau phi ⁻¹'
        AddCircle.nV p (if i.1 then v else u) (if i.1 then u + p else v) :=
      (subset_iUnion (fun j => P ⟨i.1, j⟩) i.2).trans (hcover i.1).subset
    have hiT := interior_mono hPT hi
    rw [bCC] at hiT
    exact hsep side ((geometry.aHW side).1.closed.frontier_subset byb) hiT
theorem d0p.ab5O
    {ι κ E : Type*} [TopologicalSpace E]
    {e : ι → OpenPartialHomeomorph X0 V3} {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)} {R : Set X0} {alpha beta : ℝ}
    (data : d0p e d phi R alpha beta)
    (hab : alpha < beta) (oT : beta < alpha + p)
    {K : Set E} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) (c0 : E × ℝ → X0)
    (hc0 : ContinuousOn c0 (K ×ˢ Icc (-r) r))
    (hi0 : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c0 z))
    (hzero : c0 '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, (Q0 (q5 phi (c0 (x, 0)))).1 = g x) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ (oF eta : C(H0, H0)),
        aa8 e d (acD (Fin 0) (Fin 3) L0 oF) ∧
        aa8 e d (acD (Fin 0) (Fin 3) L0 eta) ∧
        Nonempty (phi.HomotopyRel eta (agD (Fin 0) (Fin 3) L0)) ∧
        Nonempty ((q5 phi).HomotopyRel
          (q5 eta) (interior R)ᶜ) ∧
        R ⊆ rG eta ⁻¹' AddCircle.nV p alpha beta ∧
        R ⊆ rG oF ⁻¹' AddCircle.nV p alpha beta ∧
        frontier R ⊆ rG oF ⁻¹' {(alpha : C0), (beta : C0)} ∧
        b3M e R oF a b ∧
        ∀ s : Bool,
          let N := R ∩ wM oF ⁻¹'
            AddCircle.nV p (if s then b else a) (if s then a + p else b)
          ∃ u ∈ Ioo (p / 4) (p / 3), ∃ v ∈ Ioo (2 * p / 3) (3 * p / 4),
            cFd e N eta u v ∧
            ∃ psi : C(H0, H0),
              aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
              Nonempty (phi.HomotopyRel psi (agD (Fin 0) (Fin 3) L0)) ∧
              Nonempty ((ContinuousMap.id H0).HomotopyRel psi (agD (Fin 0) (Fin 3) L0)) ∧
              aau psi = aau eta ∧
              N ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta ∧
              N ⊆ wM psi ⁻¹'
                AddCircle.nV p (if s then b else a) (if s then a + p else b) ∧
              Nonempty ((q5 eta).HomotopyRel
                (q5 psi) (interior N)ᶜ) ∧
              EqOn (q5 psi) (q5 oF) (frontier N) ∧
              IsLocallyInjective (fun x : (⋃ side : Bool, frontier
                (N ∩ aau psi ⁻¹'
                  AddCircle.nV p (if side then v else u) (if side then u + p else v))) =>
                q5 psi x) ∧
              kqc e d psi N u v
                (if s then b else a) (if s then a + p else b) alpha beta := by
  obtain ⟨a, ha, b, hb, oF, eta, alb, jh, buz, d0q, b2b, c7p,
    bex, geometry, rP⟩ :=
    data.ab5P hd hab oT hK hr c0 hc0 hi0 hzero g hg ad7
  refine ⟨a, ha, b, hb, oF, eta, alb, jh, buz, d0q, b2b, c7p, bex, geometry, ?_⟩
  intro s N
  obtain ⟨u, hu, v, hv, terminal, psi, aad, aXE, auY, apq,
    fO, kJ, eEz, nT, hunion, hlocal⟩ := rP s
  have apj : cFe e N psi u v := by
    constructor
    · intro side
      dsimp only
      rw [apq]
      exact terminal.geometry.aHW side
    · intro theta lX
      rw [apq]
      exact terminal.geometry.groups theta lX
  have ab5Q := fys.ab5M aad
    (show 0 < u by linarith [hu.1]) (show u < v by linarith [hu.2, hv.1])
    (show v < p by linarith [hv.2]) apj
    (fun side => (hlocal side).2.2.2.2.2.2.2)
  exact ⟨u, hu, v, hv, terminal, psi, aad, aXE, auY, apq,
    fO, kJ, eEz, nT, hunion, ab5Q⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr bsa aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem acj1
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    {r δ t₀ t₁ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hr1 : r ≤ 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (side : Bool)
    {F : E → X} {o : Bool → Bool} {v : Bool → ℝ}
    (hv : ∀ b, 0 < v b ∧ v b < 1/2)
    (hF : ContinuousOn F (Rim ×ˢ I)) (hi : InjOn F (Rim ×ˢ I))
    (hcenter : ∀ z ∈ Rim, F (z,0) ∈ (if side then f₁ '' T else f₀ '' S))
    (amI : ∀ b a t, t ∈ J → ∀ u ∈ Icc (0 : ℝ) (v b),
      F (a2l b t,2*(sign a*u))=
        aIW U r δ t₀ t₁ side b (sign (o b)*(sign a*u),t)) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧ (∀ b, a ≤ v b) ∧
      (∀ z ∈ Rim, ∀ s ∈ Icc (-a) a,
        F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ J, z=a2l b t) ∧
      (∀ b t, t ∈ J → ∀ s ∈ Icc (-a) a,
        F (a2l b t,s)=aIW U r δ t₀ t₁ side b (sign (o b)*(s/2),t)) := by
  let m := min (v false) (v true)
  have hm : 0 < m := lt_min (hv false).1 (hv true).1
  have hmv (b : Bool) : m ≤ v b := by cases b; exact min_le_left _ _; exact min_le_right _ _
  have afBe : m < 1/2 := (hmv false).trans_lt (hv false).2
  have hρ : 0 < δ*m := mul_pos hδ hm
  have hρr : δ*m < r := by nlinarith
  obtain ⟨a₀,ha₀,rxl,kO⟩ := acj2
    U hρ hρr hr1 side hF hcenter
  let a := min a₀ m
  have ha : 0 < a := lt_min ha₀ hm
  have ham : a ≤ m := min_le_right _ _
  have gzq : a ≤ a₀ := min_le_left _ _
  have a8q : a ≤ 1/2 := gzq.trans rxl
  have hav (b : Bool) : a ≤ v b := ham.trans (hmv b)
  have hsource {z : V2} (hz : z ∈ Rim) {s : ℝ} (hs : s ∈ Icc (-a) a) :
      (z,s) ∈ Rim ×ˢ I := ⟨hz,by constructor <;> linarith [hs.1,hs.2]⟩
  have oA (b : Bool) (t : ℝ) (ht : t ∈ J) (s : ℝ) (hs : s ∈ Icc (-a) a) :
      F (a2l b t,s)=aIW U r δ t₀ t₁ side b (sign (o b)*(s/2),t) := by
    have hbound : s/2 ∈ Icc (-(v b)) (v b) := by
      constructor <;> linarith [hs.1,hs.2,hav b,hv b |>.1]
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      rxs                              amI b ht hbound
  refine ⟨a,ha,a8q,hav,?_,oA⟩
  intro z hz s hs
  constructor
  · intro hy
    have hnot : F (z,s) ∉ U.map '' d0y r (δ*m) side :=
      kO ⟨hz,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
    have sW : F (z,s) ∈ ⋃ b : Bool, U.map '' bZa r (δ*m) (bKv side b) := by
      by_contra hh
      apply hnot
      rw [acj3 U hρ hρr hr1 side]
      exact ⟨hy,hh⟩
    obtain ⟨b,hb⟩ := mem_iUnion.mp sW
    obtain ⟨p,hp,hpF⟩ := acj4 U hδ hm (by linarith)
      horder side b (hmv b) (hv b).2 amI hb
    have acj5 : p ∈ Rim ×ˢ I := by
      obtain ⟨t,ht,hval⟩ := hp.1
      exact ⟨hval ▸ i1Y ht,hp.2⟩
    have heq : p=(z,s) := hi acj5 (hsource hz hs) hpF
    obtain ⟨t,ht,hval⟩ := hp.1
    exact ⟨b,t,ht,(congrArg Prod.fst heq).symm.trans hval.symm⟩
  · rintro ⟨b,t,ht,rfl⟩
    rw [oA b t ht s hs]
    apply acj6 U hδ hδr horder side b
    refine ⟨?_,ht⟩
    cases o b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,mem_Icc]
    all_goals constructor <;> linarith [hs.1,hs.2]
end PoincareMT.aY.dO.Annuli.aqN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.cqa
open bgt
open aht aht.aAr aqN aef
open bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {X : Type} {ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W Q : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : Bool → V2 → X}
theorem acor
    (U : af0 e R W S T C D f₀ f₁)
    {r w : ℝ} (hw : 0 < w) (hwr : w / 2 < r)
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    [CompactSpace (⋃ k, range (a4Z U P r k))]
    {HN : ((⋃ k, range (a4Z U P r k)) × I) ≃ₜ
      (⋃ k, range (a0g U P r k))}
    (hvalue : ∀ k x t, (HN (⟨a4Z U P r k x,
      mem_iUnion.mpr ⟨k,mem_range_self x⟩⟩,t) : X) =
        a0g U P r k (x,t))
    {b : V2 × ℝ → X}
    (hbi : InjOn b (Rim ×ˢ I))
    (p8 : ∀ i (s : ℝ), s ∈ Icc (i.val : ℝ) (i.val + 1) →
      ∀ t ∈ I,
        b (afP.av8
          ((s : ℝ) : AddCircle (4 * (2 : ℝ))),t) =
          aOc U (P false) (P true) r w i (s - i.val,t))
    {B : Set X} {H : (Disk ×ˢ I : Set (P2 × ℝ)) ≃ₜ B}
    {k a₀ : P2 × ℝ → X}
    (hkv : ∀ p : (Disk ×ˢ I : Set (P2 × ℝ)), k p = (H p : X))
    (aT9 : EqOn k a₀ ((sphere (0 : P2) 1) ×ˢ I))
    {φ : V2 ≃ₜ P2}
    (hφ : ∀ z : V2, z ∈ Rim ↔ φ z ∈ sphere (0 : P2) 1)
    (hφsurj : ∀ z : (sphere (0 : P2) 1 : Set P2),
      ∃ v : (Rim : Set V2), φ v = z)
    (hmatch : ∀ z ∈ Rim, ∀ t ∈ I,
      b (z,t) = a₀ (φ z,t))
    (hinter :
      (⋃ k, range (a0g U P r k)) ∩ B =
        b '' (Rim ×ˢ I)) :
    ∃ HB : ((Disk : Set P2) × I) ≃ₜ B,
    (∀ z t, (HB (z,t) : X) = k (z.1,t.1)) ∧ ∃ e5t :
        ((range (fun x : (⋃ k, range (a4Z U P r k)) =>
          (HN (x,⟨0,by norm_num⟩) : X)) ∪
          range (fun y : (Disk : Set P2) =>
            (HB (y,⟨0,by norm_num⟩) : X)) : Set X) × I) ≃ₜ
          ↥((⋃ k, range (a0g U P r k)) ∪ B),
      (∀ x t, (e5t (⟨(HN (x,⟨0,by norm_num⟩) : X),
        mem_union_left (range (fun y : (Disk : Set P2) =>
          (HB (y,⟨0,by norm_num⟩) : X))) (mem_range_self x)⟩,t) : X) = HN (x,t)) ∧
      ∀ (y : (Disk : Set P2)) (t : I), (e5t (⟨(HB (y,⟨0,by norm_num⟩) : X),
        mem_union_right (range (fun x : (⋃ k, range (a4Z U P r k)) =>
        (HN (x,⟨0,by norm_num⟩) : X))) (mem_range_self y)⟩,t) : X) =
        HB (y,t) := by
  obtain ⟨rmap,fyE,fyG⟩ :=
    acmD U hw hwr P HN hvalue b p8
  obtain ⟨HB,a,q,ha,fyF,dbr,ha0,hHB⟩ :=
    bRq.acnW
      (X := X) (B := B) (H := H) (k := k) (a₀ := a₀)
      (φ := φ) hkv aT9 hφ hφsurj
  let aa : (Rim : Set V2) × I → X := fun p => b (p.1.1,p.2.1)
  have haa : ∀ p, a p = aa p := by
    intro p
    exact (ha0 p.1 p.2).trans (hmatch p.1 p.1.property p.2 p.2.property).symm
  have hai : Function.Injective aa := by
    intro p p' hpp'
    have anH : ((p.1 : V2),(p.2 : ℝ)) =
        ((p'.1 : V2),(p'.2 : ℝ)) := by
      apply hbi
      · exact ⟨p.1.property,p.2.property⟩
      · exact ⟨p'.1.property,p'.2.property⟩
      · exact hpp'
    exact Prod.ext (Subtype.ext (congrArg Prod.fst anH))
      (Subtype.ext (congrArg Prod.snd anH))
  have acot : ∀ z t, (HN (rmap z,t) : X) = aa (z,t) := by
    intro z t
    exact fyE z t
  have acou : ∀ x t, (HN (x,t) : X) ∈ range aa ↔ ∃ z, rmap z = x := by
    simpa only [aa] using fyG
  have acov : ∀ z t, (HB (q z,t) : X) = aa (z,t) := by
    intro z t
    exact (fyF z t).trans (haa (z,t))
  have bzQ : range aa = range a := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p,haa p⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p,(haa p).symm⟩
  have acow : ∀ y t, (HB (y,t) : X) ∈ range aa ↔ ∃ z, q z = y := by
    intro y t
    rw [bzQ]
    exact dbr y t
  have mtp : range aa = b '' (Rim ×ˢ I) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(p.1.1,p.2.1),⟨p.1.property,p.2.property⟩,rfl⟩
    · rintro ⟨⟨z,t⟩,hp,rfl⟩
      exact ⟨(⟨z,hp.1⟩,⟨t,hp.2⟩),rfl⟩
  have bSM :
      (⋃ k, range (a0g U P r k)) ∩ B = range aa :=
    hinter.trans mtp.symm
  obtain ⟨H₀,h₀,h₁⟩ :=
    bRq.acnN
      HN HB hai bSM acot acov acou acow
  exact ⟨HB, hHB, H₀, h₀, h₁⟩
theorem acod
    (U : af0 e R W S T C D f₀ f₁)
    {r w : ℝ} (hw : 0 < w) (hwr : w / 2 < r)
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    [CompactSpace (⋃ k, range (a4Z U P r k))]
    {HN : ((⋃ k, range (a4Z U P r k)) × I) ≃ₜ
      (⋃ k, range (a0g U P r k))}
    (hvalue : ∀ k x t, (HN (⟨a4Z U P r k x,
      mem_iUnion.mpr ⟨k,mem_range_self x⟩⟩,t) : X) =
        a0g U P r k (x,t))
    {b : V2 × ℝ → X}
    (hbi : InjOn b (Rim ×ˢ I))
    (p8 : ∀ i (s : ℝ), s ∈ Icc (i.val : ℝ) (i.val + 1) →
      ∀ t ∈ I,
        b (afP.av8
          ((s : ℝ) : AddCircle (4 * (2 : ℝ))),t) =
          aOc U (P false) (P true) r w i (s - i.val,t))
    {B : Set X} {H : (Disk ×ˢ I : Set (P2 × ℝ)) ≃ₜ B}
    {k : P2 × ℝ → X}
    (hkv : ∀ p : (Disk ×ˢ I : Set (P2 × ℝ)), k p = (H p : X))
    (aT9 : EqOn k (b8i.dii b) ((sphere (0 : P2) 1) ×ˢ I))
    (hinter :
      (⋃ k, range (a0g U P r k)) ∩ B =
        b '' (Rim ×ˢ I)) :
    ∃ HB : ((Disk : Set P2) × I) ≃ₜ B,
    (∀ z t, (HB (z,t) : X) = k (z.1,t.1)) ∧ ∃ e5t :
        ((range (fun x : (⋃ k, range (a4Z U P r k)) =>
          (HN (x,⟨0,by norm_num⟩) : X)) ∪
          range (fun y : (Disk : Set P2) =>
            (HB (y,⟨0,by norm_num⟩) : X)) : Set X) × I) ≃ₜ
          ↥((⋃ k, range (a0g U P r k)) ∪ B),
      (∀ x t, (e5t (⟨(HN (x,⟨0,by norm_num⟩) : X),
        mem_union_left (range (fun y : (Disk : Set P2) =>
        (HB (y,⟨0,by norm_num⟩) : X))) (mem_range_self x)⟩,t) : X) = HN (x,t)) ∧
      ∀ (y : (Disk : Set P2)) (t : I), (e5t (⟨(HB (y,⟨0,by norm_num⟩) : X),
        mem_union_right (range (fun x : (⋃ k, range (a4Z U P r k)) =>
        (HN (x,⟨0,by norm_num⟩) : X))) (mem_range_self y)⟩,t) : X) =
        HB (y,t) := by
  exact acor U hw hwr P
    hvalue hbi p8 hkv aT9
    (φ := b8i.cdz.toHomeomorph)
    b8i.fyD
    b8i.rys
    (fun z _ t _ => (b8i.ryu b z t).symm) hinter
end PoincareMT.aY.dO.Annuli.cqa
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.cqa
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem acoc
    {E₀ E₁ X ι : Type*}
    [Qi E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [Qi E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {c₀ q₀ : Set E₀} {c₁ q₁ : Set E₁}
    (hc₀ : c8 P2 c₀ q₀) (hc₁ : c8 P2 c₁ q₁)
    {a : P2 × ℝ → X}
    (ha : e5 e a (Rim ×ˢ I)) (hai : InjOn a (Rim ×ˢ I))
    {g₀ : E₀ → X} {g₁ : E₁ → X}
    (hg₀ : e5 e g₀ c₀) (hg₁ : e5 e g₁ c₁)
    (hi₀ : InjOn g₀ c₀) (hi₁ : InjOn g₁ c₁)
    (acR : a '' (Rim ×ˢ {(0 : ℝ)}) = g₀ '' q₀)
    (htop : g₁ '' q₁ = a '' (Rim ×ˢ {(1 : ℝ)}))
    (hbase : (g₀ '' c₀) ∩ (a '' (Rim ×ˢ I)) = g₀ '' q₀)
    (kS : (g₁ '' c₁) ∩ (a '' (Rim ×ˢ I)) = g₁ '' q₁)
    (hdis : Disjoint (g₁ '' c₁) (g₀ '' c₀))
    {B : Set X}
    (ball : adW e B (a '' (Rim ×ˢ I) ∪ (g₀ '' c₀ ∪ g₁ '' c₁))) :
    ∃ (H : (Disk ×ˢ I : Set (P2 × ℝ)) ≃ₜ B) (k : P2 × ℝ → X),
      e5 e k (Disk ×ˢ I) ∧
      (∀ p : (Disk ×ˢ I : Set (P2 × ℝ)), k p = (H p : X)) ∧
      IsEmbedding (fun p : (Disk ×ˢ I : Set (P2 × ℝ)) => k p) ∧
      k '' (Disk ×ˢ I) = B ∧ EqOn k a (Rim ×ˢ I) ∧
      k '' (Disk ×ˢ {(0 : ℝ)}) = g₀ '' c₀ ∧
      (∀ p ∈ Disk ×ˢ I, k p ∈ g₁ '' c₁ ↔ p.2 = 1) ∧
      ∀ p ∈ Disk ×ˢ I, k p ∈ a '' (Rim ×ˢ I) ↔ p.1 ∈ Rim := by
  obtain ⟨L, hL, hLs⟩ := b8i.acmC
  have hf : e5 e (fun z => a (z, 0)) Rim := by
    exact hLs ▸ e5.ehO L hL
      (hLs.symm ▸ ha) (by norm_num)
  have hfi : InjOn (fun z => a (z, 0)) Rim := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (hai ⟨hx, by norm_num⟩ ⟨hy, by norm_num⟩ hxy)
  have acoy : (fun z => a (z, 0)) '' Rim = g₀ '' q₀ := by
    rw [← acR]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      exact ⟨z, hz, congrArg a (Prod.ext rfl (show 0 = t from ht.symm))⟩
  obtain ⟨g, hg, hi, himage, lW⟩ := e5p.acmw
    lV b8i.nd6 hc₀ L hL hLs
    hf hfi hg₀ hi₀ acoy
  have hball : adW e B (a '' (Rim ×ˢ I) ∪ (g '' Disk ∪ g₁ '' c₁)) := by
    rw [himage]
    exact ball
  obtain ⟨K, hK, hKs, _⟩ := b8i.nd7
  obtain ⟨H, k, hk, hkv, hki, aMM, rzk, aT9, i2v, _, fOX⟩ :=
    e5p.acmm lV b8i.nd6
      hc₁ K hK hKs ha hai hg hg₁ hi hi₁ (fun z hz => (lW hz).symm) hball
      htop kS (by rw [himage, hbase, acR]) (by rw [himage]; exact hdis)
  refine ⟨H, k, hk, hkv, hki, aMM, aT9, ?_, i2v, fOX⟩
  rw [← himage]
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    have ht' : t = 0 := ht
    subst t
    exact ⟨z, hz, (rzk z hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z, 0), ⟨hz, rfl⟩, rzk z hz⟩
end PoincareMT.aY.dO.Annuli.cqa
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.cqa
open aht aht.aAr aqN aef
open bsa bgt b8i
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acn4
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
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
    (Q₁ : uY e (P false).vY (j true))
    (hmap : Q₁.map = (P true).map)
    (hdis : Disjoint (P false).wR Q₁.wR)
    (aEU : IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
      (P false).acw))
    (bkR : IsOpen ((Subtype.val : (P false).vY → X) ⁻¹' Q₁.acw)) :
    ∃ b : V2 × ℝ → X,
      e5 e b (Rim ×ˢ I) ∧ InjOn b (Rim ×ˢ I) ∧
      ((⋃ k, range (a0g U P r k)) ∩ Q₁.vY = b '' (Rim ×ˢ I)) ∧
      ((⋃ k, range (a0g U P r k)) ∪ Q₁.vY = R) ∧
      e5 e (dii b) ((sphere (0 : P2) 1) ×ˢ I) ∧
      InjOn (dii b) ((sphere (0 : P2) 1) ×ˢ I) ∧
      dii b '' ((sphere (0 : P2) 1) ×ˢ I) =
        (⋃ k, range (a0g U P r k)) ∩ Q₁.vY ∧
      (∀ i (s : ℝ), s ∈ Icc (i.val : ℝ) (i.val + 1) → ∀ t ∈ I,
        b (afP.av8
          ((s : ℝ) : AddCircle (4 * (2 : ℝ))), t) =
          aOc U (P false) (P true) r w i (s - i.val, t)) ∧
      ∀ t ∈ I, dii b '' ((sphere (0 : P2) 1) ×ˢ {t}) =
        ⋃ i : Fin 8, aOc U (P false) (P true) r w i '' (I ×ˢ {t}) := by
  have aKY : Disjoint (P false).wR (P true).wR := by
    simpa only [uY.wR, hmap] using hdis
  obtain ⟨b, hb, hbi, daC, p8, sO⟩ :=
    ryv U hR he hw hr1 P F ρ
      hρ hρr hwρ hmark amI ahi aKY
  obtain ⟨hinter, hcover, _⟩ := nec U hR he hw hr1 P F ρ
    hρ hρr hwρ hmark amI ahi Q₁ hmap hdis aEU bkR
  have hi : (⋃ k, range (a0g U P r k)) ∩ Q₁.vY =
      b '' (Rim ×ˢ I) := by
    rw [i2q U P, daC]
    exact hinter
  obtain ⟨ha, hai, aM5, acn5⟩ := acmF hb hbi
  refine ⟨b, hb, hbi, hi, ?_, ha, hai, aM5.trans hi.symm, p8, ?_⟩
  · rw [i2q U P]
    exact hcover
  · intro t ht
    exact (acn5 t).trans (sO t ht)
end PoincareMT.aY.dO.Annuli.cqa
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open aht aht.aAr aqN aef
open bsa bgt
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem ryD
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : IsCompact R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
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
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    let Z := connectedComponentIn (frontier R) (U.map ((0,0),t))
    let B := Z \ b3R U r P t
    ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∩ B =
        ⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {(t : ℝ)}) ∧
    B ⊆ frontier R \ (U.map '' akT r ∪ (P false).acw ∪ (P true).acw) ∧
    (⋃ i, range (fun z => a0g U P r i (z,t))) ∪ B = Z := by
  dsimp only
  have hr : 0 < r := (hρ false).trans (hρr false)
  have hwr : w/2 < r := by
    have h := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  have sO := ryE U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi aDj t ht
  have aq5 := ryF U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi hwr aDj t ht
  have kO := acmV U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi hdis
  refine ⟨?_,?_,?_⟩
  · apply Subset.antisymm
    · exact fun x hx => aq5.subset ⟨hx.1,hx.2.1⟩
    · intro x hx
      obtain ⟨hxA,hxZ⟩ := aq5.symm.subset hx
      refine ⟨hxA,hxZ,?_⟩
      intro xQ
      exact disjoint_left.mp kO hxA (sO.symm.subset xQ).1
  · intro x hx
    exact ⟨connectedComponentIn_subset _ _ hx.1,fun xQ =>
      hx.2 (sO.subset ⟨xQ,hx.1⟩)⟩
  · apply Subset.antisymm
    · exact union_subset
        (gd4 U hR he hw hr1 P F ρ hρ hρr
          hwρ hmark amI ahi t ht) sdiff_subset
    · intro x hx
      by_cases xQ : x ∈ b3R U r P t
      · exact Or.inl ((ryG U hr hr1 P t).subset
          (subset_closure xQ))
      · exact Or.inr ⟨hx,xQ⟩
end PoincareMT.aY.dO.Annuli.bw8
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open aht aht.aAr aqN aef bgt
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acnn
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r < 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w / ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z, s) = F b (z, (w / ρ b) * s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t, s) = aIW U r (ρ side) 0 1 side b (s, t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (hopen : ∀ b v, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P b).map '' (Disk ×ˢ Ioo (-v) v))))
    (aDj : connectedComponentIn (frontier R) (U.map ((0, 0), 0)) ≠
      connectedComponentIn (frontier R) (U.map ((0, 0), 1)))
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    IsConnected (connectedComponentIn (frontier R) (U.map ((0, 0), t)) \
      b3R U r P t) := by
  let Z := connectedComponentIn (frontier R) (U.map ((0, 0), t))
  let O : Set Z := (Subtype.val : Z → X) ⁻¹' b3R U r P t
  let : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  have hclosed (b : Bool) : (P b).wR ⊆ (P b).map '' (Disk ×ˢ J) := by
    apply image_mono
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨c, γ, hc, _, _, hγ, lW⟩ := ryS U hR he hw
    hr1.le P F ρ hρ hρr hwρ hmark amI ahi
      (hdis.mono (hclosed false) (hclosed true)) t ht
  obtain ⟨hO, _, cW⟩ := ryP U hR he
    hw hr1.le P F ρ hρ hρr hwρ hmark amI ahi hr1 hdis hopen aDj t ht
  change IsOpen O at hO
  change frontier O = _ at cW
  have ctf : range γ = (Subtype.val : Z → X) ⁻¹' (c '' Rim) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change (γ z : X) ∈ c '' Rim
      rw [hγ]
      exact mem_image_of_mem c z.property
    · rintro ⟨z, hz, hzx⟩
      exact ⟨⟨z, hz⟩, Subtype.ext ((hγ ⟨z, hz⟩).trans hzx)⟩
  have acnq : frontier O = range γ := by rw [cW, ← lW, ctf]
  let : ConnectedSpace Rim := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp) (0 : V2) zero_le_one)
  have ryX : IsConnected (frontier O) := by
    rw [acnq]
    exact isConnected_range γ.continuous
  have hcomp : IsConnected Oᶜ := by
    refine ⟨ryX.nonempty.mono ?_,
      acmR hO ryX.isPreconnected⟩
    intro x hx
    rw [hO.frontier_eq] at hx
    exact hx.2
  have himage : (Subtype.val : Z → X) '' Oᶜ = Z \ b3R U r P t := by
    ext x
    exact ⟨fun ⟨z, hz, heq⟩ => heq ▸ ⟨z.property, hz⟩,
      fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  rw [← himage]
  exact hcomp.image _ continuous_subtype_val.continuousOn
end PoincareMT.aY.dO.Annuli.bw8
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open aht aht.aAr aqN aef bgt
open bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acnm
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : IsCompact R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r < 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w / ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w / ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (hopen : ∀ b v, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P b).map '' (Disk ×ˢ Ioo (-v) v))))
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    let Z := connectedComponentIn (frontier R) (U.map ((0,0),t))
    let O := (Subtype.val : Z → X) ⁻¹' b3R U r P t
    let N := (Subtype.val : Z → X) ⁻¹'
      (⋃ i, range (fun z => a0g U P r i (z,t)))
    IsOpen O ∧ closure O = N ∧ interior N = O ∧
      frontier N = (Subtype.val : Z → X) ⁻¹'
        (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {(t : ℝ)})) ∧
      closure Nᶜ = Oᶜ := by
  dsimp only
  let Z := connectedComponentIn (frontier R) (U.map ((0,0),t))
  let O := (Subtype.val : Z → X) ⁻¹' b3R U r P t
  obtain ⟨hO,hclosure,cW⟩ := ryP U hR he
    hw hr1.le P F ρ hρ hρr hwρ hmark amI ahi hr1 hdis hopen aDj t ht
  have hout := acnG U hR he hw hr1
    P F ρ hρ hρr hwρ hmark amI ahi hdis t ht
  have sO := ryO U hR he hw hr1.le P F ρ hρ
    hρr hwρ hmark amI ahi aDj t ht
  rw [cqa.i2q U P] at sO
  have hpre : (Subtype.val : Z → X) ⁻¹'
      (U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR)) =
      Subtype.val ⁻¹' (⋃ i, range (fun z => a0g U P r i (z,t))) := by
    ext x
    exact ⟨fun hx => sO.subset ⟨hx,x.property⟩,
      fun hx => (sO.symm.subset hx).1⟩
  have bOA : frontier O ⊆ closure (closure O)ᶜ := by
    rw [cW,hclosure,← hpre]
    simpa only [preimage_compl] using hout
  refine ⟨hO,hclosure,?_,?_,?_⟩
  · rw [← hclosure]
    exact nei hO bOA
  · rw [← hclosure,acnH hO bOA,cW]
  · rw [← hclosure]
    exact acnI hO bOA
end PoincareMT.aY.dO.Annuli.bw8
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
def i2t (r : ℝ) : Option (Option Bool) → Set P2
  | none => Disk
  | some i => bRp r i
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W Q : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : Bool → V2 → X}
def e5q (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b)) (k : P2 × ℝ → X) :
    Option (Option Bool) → P2 × ℝ → X
  | none => k
  | some i => bgv U P i
theorem acn2 {r : ℝ} (hr : 0 < r)
    (i : Option (Option Bool)) :
    ∃ K : SimplicialComplex ℝ P2, K.faces.Finite ∧ K.space = i2t r i := by
  have hball : ∃ q : Set P2, c8 P2 (i2t r i) q := by
    cases i with
    | none => exact ⟨_, b8i.nd6⟩
    | some i =>
      cases i with
      | none =>
        exact ⟨_, (aa2 (by linarith : -r < r)).prod
          (aa2 (by linarith : -r < r))⟩
      | some b =>
        exact ⟨_, (aa2 (by norm_num : (0 : ℝ) < 1)).prod
          (aa2 (by norm_num : -(1/2 : ℝ) < 1/2))⟩
  obtain ⟨_, _, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  exact ⟨K, hK, hKs⟩
theorem rzc
    (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {k : P2 × ℝ → X}
    (hk : e5 e k (Disk ×ˢ I)) (hki : InjOn k (Disk ×ˢ I))
    (i : Option (Option Bool)) :
    e5 e (e5q U P k i) (i2t r i ×ˢ I) ∧
      InjOn (e5q U P k i) (i2t r i ×ˢ I) := by
  cases i with
  | none => exact ⟨hk, hki⟩
  | some i =>
    have h : e5 e (bgv U P i) (bRp r i ×ˢ I) ∧
        IsEmbedding (fun p : bRp r i ×ˢ I => bgv U P i p) := by
      cases i with
      | none => exact ⟨(i2o U hr hr1).1, (i2o U hr hr1).2.1⟩
      | some b => exact ⟨(cW2 (P b)).1, (cW2 (P b)).2.1⟩
    refine ⟨h.1, ?_⟩
    intro x hx y hy hxy
    exact congrArg Subtype.val (h.2.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
omit [T2Space X] in
theorem acn3
    (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b)) (k : P2 × ℝ → X) (r : ℝ) :
    (⋃ i, e5q U P k i '' (i2t r i ×ˢ {(0 : ℝ)})) =
      (⋃ i, range (a4Z U P r i)) ∪ k '' (Disk ×ˢ {(0 : ℝ)}) := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨i, ⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    have ht' : t = 0 := ht
    subst t
    cases i with
    | none => exact Or.inr ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    | some i => exact Or.inl (mem_iUnion.mpr ⟨i, ⟨z, hz⟩, rfl⟩)
  · rintro (hx | hx)
    · rcases mem_iUnion.mp hx with ⟨i, z, rfl⟩
      exact mem_iUnion.mpr ⟨some i, (z, 0), ⟨z.property, rfl⟩, rfl⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
end PoincareMT.aY.dO.Annuli.bgt
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem exists_raw_local_surgery_topology_data
    (N : aKf.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ N.l8 ∧
      ∀ F : kW.{u}, ayj F →
        2 * F.parameters.epsilon ≤ oB →
        Nonempty (bIG F) := by
  classical
  obtain ⟨oB, hpos, hbound, mAS⟩ := aabO N
  have hN : oB ≤ N.l8 := hbound.trans (min_le_left _ _)
  refine ⟨oB, hpos, hN, ?_⟩
  intro F hF hepsilon
  have cQ : F.parameters.epsilon ≤ oB := by
    linarith [F.parameters.epsilon_pos]
  refine ⟨{
    admissible := hF
    fZt := ?_
    moL := ?_ }⟩
  · intro T hT _
    by_cases hcount : (F.event T hT).w6 = 0
    · exact z7O N F hF T hT hcount (hepsilon.trans hN)
    · let P := fun i => Classical.choice (qEW F T hT i)
      obtain ⟨n, D, hc, hn, hs, ⟨S⟩⟩ := mAS F hF cQ T hT P
      exact aafL F T hT P
        (Nat.pos_of_ne_zero hcount) D hc hn hs S
  · intro T hT _
    exact aahF N F hF T hT (hepsilon.trans hN)
end PoincareMT.M38
end
