/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Maps.Basic
import PoincareCore.Part431
import PoincareCore.Part430
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => IsCompact
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => BorelSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qf (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qe M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem lsi (N : d9 g)
    {a b : ℝ} (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    {T : Set M} (hT : IsPreconnected T)
    (nZ : (T ∩ N.region a b).Nonempty)
    (q7 : ∀ q : aZ,
      N.cO (q, a) ∉ T ∧ N.cO (q, b) ∉ T) :
    T ⊆ N.region a b := by
  let K := N.cO '' (univ ×ˢ Icc a b)
  have hK : Qc K := N.aOz ha hb
  have hreg : N.region a b ⊆ K := by
    intro x hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N.aif hx.1⟩
  apply hT.subset_of_closure_inter_subset (N.a5F a b) nZ
  rintro x ⟨hx, hxT⟩
  obtain ⟨z, hz, rfl⟩ := closure_minimal hreg hK.isClosed hx
  have aVF : z ∈ N.acG :=
    ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  have hza : a < z.2 := lt_of_le_of_ne hz.2.1 (by
    intro heq
    have bgZ : z = (z.1, a) := Prod.ext rfl heq.symm
    exact (q7 z.1).1 (bgZ ▸ hxT))
  have hzb : z.2 < b := lt_of_le_of_ne hz.2.2 (by
    intro heq
    have bgZ : z = (z.1, b) := Prod.ext rfl heq
    exact (q7 z.1).2 (bgZ ▸ hxT))
  refine ⟨N.acj aVF, ?_⟩
  simpa only [N.aib aVF] using And.intro hza hzb
theorem vrI (N P : d9 g)
    (heq : P.epsilon = N.epsilon) (cQ : N.epsilon ≤ 1 / 10000)
    (aiw : closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆ P.carrier)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ju : ∀ (q : aZ) (a : ℝ), a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
      -(1.1 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤
          σ * (P.dD (N.cO (q, a))).2 ∧
        σ * (P.dD (N.cO (q, a))).2 ≤
          -(0.9 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi) :
    {y : M | y ∈ P.carrier ∧ -(0.08 : ℝ) * N.epsilon⁻¹ < σ * (P.dD y).2 ∧
      σ * (P.dD y).2 < -(0.02 : ℝ) * N.epsilon⁻¹} ⊆
        N.region ((0.9 : ℝ) * N.epsilon⁻¹) ((0.99 : ℝ) * N.epsilon⁻¹) := by
  let r := N.epsilon⁻¹
  have hr : 0 < r := inv_pos.mpr N.epsilon_pos
  have etV : (10000 : ℝ) ≤ r := by
    change 10000 ≤ N.epsilon⁻¹
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  let T : Set M := {y | y ∈ P.carrier ∧ -(0.08 : ℝ) * r < σ * (P.dD y).2 ∧
    σ * (P.dD y).2 < -(0.02 : ℝ) * r}
  have hT : IsPreconnected T := by
    rcases hσ with rfl | rfl
    · have hTeq : T = P.region (-(0.08 : ℝ) * r) (-(0.02 : ℝ) * r) := by
        ext y
        simp only [T, region, mem_ofPred_eq, one_mul]
      rw [hTeq]
      apply (P.aXh ?_ ?_ ?_).2
      · rw [heq]; change -r ≤ -(0.08 : ℝ) * r; linarith
      · rw [heq]; change -(0.02 : ℝ) * r ≤ r; linarith
      · linarith
    · have hTeq : T = P.region ((0.02 : ℝ) * r) ((0.08 : ℝ) * r) := by
        ext y
        simp only [T, region, mem_ofPred_eq, neg_one_mul]
        constructor <;> rintro ⟨hy, h₁, h₂⟩ <;> refine ⟨hy, ?_, ?_⟩ <;> linarith
      rw [hTeq]
      apply (P.aXh ?_ ?_ ?_).2
      · rw [heq]; change -r ≤ (0.02 : ℝ) * r; linarith
      · rw [heq]; change (0.08 : ℝ) * r ≤ r; linarith
      · linarith
  apply N.lsi
    (by change -r < (0.9 : ℝ) * r; linarith)
    (by change (0.99 : ℝ) * r < r; linarith) hT
  · let q := (N.dD N.center).1
    let a := (0.95 : ℝ) * r
    have ha : a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
      change r / 2 < (0.95 : ℝ) * r ∧ (0.95 : ℝ) * r < r
      constructor <;> linarith
    have hqa : (q, a) ∈ N.acG := by
      refine ⟨mem_univ _, ?_⟩
      change -r < (0.95 : ℝ) * r ∧ (0.95 : ℝ) * r < r
      constructor <;> linarith
    have lsj : N.cO (q, a) ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
      refine ⟨N.acj hqa, ?_⟩
      simpa only [N.aib hqa, mem_Ioo] using ha
    have hh := ju q a ha
    change -(1.1 : ℝ) * (r - (0.95 : ℝ) * r) - 5 * Real.pi ≤ _ ∧
      _ ≤ -(0.9 : ℝ) * (r - (0.95 : ℝ) * r) + 5 * Real.pi at hh
    refine ⟨N.cO (q, a), ?_, N.acj hqa, ?_⟩
    · exact ⟨aiw (subset_closure lsj), by nlinarith [Real.pi_le_four],
        by nlinarith [Real.pi_le_four]⟩
    · rw [N.aib hqa]
      change (0.9 : ℝ) * r < (0.95 : ℝ) * r ∧ (0.95 : ℝ) * r < (0.99 : ℝ) * r
      constructor <;> linarith
  · intro q
    constructor
    · intro hy
      have hh := (ju q ((0.9 : ℝ) * r) (by
        change r / 2 < (0.9 : ℝ) * r ∧ (0.9 : ℝ) * r < r
        constructor <;> linarith)).2
      change _ ≤ -(0.9 : ℝ) * (r - (0.9 : ℝ) * r) + 5 * Real.pi at hh
      have cN2 := hy.2.1
      nlinarith [Real.pi_le_four]
    · intro hy
      have hh := (ju q ((0.99 : ℝ) * r) (by
        change r / 2 < (0.99 : ℝ) * r ∧ (0.99 : ℝ) * r < r
        constructor <;> linarith)).1
      change -(1.1 : ℝ) * (r - (0.99 : ℝ) * r) - 5 * Real.pi ≤ _ at hh
      have cN3 := hy.2.2
      nlinarith [Real.pi_le_four]
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
theorem adtJ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qf (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qe M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
        (frontier C.carrier ∩ D.aa4).Nonempty →
        ∀ {z y : M}, z ∈ frontier C.carrier → y ∉ D.carrier →
          ENNReal.ofReal ((0.38 : ℝ) * D.tZ.scale * D.epsilon⁻¹) ≤
            g.edist z y := by
  obtain ⟨ε₁, hε₁, cQ, afW⟩ :=
    rWk.{u}
  obtain ⟨ε₂, hε₂, _, jg⟩ :=
    d9.fS9.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hε heq ⟨x, hx, hxD⟩ z y hz hy
  have cz5 : C.epsilon ≤ 1 / 1000 :=
    (hε.trans (min_le_left _ _)).trans cQ
  have cRz := afW C (hε.trans (min_le_left _ _)) hx
  have e6F := afW C (hε.trans (min_le_left _ _)) hz
  have hdiam := C.j9.lFD
    (C.afa.trans_le cz5)
    (by simpa only [C.afa] using cRz)
    (by simpa only [C.afa] using e6F)
  rw [C.afa, ← heq] at hdiam
  have hs := (jg C.j9 D.tZ
    (C.afa.trans_le (hε.trans (min_le_right _ _)))
    ((D.aA0.trans heq).trans_le (hε.trans (min_le_right _ _)))
    ⟨x, frontier_subset_closure (C.gJN hx),
      subset_closure (D.tZ.abQ
        (D.ar5 ▸ hxD))⟩).1
  have hnum : (0.51 : ℝ) * C.j9.scale * D.epsilon⁻¹ +
      (0.38 : ℝ) * D.tZ.scale * D.epsilon⁻¹ ≤
        (0.9 : ℝ) * D.tZ.scale * D.epsilon⁻¹ := by
    have hb : (0.51 : ℝ) * C.j9.scale + (0.38 : ℝ) * D.tZ.scale ≤
        (0.9 : ℝ) * D.tZ.scale := by
      nlinarith [C.j9.iO]
    nlinarith [mul_le_mul_of_nonneg_right hb (inv_pos.mpr D.epsilon_pos).le]
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have afC8 := C.j9.iO
  have afC9 := D.tZ.iO
  have hepsilon := D.epsilon_pos
  apply ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
    (a := ENNReal.ofReal ((0.51 : ℝ) * C.j9.scale * D.epsilon⁻¹))
  calc
    _ = ENNReal.ofReal ((0.51 : ℝ) * C.j9.scale * D.epsilon⁻¹ +
        (0.38 : ℝ) * D.tZ.scale * D.epsilon⁻¹) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((0.9 : ℝ) * D.tZ.scale * D.epsilon⁻¹) :=
      ENNReal.ofReal_le_ofReal hnum
    _ ≤ g.edist x y := D.l5q hxD hy
    _ ≤ g.edist x z + g.edist z y := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal ((0.51 : ℝ) * C.j9.scale * D.epsilon⁻¹) + g.edist z y :=
      add_le_add hdiam le_rfl
theorem adtI :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qf (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qe M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
        (D.aa4 ∩ C.carrier).Nonempty →
        (¬ D.aa4 ⊆ C.carrier) →
        ∀ {z y : M}, z ∈ frontier C.carrier → y ∉ D.carrier →
          ENNReal.ofReal ((0.38 : ℝ) * D.tZ.scale * D.epsilon⁻¹) ≤
            g.edist z y := by
  obtain ⟨ε₀, hε₀, cQ, hbound⟩ := adtJ.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hε heq nZ aso z y hz hy
  exact hbound C D hε heq (C.l7s D nZ aso) hz hy
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem d9.aduC :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qf (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qe M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g), N.IsSeparating → N.epsilon ≤ ε₀ →
        N'.epsilon = N.epsilon → N'.center ∉ N.carrier →
        N.region 0 N.epsilon⁻¹ ⊆ connectedComponentIn N.lKᶜ N'.center →
        Disjoint N'.carrier (N.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) := by
  obtain ⟨ε₁, hε₁, _, jg⟩ := d9.fS9.{u}
  refine ⟨min ε₁ (1 / 1000), lt_min hε₁ (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hε heq hcenter mo
  apply disjoint_left.mpr
  intro x hx' hx
  have bvy := (jg N N' (hε.trans (min_le_left _ _))
    (heq ▸ hε.trans (min_le_left _ _)) ⟨x, subset_closure hx.1, subset_closure hx'⟩).2
  let U := connectedComponentIn N.lKᶜ N'.center
  have hxU : x ∈ U := N.adus N'
    (hε.trans (min_le_right _ _)) heq bvy hcenter hx.1 hx' hx.2.2.le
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
  exact ⟨⟨x, hxU, hx.1, hx.2.1, by linarith [hx.2.2]⟩,
    ⟨y, mo hy, hy⟩⟩
theorem aaz.adt6 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qf (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qe M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ},
      ∀ (C : aaz g ε) (N : d9 g), ε ≤ ε₀ →
        N.epsilon = ε → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ b ∈ C.shape.active,
          N.center ∈ closure ((C.b9 b).region (ε⁻¹ / 2) ε⁻¹) →
          N.center ∉ C.aeA → ∀ i ∈ C.shape.active, i ≤ b →
            Disjoint N.carrier ((C.b9 i).region (-ε⁻¹) (-ε⁻¹ / 2)) := by
  obtain ⟨ε₀, hε₀, cQ, bfI⟩ := d9.aduC.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C N hε heq hsep b hb cW hout i hi hib
  have hεi := C.aaX i hi
  have aduD : N.center ∉ (C.b9 i).carrier := by
    intro hx
    exact hout (mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)
  have mo := C.aduE
    hb cW hout hi hib
  simpa only [hεi] using bfI (C.b9 i) N (hsep i hi)
    (by simpa only [hεi] using hε) (heq.trans hεi.symm) aduD
      (by simpa only [hεi] using mo)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.i6M
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (C : aaz g epsilon) {a b : ℤ}
    (hshape : C.shape = ae6.finite a b) :
    let L := epsilon⁻¹
    let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
    ∀ (F : ℤ → M → ℝ),
      (∀ i ∈ C.shape.active,
        ContinuousOn (F i) U ∧
        (∀ x ∈ (C.b9 i).carrier,
          F i x = ((C.b9 i).dD x).2) ∧
        (∀ x ∈ U, x ∉ (C.b9 i).carrier →
          F i x = -L ∨ F i x = L)) →
      let q : ℤ → aZ := fun i =>
        ((C.b9 i).dD (C.b9 i).center).1
      let S : ℤ → ℝ → Set M := fun i t =>
        range (fun v : aZ => (C.b9 i).cO (v, t))
      let A : ℤ → ℝ → Set M := fun i t =>
        connectedComponentIn (U \ S i t)
          ((C.b9 i).cO (q i, (t - L) / 2))
      let B : ℤ → ℝ → Set M := fun i t =>
        connectedComponentIn (U \ S i t)
          ((C.b9 i).cO (q i, (t + L) / 2))
      IsOpen U ∧ IsConnected U ∧
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        (∀ x ∈ (C.b9 (i + 1)).carrier, -L / 2 < F i x) ∧
        (∀ x ∈ (C.b9 (i + 1)).carrier \ (C.b9 i).carrier,
          F i x = L)) ∧
      (∀ i ∈ C.shape.active, ∀ t ∈ Ioo (-L) L,
        U ∩ (F i) ⁻¹' {t} = S i t ∧
        A i t = U ∩ (F i) ⁻¹' Iio t ∧
        B i t = U ∩ (F i) ⁻¹' Ioi t ∧
        IsOpen (A i t) ∧ IsOpen (B i t) ∧
        IsConnected (A i t) ∧ IsConnected (B i t) ∧
        Disjoint (A i t) (B i t) ∧
        U ∩ closure (A i t) = U ∩ (F i) ⁻¹' Iic t ∧
        U ∩ closure (B i t) = U ∩ (F i) ⁻¹' Ici t ∧
        U ∩ frontier (A i t) = S i t ∧
        U ∩ frontier (B i t) = S i t ∧
        (C.b9 i).region (-L) t ⊆ A i t ∧
        (C.b9 i).region t L ⊆ B i t ∧
        A i t ∪ S i t ∪ B i t = U) ∧
      (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
        ∀ s ∈ Ioo (L / 2) L, ∀ t ∈ Ioo (L / 2) L,
          U ∩ closure (A i s) ⊆ A j t ∧
          U ∩ closure (B j t) ⊆ B i s) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L := epsilon⁻¹
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro F hF
  let q : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun v : aZ => (C.b9 i).cO (v, t))
  let A : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q i, (t - L) / 2))
  let B : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q i, (t + L) / 2))
  change IsOpen U ∧ IsConnected U ∧ _
  obtain ⟨i₀, hi₀⟩ := C.aBj
  have aqp : 0 < epsilon := C.aaX i₀ hi₀ ▸ (C.b9 i₀).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have aAb {i j k : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hik : i ≤ k) (hkj : k ≤ j) : k ∈ C.shape.active :=
    (aaD k).mpr ⟨((aaD i).mp hi).1.trans hik,
      hkj.trans ((aaD j).mp hj).2⟩
  have hNU (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have cFv : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  have eaO : IsConnected U := by
    apply IsConnected.biUnion_of_chain C.aBj
    · rw [hshape]
      exact ordConnected_Icc
    · intro i _
      exact (C.b9 i).aNT
    · intro i hi hn
      change i + 1 ∈ C.shape.active at hn
      change ((C.b9 i).carrier ∩ (C.b9 (i + 1)).carrier).Nonempty
      exact C.aX5 i hi hn
  let : ConnectedSpace U := Subtype.connectedSpace eaO
  let : LocallyConnectedSpace U := cFv.locallyConnectedSpace
  have hdom (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ}
      (ht : t ∈ Ioo (-L) L) : t ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
    simpa only [C.aaX i hi] using ht
  have bzF (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ}
      (ht : t ∈ Ioo (-L) L) (x : M) :
      x ∈ S i t ↔ x ∈ (C.b9 i).carrier ∧ ((C.b9 i).dD x).2 = t := by
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(C.b9 i).acj ⟨mem_univ _, hdom i hi ht⟩,
        congrArg Prod.snd ((C.b9 i).aon (v, t) (hdom i hi ht))⟩
    · rintro ⟨hx, hxt⟩
      refine ⟨((C.b9 i).dD x).1, ?_⟩
      rw [← hxt]
      exact (C.b9 i).an7 hx
  have hSU (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ}
      (ht : t ∈ Ioo (-L) L) : S i t ⊆ U :=
    fun x hx => hNU i hi ((bzF i hi ht x).mp hx).1
  have oW (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ}
      (ht : t ∈ Ioo (-L) L) : U ∩ (F i) ⁻¹' {t} = S i t := by
    ext x
    constructor
    · rintro ⟨hxU, hxt⟩
      change F i x = t at hxt
      by_cases hx : x ∈ (C.b9 i).carrier
      · exact (bzF i hi ht x).mpr ⟨hx, ((hF i hi).2.1 x hx).symm.trans hxt⟩
      · rcases (hF i hi).2.2 x hxU hx with hm | hp
        · exact False.elim ((ne_of_lt ht.1) (hm.symm.trans hxt))
        · exact False.elim ((ne_of_gt ht.2) (hp.symm.trans hxt))
    · intro hx
      obtain ⟨hxN, hxt⟩ := (bzF i hi ht x).mp hx
      exact ⟨hNU i hi hxN, ((hF i hi).2.1 x hxN).trans hxt⟩
  have hnext (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active) :
      (∀ x ∈ (C.b9 (i + 1)).carrier, -L / 2 < F i x) ∧
      (∀ x ∈ (C.b9 (i + 1)).carrier \ (C.b9 i).carrier, F i x = L) := by
    have hav (x : M) (hx : x ∈ (C.b9 (i + 1)).carrier) : F i x ≠ -L / 2 := by
      by_cases ho : x ∈ (C.b9 i).carrier
      · rw [(hF i hi).2.1 x ho]
        exact ne_of_gt (C.aGi i hi hn ⟨ho, hx⟩).1.2.1
      · rcases (hF i hi).2.2 x (hNU (i + 1) hn hx) ho with hm | hp
        · rw [hm]; linarith only [hL]
        · rw [hp]; linarith only [hL]
    have hm : 3 * L / 4 ∈ Ioo (-L) L := by constructor <;> linarith only [hL]
    have hxN := (C.b9 i).acj (z := (q i, 3 * L / 4))
      ⟨mem_univ _, hdom i hi hm⟩
    have bpT : (C.b9 i).cO (q i, 3 * L / 4) ∈
        (C.b9 i).region (L / 2) L := by
      refine ⟨hxN, ?_⟩
      rw [(C.b9 i).aon _ (hdom i hi hm)]
      constructor <;> linarith only [hL]
    have hsign (x : M) (hx : x ∈ (C.b9 (i + 1)).carrier) : -L / 2 < F i x := by
      apply (C.b9 (i + 1)).aNT.isPreconnected.lt_of_ne
        ((hF i hi).1.mono (hNU (i + 1) hn)) hav ?_ hx
      refine ⟨(C.b9 i).cO (q i, 3 * L / 4),
        (C.aBY i hi hn).1 bpT, ?_⟩
      rw [(hF i hi).2.1 _ hxN, (C.b9 i).aon _ (hdom i hi hm)]
      dsimp only
      linarith only [hL]
    refine ⟨hsign, ?_⟩
    intro x hx
    rcases (hF i hi).2.2 x (hNU (i + 1) hn hx.1) hx.2 with hm | hp
    · have h := hsign x hx.1
      rw [hm] at h
      linarith only [hL, h]
    · exact hp
  have ahw (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      U ∩ (F i) ⁻¹' {t} = S i t ∧
      A i t = U ∩ (F i) ⁻¹' Iio t ∧ B i t = U ∩ (F i) ⁻¹' Ioi t ∧
      IsOpen (A i t) ∧ IsOpen (B i t) ∧
      IsConnected (A i t) ∧ IsConnected (B i t) ∧ Disjoint (A i t) (B i t) ∧
      U ∩ closure (A i t) = U ∩ (F i) ⁻¹' Iic t ∧
      U ∩ closure (B i t) = U ∩ (F i) ⁻¹' Ici t ∧
      U ∩ frontier (A i t) = S i t ∧ U ∩ frontier (B i t) = S i t ∧
      (C.b9 i).region (-L) t ⊆ A i t ∧ (C.b9 i).region t L ⊆ B i t ∧
      A i t ∪ S i t ∪ B i t = U := by
    let N := C.b9 i
    let a9t : Set U := (Subtype.val : U → M) ⁻¹' S i t
    have hfc : Continuous (fun x : U => F i x.1) :=
      (hF i hi).1.comp_continuous continuous_subtype_val (fun x => x.property)
    have ggC (x : U) : F i x.1 = t ↔ x ∈ a9t := by
      constructor
      · intro hx
        change x.1 ∈ S i t
        exact oW i hi ht ▸ (show x.1 ∈ U ∩ (F i) ⁻¹' {t} from ⟨x.2, hx⟩)
      · intro hx
        have h : x.1 ∈ U ∩ (F i) ⁻¹' {t} := (oW i hi ht).symm ▸ hx
        exact h.2
    have rSN : IsClosed a9t := by
      have heq : a9t = (fun x : U => F i x.1) ⁻¹' {t} := by
        ext x
        exact (ggC x).symm
      rw [heq]
      exact isClosed_singleton.preimage hfc
    have kxt : (t - L) / 2 ∈ Ioo (-L) t := by
      constructor <;> linarith only [ht.1]
    have kxu : (t + L) / 2 ∈ Ioo t L := by
      constructor <;> linarith only [ht.2]
    have gxU := hdom i hi ⟨kxt.1, kxt.2.trans ht.2⟩
    have c9M := hdom i hi ⟨ht.1.trans kxu.1, kxu.2⟩
    have haN := N.acj (z := (q i, (t - L) / 2)) ⟨mem_univ _, gxU⟩
    have hbN := N.acj (z := (q i, (t + L) / 2)) ⟨mem_univ _, c9M⟩
    let aa : U := ⟨N.cO (q i, (t - L) / 2), hNU i hi haN⟩
    let bb : U := ⟨N.cO (q i, (t + L) / 2), hNU i hi hbN⟩
    have adhh : F i aa.1 = (t - L) / 2 := by
      rw [(hF i hi).2.1 _ haN, N.aon _ gxU]
    have adhi : F i bb.1 = (t + L) / 2 := by
      rw [(hF i hi).2.1 _ hbN, N.aon _ c9M]
    have nqV : F i aa.1 < t := by
      rw [adhh]
      exact kxt.2
    have rSO : t < F i bb.1 := by
      rw [adhi]
      exact kxu.1
    have haa : aa ∉ a9t := fun h => (ne_of_lt nqV) ((ggC aa).mpr h)
    have hbb : bb ∉ a9t := fun h => (ne_of_gt rSO) ((ggC bb).mpr h)
    let Ah : Set U := connectedComponentIn a9tᶜ aa
    let Bh : Set U := connectedComponentIn a9tᶜ bb
    have hAh : IsConnected Ah := isConnected_connectedComponentIn_iff.mpr haa
    have hBh : IsConnected Bh := isConnected_connectedComponentIn_iff.mpr hbb
    have hAo : IsOpen Ah := rSN.isOpen_compl.connectedComponentIn
    have hBo : IsOpen Bh := rSN.isOpen_compl.connectedComponentIn
    have es3 (x : U) (hx : x ∈ Ah) : F i x.1 ≠ t :=
      fun he => (connectedComponentIn_subset a9tᶜ aa hx) ((ggC x).mp he)
    have lm2 (x : U) (hx : x ∈ Bh) : F i x.1 ≠ t :=
      fun he => (connectedComponentIn_subset a9tᶜ bb hx) ((ggC x).mp he)
    have ieB (x : U) (hx : x ∈ Ah) : F i x.1 < t :=
      hAh.isPreconnected.gt_of_ne hfc.continuousOn es3
        ⟨aa, mem_connectedComponentIn haa, nqV⟩ hx
    have gxV (x : U) (hx : x ∈ Bh) : t < F i x.1 :=
      hBh.isPreconnected.lt_of_ne hfc.continuousOn lm2
        ⟨bb, mem_connectedComponentIn hbb, rSO⟩ hx
    have hne : Ah ≠ Bh := by
      intro heq
      exact lt_asymm nqV (gxV aa (heq ▸ mem_connectedComponentIn haa))
    let r := min (t + L) (L - t) / 2
    have hmin : 0 < min (t + L) (L - t) :=
      lt_min (by linarith only [ht.1]) (by linarith only [ht.2])
    have hr : 0 < r := half_pos hmin
    have hlo : -L < t - r := by
      have hm := min_le_left (t + L) (L - t)
      dsimp only [r]
      linarith only [ht.1, hm]
    have hhi : t + r < L := by
      have hm := min_le_right (t + L) (L - t)
      dsimp only [r]
      linarith only [ht.2, hm]
    have hshift (s : Ioo (-r) r) : t + (s : ℝ) ∈ Ioo (-L) L := by
      constructor <;> linarith only [hlo, hhi, s.property.1, s.property.2]
    let nqW : Set U := {x | x.1 ∈ N.region (t - r) (t + r)}
    have adhj : IsOpen nqW := (N.a5F _ _).preimage continuous_subtype_val
    let e : (aZ × Ioo (-r) r) ≃ₜ nqW :=
      { toFun := fun z => ⟨⟨N.cO (z.1, t + (z.2 : ℝ)),
          hNU i hi (N.acj ⟨mem_univ _, hdom i hi (hshift z.2)⟩)⟩, by
          refine ⟨N.acj ⟨mem_univ _, hdom i hi (hshift z.2)⟩, ?_, ?_⟩
          · rw [N.aon _ (hdom i hi (hshift z.2))]
            dsimp only
            linarith only [z.2.property.1]
          · rw [N.aon _ (hdom i hi (hshift z.2))]
            dsimp only
            linarith only [z.2.property.2]⟩
        invFun := fun x => ((N.dD x.1.1).1,
          ⟨(N.dD x.1.1).2 - t, by
            constructor <;> linarith only [x.property.2.1, x.property.2.2]⟩)
        left_inv := by
          intro z
          apply Prod.ext
          · change (N.dD (N.cO (z.1, t + (z.2 : ℝ)))).1 = z.1
            exact congrArg Prod.fst
              (N.aon (z.1, t + (z.2 : ℝ)) (hdom i hi (hshift z.2)))
          · apply Subtype.ext
            change (N.dD (N.cO (z.1, t + (z.2 : ℝ)))).2 - t = _
            rw [N.aon _ (hdom i hi (hshift z.2))]
            dsimp only
            ring
        right_inv := by
          intro x
          apply Subtype.ext
          apply Subtype.ext
          change N.cO ((N.dD x.1.1).1,
            t + ((N.dD x.1.1).2 - t)) = x.1.1
          rw [show t + ((N.dD x.1.1).2 - t) =
            (N.dD x.1.1).2 by ring]
          exact N.an7 x.property.1
        continuous_toFun := by
          apply Continuous.subtype_mk
          apply Continuous.subtype_mk
          apply N.acz.continuousOn.comp_continuous
          · exact continuous_fst.prodMk (continuous_const.add
              (continuous_subtype_val.comp continuous_snd))
          · intro z
            exact ⟨mem_univ _, hdom i hi (hshift z.2)⟩
        continuous_invFun := by
          have hc : Continuous (fun x : nqW => N.dD x.1.1) :=
            N.afX.continuousOn.comp_continuous
              (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property.1)
          exact hc.fst.prodMk ((hc.snd.sub continuous_const).subtype_mk _) }
    have bEB : range (fun v : aZ =>
        (e (v, ⟨0, neg_lt_zero.mpr hr, hr⟩) : U)) = a9t := by
      apply Subset.antisymm
      · rintro x ⟨v, rfl⟩
        change N.cO (v, t + 0) ∈ S i t
        simpa only [add_zero] using
          (mem_range_self v : N.cO (v, t) ∈ S i t)
      · intro x hx
        change x.1 ∈ S i t at hx
        obtain ⟨v, hv⟩ := hx
        refine ⟨v, ?_⟩
        apply Subtype.ext
        change N.cO (v, t + 0) = x.1
        simpa only [add_zero] using hv
    have wD (c d : ℝ) (hc : -L ≤ c) (hd : d ≤ L) (hcd : c < d) :
        IsConnected ((Subtype.val : U → M) ⁻¹' N.region c d) := by
      have hprod : univ ×ˢ Ioo c d ⊆ N.acG := by
        rintro z ⟨_, hz⟩
        exact ⟨mem_univ _, hdom i hi ⟨hc.trans_lt hz.1, hz.2.trans_le hd⟩⟩
      have heq : N.cO '' (univ ×ˢ Ioo c d) = N.region c d := by
        apply Subset.antisymm
        · rintro x ⟨z, hz, rfl⟩
          refine ⟨N.acj (hprod hz), ?_⟩
          simpa only [N.aon z (hprod hz).2, mem_Ioo] using hz.2
        · intro x hx
          exact ⟨N.dD x, ⟨mem_univ _, hx.2⟩, N.an7 hx.1⟩
      have hcN : IsConnected (N.region c d) := by
        rw [← heq]
        exact (isConnected_univ.prod (isConnected_Ioo hcd)).image _
          (N.acz.continuousOn.mono hprod)
      exact hcN.preimage_of_isOpenMap Subtype.val_injective cFv.isOpenMap_subtype_val
        (fun x hx => ⟨⟨x, hNU i hi hx.1⟩, rfl⟩)
    have bW3 : (Subtype.val : U → M) ⁻¹' N.region (-L) t ⊆ Ah := by
      apply (wD (-L) t le_rfl ht.2.le ht.1).isPreconnected.subset_connectedComponentIn
      · change N.cO (q i, (t - L) / 2) ∈ N.region (-L) t
        refine ⟨haN, ?_⟩
        rw [N.aon (q i, (t - L) / 2) gxU]
        exact kxt
      · intro x hx hxS
        exact ne_of_lt hx.2.2 ((bzF i hi ht x.1).mp hxS).2
    have cAe : (Subtype.val : U → M) ⁻¹' N.region t L ⊆ Bh := by
      apply (wD t L ht.1.le le_rfl ht.2).isPreconnected.subset_connectedComponentIn
      · change N.cO (q i, (t + L) / 2) ∈ N.region t L
        refine ⟨hbN, ?_⟩
        rw [N.aon (q i, (t + L) / 2) c9M]
        exact kxu
      · intro x hx hxS
        exact ne_of_gt hx.2.1 ((bzF i hi ht x.1).mp hxS).2
    have aec : (fun z => (e z : U)) '' {z | (z.2 : ℝ) < 0} ⊆ Ah := by
      rintro x ⟨z, hz, rfl⟩
      change (z.2 : ℝ) < 0 at hz
      apply bW3
      change N.cO (z.1, t + (z.2 : ℝ)) ∈ N.region (-L) t
      refine ⟨N.acj ⟨mem_univ _, hdom i hi (hshift z.2)⟩, ?_⟩
      rw [N.aon _ (hdom i hi (hshift z.2))]
      exact ⟨(hshift z.2).1, by dsimp only; linarith only [hz]⟩
    have aeB : (fun z => (e z : U)) '' {z | 0 < (z.2 : ℝ)} ⊆ Bh := by
      rintro x ⟨z, hz, rfl⟩
      change 0 < (z.2 : ℝ) at hz
      apply cAe
      change N.cO (z.1, t + (z.2 : ℝ)) ∈ N.region t L
      refine ⟨N.acj ⟨mem_univ _, hdom i hi (hshift z.2)⟩, ?_⟩
      rw [N.aon _ (hdom i hi (hshift z.2))]
      exact ⟨by dsimp only; linarith only [hz], (hshift z.2).2⟩
    have cW : a9t ⊆ frontier Ah ∩ frontier Bh := by
      intro x hx
      have hxS := hx
      obtain ⟨v, rfl⟩ := bEB.symm ▸ hx
      have hn := Poincare.Topology.gx0 hr e v
      have hp := Poincare.Topology.gx1 hr e v
      exact ⟨⟨closure_mono aec hn,
        fun h => (connectedComponentIn_subset a9tᶜ aa (interior_subset h)) hxS⟩,
        ⟨closure_mono aeB hp,
          fun h => (connectedComponentIn_subset a9tᶜ bb (interior_subset h)) hxS⟩⟩
    have hop := Poincare.Topology.jB7 hr adhj e
      (a := aa) (b := bb) (by simpa only [bEB] using haa)
      (by simpa only [bEB] using hbb) (by simpa only [bEB] using hne)
      (by simpa only [bEB] using cW)
    have hAf : frontier Ah = a9t := by simpa only [bEB] using hop.1
    have hBf : frontier Bh = a9t := by simpa only [bEB] using hop.2.1
    have rSP : Ah ∪ a9t ∪ Bh = (univ : Set U) := by
      simpa only [bEB, PreconnectedSpace.connectedComponent_eq_univ] using hop.2.2.2.2
    have aH8 : Ah = {x : U | F i x.1 < t} := by
      ext x
      constructor
      · exact ieB x
      · intro hx
        rcases rSP.symm ▸ (mem_univ x) with (ha | hs) | hb
        · exact ha
        · exact False.elim ((ne_of_lt hx) ((ggC x).mpr hs))
        · exact False.elim (lt_asymm hx (gxV x hb))
    have aUp : Bh = {x : U | t < F i x.1} := by
      ext x
      constructor
      · exact gxV x
      · intro hx
        rcases rSP.symm ▸ (mem_univ x) with (ha | hs) | hb
        · exact False.elim (lt_asymm (ieB x ha) hx)
        · exact False.elim ((ne_of_gt hx) ((ggC x).mpr hs))
        · exact hb
    have xO (c : U) (hc : c ∉ a9t) :
        (Subtype.val : U → M) '' connectedComponentIn a9tᶜ c =
          connectedComponentIn (U \ S i t) c.1 := by
      have hcM : c.1 ∈ U \ S i t := ⟨c.2, hc⟩
      have himage : IsConnected ((Subtype.val : U → M) '' connectedComponentIn a9tᶜ c) :=
        (isConnected_connectedComponentIn_iff.mpr hc).image _ continuous_subtype_val.continuousOn
      apply Subset.antisymm
      · apply himage.isPreconnected.subset_connectedComponentIn
        · exact ⟨c, mem_connectedComponentIn hc, rfl⟩
        · rintro x ⟨y, hy, rfl⟩
          exact ⟨y.2, connectedComponentIn_subset a9tᶜ c hy⟩
      · intro x hx
        let Z := connectedComponentIn (U \ S i t) c.1
        have eNI : Z ⊆ U \ S i t := connectedComponentIn_subset _ _
        have eyj : IsConnected Z := isConnected_connectedComponentIn_iff.mpr hcM
        have adhk : IsConnected ((Subtype.val : U → M) ⁻¹' Z) :=
          eyj.preimage_of_isOpenMap Subtype.val_injective cFv.isOpenMap_subtype_val
            (fun y hy => ⟨⟨y, (eNI hy).1⟩, rfl⟩)
        have hpre : (Subtype.val : U → M) ⁻¹' Z ⊆ a9tᶜ :=
          fun y hy => (eNI hy).2
        have hsub := adhk.isPreconnected.subset_connectedComponentIn
          (show c ∈ (Subtype.val : U → M) ⁻¹' Z from mem_connectedComponentIn hcM) hpre
        exact ⟨⟨x, (eNI hx).1⟩, hsub hx, rfl⟩
    have hAA : (Subtype.val : U → M) '' Ah = A i t := xO aa haa
    have hBB : (Subtype.val : U → M) '' Bh = B i t := xO bb hbb
    have ha : A i t = U ∩ (F i) ⁻¹' Iio t := by
      rw [← hAA, aH8]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hxU, hx⟩
        exact ⟨⟨x, hxU⟩, hx, rfl⟩
    have hb : B i t = U ∩ (F i) ⁻¹' Ioi t := by
      rw [← hBB, aUp]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hxU, hx⟩
        exact ⟨⟨x, hxU⟩, hx, rfl⟩
    have duL : (Subtype.val : U → M) ⁻¹' A i t = Ah := by
      rw [← hAA, preimage_image_eq _ Subtype.val_injective]
    have cWr : (Subtype.val : U → M) ⁻¹' B i t = Bh := by
      rw [← hBB, preimage_image_eq _ Subtype.val_injective]
    have rSQ (E : Set M) (D : Set U)
        (hpre : (Subtype.val : U → M) ⁻¹' E = D) (hDf : frontier D = a9t) :
        U ∩ frontier E = S i t := by
      have heq : (Subtype.val : U → M) ⁻¹' frontier E = a9t := by
        rw [cFv.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
          continuous_subtype_val E, hpre, hDf]
      ext x
      constructor
      · rintro ⟨hxU, hx⟩
        have h : (⟨x, hxU⟩ : U) ∈ (Subtype.val : U → M) ⁻¹' frontier E := hx
        change (⟨x, hxU⟩ : U) ∈ a9t
        exact heq ▸ h
      · intro hx
        have hxU := hSU i hi ht hx
        have h : (⟨x, hxU⟩ : U) ∈ a9t := hx
        refine ⟨hxU, ?_⟩
        change (⟨x, hxU⟩ : U) ∈ (Subtype.val : U → M) ⁻¹' frontier E
        exact heq.symm ▸ h
    have hfa := rSQ (A i t) Ah duL hAf
    have hfb := rSQ (B i t) Bh cWr hBf
    have hca : U ∩ closure (A i t) = U ∩ (F i) ⁻¹' Iic t := by
      ext x
      constructor
      · rintro ⟨hxU, hx⟩
        rw [closure_eq_self_union_frontier] at hx
        rcases hx with hx | hx
        · exact ⟨hxU, (show F i x < t from (ha ▸ hx).2).le⟩
        · have hxS : x ∈ S i t := hfa ▸ ⟨hxU, hx⟩
          have nqX : x ∈ U ∩ (F i) ⁻¹' {t} := (oW i hi ht).symm ▸ hxS
          exact ⟨hxU, (show F i x = t from nqX.2).le⟩
      · rintro ⟨hxU, hx⟩
        refine ⟨hxU, ?_⟩
        rcases (show F i x ≤ t from hx).lt_or_eq with hlt | heq
        · exact subset_closure (ha.symm ▸ ⟨hxU, hlt⟩)
        · have hxS : x ∈ S i t := oW i hi ht ▸ ⟨hxU, heq⟩
          exact (hfa.symm ▸ hxS).2.1
    have hcb : U ∩ closure (B i t) = U ∩ (F i) ⁻¹' Ici t := by
      ext x
      constructor
      · rintro ⟨hxU, hx⟩
        rw [closure_eq_self_union_frontier] at hx
        rcases hx with hx | hx
        · exact ⟨hxU, (show t < F i x from (hb ▸ hx).2).le⟩
        · have hxS : x ∈ S i t := hfb ▸ ⟨hxU, hx⟩
          have nqX : x ∈ U ∩ (F i) ⁻¹' {t} := (oW i hi ht).symm ▸ hxS
          exact ⟨hxU, (show F i x = t from nqX.2).ge⟩
      · rintro ⟨hxU, hx⟩
        refine ⟨hxU, ?_⟩
        rcases (show t ≤ F i x from hx).lt_or_eq with hlt | heq
        · exact subset_closure (hb.symm ▸ ⟨hxU, hlt⟩)
        · have hxS : x ∈ S i t := oW i hi ht ▸ ⟨hxU, heq.symm⟩
          exact (hfb.symm ▸ hxS).2.1
    refine ⟨oW i hi ht, ha, hb, ?_, ?_, ?_, ?_, ?_, hca, hcb, hfa, hfb, ?_, ?_, ?_⟩
    · rw [← hAA]
      exact cFv.isOpenMap_subtype_val _ hAo
    · rw [← hBB]
      exact cFv.isOpenMap_subtype_val _ hBo
    · rw [← hAA]
      exact hAh.image _ continuous_subtype_val.continuousOn
    · rw [← hBB]
      exact hBh.image _ continuous_subtype_val.continuousOn
    · apply disjoint_left.mpr
      intro x hxA hxB
      exact lt_asymm (show F i x < t from (ha ▸ hxA).2)
        (show t < F i x from (hb ▸ hxB).2)
    · intro x hx
      rw [ha]
      refine ⟨hNU i hi hx.1, ?_⟩
      change F i x < t
      rw [(hF i hi).2.1 x hx.1]
      exact hx.2.2
    · intro x hx
      rw [hb]
      refine ⟨hNU i hi hx.1, ?_⟩
      change t < F i x
      rw [(hF i hi).2.1 x hx.1]
      exact hx.2.1
    · ext x
      constructor
      · rintro ((hx | hx) | hx)
        · exact (ha ▸ hx).1
        · exact hSU i hi ht hx
        · exact (hb ▸ hx).1
      · intro hxU
        rcases lt_trichotomy (F i x) t with hlt | heq | hgt
        · exact Or.inl (Or.inl (ha.symm ▸ ⟨hxU, hlt⟩))
        · exact Or.inl (Or.inr (oW i hi ht ▸ ⟨hxU, heq⟩))
        · exact Or.inr (hb.symm ▸ ⟨hxU, hgt⟩)
  have ana {s : ℝ} (hs : s ∈ Ioo (L / 2) L) : s ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, hs.1], hs.2⟩
  have hadj (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active)
      (s : ℝ) (hs : s ∈ Ioo (L / 2) L) (t : ℝ) (ht : t ∈ Ioo (L / 2) L) :
      U ∩ closure (A i s) ⊆ A (i + 1) t ∧ U ∩ closure (B (i + 1) t) ⊆ B i s := by
    obtain ⟨_, ha, hb, _, _, hAc, _, _, hca, _, hfa, _, _, _, _⟩ :=
      ahw i hi s (ana hs)
    obtain ⟨_, hna, _, adhl, _, _, _, _, _, hncb, _, _, _, _, _⟩ :=
      ahw (i + 1) hn t (ana ht)
    have hSA : S i s ⊆ A (i + 1) t := by
      rintro x ⟨v, rfl⟩
      have ajL := (C.b9 i).acj (z := (v, s))
        ⟨mem_univ _, hdom i hi (ana hs)⟩
      have bpT : (C.b9 i).cO (v, s) ∈ (C.b9 i).region (L / 2) L := by
        refine ⟨ajL, ?_⟩
        rw [(C.b9 i).aon (v, s) (hdom i hi (ana hs))]
        exact hs
      have aUm := (C.aBY i hi hn).1 bpT
      rw [hna]
      refine ⟨hNU (i + 1) hn aUm, ?_⟩
      change F (i + 1) ((C.b9 i).cO (v, s)) < t
      rw [(hF (i + 1) hn).2.1 _ aUm]
      exact (C.aGi i hi hn ⟨ajL, aUm⟩).2.2.2.trans ht.1
    have hSB : S (i + 1) t ⊆ B i s := by
      rintro x ⟨v, rfl⟩
      have aUm := (C.b9 (i + 1)).acj (z := (v, t))
        ⟨mem_univ _, hdom (i + 1) hn (ana ht)⟩
      have atQ : (C.b9 (i + 1)).cO (v, t) ∉ (C.b9 i).carrier := by
        intro ajL
        have h := (C.aGi i hi hn ⟨ajL, aUm⟩).2.2.2
        rw [(C.b9 (i + 1)).aon _ (hdom (i + 1) hn (ana ht))] at h
        exact lt_asymm ht.1 h
      rw [hb]
      refine ⟨hNU (i + 1) hn aUm, ?_⟩
      change s < F i ((C.b9 (i + 1)).cO (v, t))
      rw [(hnext i hi hn).2 _ ⟨aUm, atQ⟩]
      exact hs.2
    have hpS : (C.b9 i).cO (q i, s) ∈ S i s := mem_range_self _
    have a4g : (C.b9 i).cO (q i, s) ∈ closure (A i s) :=
      (hfa.symm ▸ hpS).2.1
    obtain ⟨w, hwn, hwi⟩ := mem_closure_iff.mp a4g _ adhl (hSA hpS)
    have hsign (x : M) (hx : x ∈ A i s) : F (i + 1) x < t := by
      apply hAc.isPreconnected.gt_of_ne
        ((hF (i + 1) hn).1.mono (fun _ h => (ha ▸ h).1)) ?_ ?_ hx
      · intro y hy heq
        have hyS : y ∈ S (i + 1) t :=
          oW (i + 1) hn (ana ht) ▸ ⟨(ha ▸ hy).1, heq⟩
        exact lt_asymm (show F i y < s from (ha ▸ hy).2)
          (show s < F i y from (hb ▸ hSB hyS).2)
      · exact ⟨w, hwi, (hna ▸ hwn).2⟩
    have hac : U ∩ closure (A i s) ⊆ A (i + 1) t := by
      intro x hx
      have hxi := hca ▸ hx
      rcases (show F i x ≤ s from hxi.2).lt_or_eq with hlt | heq
      · rw [hna]
        exact ⟨hx.1, hsign x (ha.symm ▸ ⟨hx.1, hlt⟩)⟩
      · exact hSA (oW i hi (ana hs) ▸ ⟨hx.1, heq⟩)
    refine ⟨hac, ?_⟩
    intro x hx
    have aPb := hncb ▸ hx
    rw [hb]
    refine ⟨hx.1, ?_⟩
    change s < F i x
    by_contra hnot
    have ajL : x ∈ U ∩ closure (A i s) :=
      hca.symm ▸ ⟨hx.1, le_of_not_gt hnot⟩
    exact (not_lt_of_ge (show t ≤ F (i + 1) x from aPb.2))
      (show F (i + 1) x < t from (hna ▸ hac ajL).2)
  have hmid : 3 * L / 4 ∈ Ioo (L / 2) L := by constructor <;> linarith only [hL]
  have aj4 (i : ℤ) (hi : i ∈ C.shape.active) (j : ℤ) (hj : j ∈ C.shape.active)
      (hij : i < j) (s : ℝ) (hs : s ∈ Ioo (L / 2) L)
      (t : ℝ) (ht : t ∈ Ioo (L / 2) L) :
      U ∩ closure (A i s) ⊆ A j t ∧ U ∩ closure (B j t) ⊆ B i s := by
    let P (k : ℤ) := ∀ s ∈ Ioo (L / 2) L, ∀ t ∈ Ioo (L / 2) L,
      U ∩ closure (A i s) ⊆ A k t ∧ U ∩ closure (B k t) ⊆ B i s
    have hP : P j := by
      refine Int.leInduction (m := i + 1)
        (motive := fun k _ => k ∈ C.shape.active → P k) ?_ ?_ j (by omega) hj
      · intro hn
        exact hadj i hi hn
      · intro k hik ih hk₁ s hs t ht
        have hk : k ∈ C.shape.active := aAb hi hk₁ (by omega) (by omega)
        have hp := ih hk s hs (3 * L / 4) hmid
        have hn := hadj k hk hk₁ (3 * L / 4) hmid t ht
        have hAk : A k (3 * L / 4) ⊆ U ∩ closure (A k (3 * L / 4)) :=
          fun _ hx => ⟨(connectedComponentIn_subset _ _ hx).1, subset_closure hx⟩
        have hBk : B k (3 * L / 4) ⊆ U ∩ closure (B k (3 * L / 4)) :=
          fun _ hx => ⟨(connectedComponentIn_subset _ _ hx).1, subset_closure hx⟩
        exact ⟨hp.1.trans (hAk.trans hn.1), hn.2.trans (hBk.trans hp.2)⟩
    exact hP s hs t ht
  exact ⟨cFv, eaO, hnext, ahw, aj4⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.ac8o :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qf (Qd ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qe M] [Qi M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      (∃ N ∈ H.vP, N.center ∈ H.X ∧ N.bAz) →
      ∀ N ∈ H.vP, N.center ∈ H.X → N.bAz := by
  classical
  obtain ⟨oB, hpos, hcap, agN⟩ :=
    axp.lrp.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H hH hsource
  obtain ⟨label, agN⟩ := agN H hH
  let : PreconnectedSpace H.X :=
    Subtype.preconnectedSpace H.bho.isPreconnected
  obtain ⟨N0, hN0, ifV, nnN⟩ := hsource
  have ac8p : ¬ N0.IsSeparating := by
    intro hsep
    exact (N0.jCd.mp hsep) nnN
  have ac8q : label ⟨N0.center, ifV⟩ ≠ true := by
    intro aRU
    exact ac8p ((agN N0 hN0 ifV).mp aRU)
  intro N hN hNX
  have igf : ¬ N.IsSeparating := by
    intro hsep
    apply ac8q
    exact
      (label.apply_eq_of_preconnectedSpace
        ⟨N0.center, ifV⟩ ⟨N.center, hNX⟩).trans
        ((agN N hN hNX).mpr hsep)
  by_contra hnon
  exact igf ((N.jCd.mpr hnon))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff ENNReal NNReal
universe u
namespace PoincareMT.d9
theorem nrd
    {h : aZ → ℝ} (hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    {α : ℝ} (hα : 0 < α)
    (hslope : ∀ (q : aZ) (v : TangentSpace (𝓡 2) q),
      |mvfderiv (𝓡 2) h q v| ≤ α * (norm : Qd ℝ (Fin 3) → ℝ)
        (mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => p.1) q v))
    (p q : aZ) : |h q - h p| ≤ α * Real.pi := by
  let g := Poincare.Geometry.Riemannian.akh.ady 2
  let K : ℝ≥0 := ⟨α, hα.le⟩
  have hnorm (x : aZ) (v : TangentSpace (𝓡 2) x) :
      g.cV x v = (norm : Qd ℝ (Fin 3) → ℝ)
        (mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) x v) := by
    change Real.sqrt (g.inner x v v) = _
    rw [Poincare.Geometry.Riemannian.akh.buU,
      RiemannianMetric.a8E]
    exact (norm_eq_sqrt_real_inner _).symm
  have he := g.dxK
    (hsmooth.of_le (by simp)) (K := K) (show 0 < K from hα)
    (fun x v => by rw [hnorm]; exact hslope x v) q p
  have hg : g.edist q p ≤ ENNReal.ofReal Real.pi := by
    rw [Poincare.Geometry.Riemannian.akh.cGd (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Real.arccos_le_pi _)
  have hbound : ENNReal.ofReal |h q - h p| ≤ ENNReal.ofReal (α * Real.pi) := by
    calc
      ENNReal.ofReal |h q - h p| = edist (h q) (h p) := by
        rw [edist_dist, Real.dist_eq]
      _ ≤ (K : ℝ≥0∞) * g.edist q p := he
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal Real.pi := mul_le_mul' le_rfl hg
      _ = ENNReal.ofReal (α * Real.pi) := by
        rw [ENNReal.ofReal_mul hα.le]
        change _ = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal Real.pi
        rw [ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hα.le Real.pi_pos.le)).mp hbound
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem addp
    (hS : ca5) (hD : cgn)
    {M : Type u} [Qa M] [Qf E3 M]
    [Qg (𝓡 3) ∞ M] [Qe M] [Qi M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (A B : bnP g)
    (hA : A.aqJ = bkU.bcw)
    (hB : B.aqJ = bkU.bcw)
    (hcompact : Qc (A.carrier ∪ B.carrier)) :
    ∃ kind : bay,
      Nonempty (aDp kind (A.carrier ∪ B.carrier)) := by
  obtain ⟨P1⟩ := nqc A hA
  obtain ⟨P2⟩ := nqc B hB
  obtain ⟨v, hv, _haway, ahw, hh, hleft, hright,
    F, _hFD, hFc, _hFloc, _hFi, _hFdis, _hpreimage,
    aad, S, e, hes, _het, _hef, he, hei, hdis, acX, ahJ,
    _hretained, hcases⟩ :=
    adfi hS A B P2 hcompact
  rcases hcases with ⟨kH, abH⟩ | ⟨kH, mo⟩
  · refine ⟨.boG,
      adeK
        hS hD A B P1 P2 hcompact ?_⟩
    refine
      { v := v
        v_mem := hv
        cuts := ?_
        F := F
        lift_eq := hFc
        psi := _
        collar := aad
        S := S
        npV := kH
        e := e
        source_eq := hes
        smooth := he
        yF := hei
        disjoint := hdis
        ray := fun q t ht => (acX q t ht).1
        rRO := fun t ht => (ahJ t ht).2.2.1
        negative := abH }
    dsimp only
    intro a b hva hab hbL
    rcases ahw a b hva hab hbL with
      ⟨_hV, hW, _hclosure, _hinterior, _hc, hsub,
        _hfW, _hfV, hcover, adq, wD, _hslab⟩
    exact ⟨hW, hsub, hcover, adq, wD⟩
  · refine ⟨.cmQ,
      adeD
        A B P1 P2 hcompact v ((v + A.epsilon⁻¹) / 2)
        ((A.epsilon⁻¹ - v) / 4) hv hh hleft hright ?_ S e hes he hei hdis ?_⟩
    · intro a b hva hab hbL
      rcases ahw a b hva hab hbL with
        ⟨_hV, _hW, _hclosure, _hinterior, _hc, hsub,
          _hfW, _hfV, _hcover, _hoverlap, _hregion, abC⟩
      exact ⟨hsub, abC⟩
    · have ht : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) (13 / 16) := by
        constructor <;> norm_num
      simpa only [kH, one_mul, mul_one_div] using (mo (1 / 2) ht).2
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
universe u
variable {M : Type u} [Qa M]
  [Qf (Qd ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem igH
    (A B : d9 g)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (f : aZ → ℝ)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfd : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (G : Diffeomorph CylModel CylModel e8 e8 ∞)
    (R : ℝ) (hR : 0 < R)
    (bCT : ∀ p : e8, (G p).2 ≤ 0 ↔ p.2 ≤ 0)
    (aoQ : ∀ p : e8, (G p).2 = 0 ↔ p.2 = 0)
    (a6r : ∀ (q : aZ) (t : ℝ), |t| < R →
      A.cO ((G (q, t)).1, f (G (q, t)).1 + (G (q, t)).2) =
        B.cO (q, s + t)) :
    ∃ (r : ℝ)
      (DA : Diffeomorph CylModel (𝓡 3) e8 A.aeb ∞)
      (T : Diffeomorph CylModel (𝓡 3) e8 B.aeb ∞),
      0 < r ∧
      (∀ p, (A.dD (DA p)).1 = p.1) ∧
      (∀ q, A.dD (DA (q, 0)) = (q, f q)) ∧
      (∀ p, (A.dD (DA p)).2 ≤ f p.1 ↔ p.2 ≤ 0) ∧
      (∀ p, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
      (∀ p, |p.2| < r → (DA p : M) = T p) := by
  obtain ⟨rA, DA, hrA, ct2, fhL, bXc⟩ :=
    A.dRT f hf hfd
  obtain ⟨rB, DB, hrB, oWc, igI, igJ⟩ :=
    B.dRT (fun _ => s)
      contMDiff_const (fun _ => hs)
  let T := G.symm.trans DB
  have aX6 (p : e8) :
      s < (B.dD (T p)).2 ↔ 0 < p.2 := by
    have h1 := igJ (G.symm p)
    have h2 := bCT (G.symm p)
    rw [G.apply_symm_apply] at h2
    change (B.dD (DB (G.symm p))).2 ≤ s ↔ (G.symm p).2 ≤ 0 at h1
    have h3 : (B.dD (T p)).2 ≤ s ↔ p.2 ≤ 0 := h1.trans h2.symm
    simpa only [not_le] using not_congr h3
  let U : Set e8 :=
    {p | |p.2| < rA ∧ |(G.symm p).2| < min R rB}
  have hU : IsOpen U :=
    (isOpen_lt continuous_snd.abs continuous_const).inter
      (isOpen_lt (continuous_snd.comp G.symm.continuous).abs continuous_const)
  have b5p (q : aZ) : (q, (0 : ℝ)) ∈ U := by
    have hz := aoQ (G.symm (q, 0))
    rw [G.apply_symm_apply] at hz
    have hz' : (G.symm (q, 0)).2 = 0 := hz.mp rfl
    exact ⟨by simpa using hrA, by simpa [hz'] using lt_min hR hrB⟩
  obtain ⟨r, hr, igK⟩ := aOB.dn3 ⟨U, hU⟩ b5p
  have hagree (p : e8) (hp : |p.2| < r) :
      (DA p : M) = T p := by
    obtain ⟨hpA, hpB⟩ := igK p hp
    let z := G.symm p
    have hmap := a6r z.1 z.2 (hpB.trans_le (min_le_left _ _))
    have hz : G z = p := G.apply_symm_apply p
    rw [hz] at hmap
    have hDB : (DB z : M) = B.cO (z.1, s + z.2) := by
      have fhM := igI z (hpB.trans_le (min_le_right _ _))
      change B.dD (DB z) = (z.1, s + z.2) at fhM
      have jU := B.aif (DB z).property
      rw [fhM] at jU
      exact jU.symm
    have hDA : (DA p : M) = A.cO (p.1, f p.1 + p.2) := by
      have fhN := fhL p hpA
      change A.dD (DA p) = (p.1, f p.1 + p.2) at fhN
      have jU := A.aif (DA p).property
      rw [fhN] at jU
      exact jU.symm
    exact hDA.trans (hmap.trans hDB.symm)
  refine ⟨r, DA, T, hr, ct2, ?_, ?_, aX6, hagree⟩
  · intro q
    simpa using fhL (q, 0) (by simpa using hrA)
  · exact bXc
theorem rWW :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qf (Qd ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qe M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∀ f : aZ → ℝ,
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
        (∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) →
        range (fun q => A.cO (q, f q)) =
          range (fun q => B.cO (q, s)) →
        (∀ x ∈ A.carrier ∩ B.carrier,
          s < (B.dD x).2 ↔
            f (A.dD x).1 < (A.dD x).2) →
        ∃ (r : ℝ)
          (DA : Diffeomorph CylModel (𝓡 3) e8 A.aeb ∞)
          (T : Diffeomorph CylModel (𝓡 3) e8 B.aeb ∞),
          0 < r ∧
          (∀ p, (A.dD (DA p)).1 = p.1) ∧
          (∀ q, A.dD (DA (q, 0)) = (q, f q)) ∧
          (∀ p, (A.dD (DA p)).2 ≤ f p.1 ↔ p.2 ≤ 0) ∧
          (∀ p, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p, |p.2| < r → (DA p : M) = T p) := by
  obtain ⟨ε₀, hε₀, bvP, bLA⟩ := aduW.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
  obtain ⟨r, G, hr, bCT, aoQ, hagree⟩ :=
    bLA A B hA hB s hs hc f hf hfd hrange kH
  apply igH A B s hs f hf hfd G r hr bCT aoQ
  intro q t ht
  obtain ⟨_, hct, heq⟩ := hagree t ht
  rw [heq q]
  dsimp only
  have hcancel : f (A.dD (B.cO (q, s + t))).1 +
      ((A.dD (B.cO (q, s + t))).2 -
        f (A.dD (B.cO (q, s + t))).1) =
      (A.dD (B.cO (q, s + t))).2 := by ring
  rw [hcancel]
  exact A.aif (hct q)
end PoincareMT.d9
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
open Classical in
theorem aaH3
    {X α : Type*} [MetricSpace X]
    {e : α → OpenPartialHomeomorph X V3} {R : Set X}
    (hR : IsCompact R) (he : j3 e R)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2}
    {g : P2 → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hgR : MapsTo g K.space R)
    (aQQ : ∀ x ∈ K.space,g x ∈ frontier R ↔ x ∈ B)
    (f : V2 → X)
    (hf : e5 e f D2)
    (hfi : IsEmbedding (fun x : D2 => f x))
    (hfR : MapsTo f D2 R)
    (aBq : ∀ x : D2,f x ∈ frontier R ↔ (x : V2) ∈ Q2)
    (cVm : ¬ ∃ F : C(D2,frontier R),∀ x : Q2,
      (F ⟨x,sphere_subset_closedBall x.property⟩ : X) = f x)
    (fq : ∀ y ∈ (g '' K.space) ∩ frontier R,y ∈ f '' D2 →
      ∃ C : aes e (g '' K.space) (f '' D2) y true,
        (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔ 0 ≤ (C.coordinates v).1.2) ∧
        ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔ (C.coordinates v).1.2 = 0)
    (hinterior : ∀ y ∈ (g '' K.space) ∩ interior R,y ∈ f '' D2 →
      Nonempty (aes e (g '' K.space) (f '' D2) y false))
    (ai4 : ∀ k : V2 → X,
      e5 e k D2 → IsEmbedding (fun x : D2 => k x) →
      MapsTo k D2 R → (∀ x : D2,k x ∈ frontier R ↔ (x : V2) ∈ Q2) →
      (¬ ∃ F : C(D2,frontier R),∀ x : Q2,
        (F ⟨x,sphere_subset_closedBall x.property⟩ : X) = k x) →
      (∀ y ∈ (g '' K.space) ∩ frontier R,y ∈ k '' D2 →
        ∃ C : aes e (g '' K.space) (k '' D2) y true,
          (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔ 0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔ (C.coordinates v).1.2 = 0) →
      (∀ y ∈ (g '' K.space) ∩ interior R,y ∈ k '' D2 →
        Nonempty (aes e (g '' K.space) (k '' D2) y false)) →
      Nat.card (ConnectedComponents (D2 ∩ f ⁻¹' (g '' K.space) : Set V2)) ≤
        Nat.card (ConnectedComponents (D2 ∩ k ⁻¹' (g '' K.space) : Set V2))) :
    let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    ∃ (J : SimplicialComplex ℝ P2), J.faces.Finite ∧ J.space = a '' D2 ∧
      ∃ C : aIt J.space K.space (f ∘ a.symm) g B,
        (¬ ∃ i, ∃ (n : ℕ) (P : Polygon P2 (n+3)), Function.Injective P ∧
          P.vH ∧ P.boundary ℝ = C.pieces i ∧
          closure P.inside ⊆ interior K.space \ B) ∧
        Nonempty (aIt K.space J.space g (f ∘ a.symm) (frontier J.space)) := by
  classical
  intro a
  have hball := (arl (ι := Fin 2)).affine_image
    a.toContinuousLinearMap.toContinuousAffineMap a.injective.injOn
  obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJs,_⟩,_⟩,_⟩ := hball
  change J.space = a '' D2 at hJs
  have bze : Convex ℝ J.space := hJs.symm ▸
    (convex_closedBall (0 : V2) 1).linear_image a.toLinearMap
  have c0l : frontier J.space = a '' Q2 := by
    rw [hJs]
    change frontier (a.toHomeomorph '' D2) = a.toHomeomorph '' Q2
    rw [←a.toHomeomorph.image_frontier,frontier_closedBall _ (by norm_num : (1:ℝ)≠0)]
  have wL (x : P2) (hx : x ∈ J.space) : a.symm x ∈ D2 := by
    obtain ⟨y,hy,rfl⟩ := hJs.subset hx
    simpa using hy
  have yI (x : V2) (hx : x ∈ D2) : a x ∈ J.space :=
    hJs.symm.subset (mem_image_of_mem a hx)
  have gSu (x : P2) : x ∈ frontier J.space ↔ a.symm x ∈ Q2 := by
    rw [c0l]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨a.symm x,hx,a.apply_symm_apply x⟩
  let f0 : P2 → X := f ∘ a.symm
  have hf0 : e5 e f0 J.space :=
    hf.afH J hJ
      ((J.wY a.symm.toContinuousLinearMap.toContinuousAffineMap).afb hJ)
      wL
  have gSv : InjOn f0 J.space := by
    intro x hx y hy hxy
    have hh := congrArg Subtype.val (hfi.injective
      (a₁ := ⟨a.symm x,wL x hx⟩) (a₂ := ⟨a.symm y,wL y hy⟩) hxy)
    exact a.symm.injective hh
  have qTG : MapsTo f0 J.space R := fun x hx => hfR (wL x hx)
  have ftS : ∀ x ∈ J.space,f0 x ∈ frontier R ↔ x ∈ frontier J.space :=
    fun x hx => (aBq ⟨a.symm x,wL x hx⟩).trans (gSu x).symm
  have aNM : f0 '' J.space = f '' D2 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨a.symm x,wL x hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨a x,yI x hx,by simp [f0]⟩
  have apy : ∀ x ∈ K.space,∀ y ∈ J.space,g x = f0 y →
      (x ∈ B ↔ y ∈ frontier J.space) := by
    intro x hx y hy hxy
    rw [←aQQ x hx,←ftS y hy,hxy]
  have hbc : ∀ y ∈ J.space ∩ frontier J.space,f0 y ∈ g '' K.space →
      Nonempty (aes e (g '' K.space) (f0 '' J.space) (f0 y) true) := by
    intro y hy hys
    obtain ⟨C,_,_⟩ := fq (f0 y) ⟨hys,(ftS y hy.1).mpr hy.2⟩
      (aNM.subset (mem_image_of_mem f0 hy.1))
    simpa only [aNM] using (show Nonempty _ from ⟨C⟩)
  have hic : ∀ y ∈ J.space \ frontier J.space,f0 y ∈ g '' K.space →
      Nonempty (aes e (g '' K.space) (f0 '' J.space) (f0 y) false) := by
    intro y hy hys
    have aB5 : f0 y ∈ interior R :=
      (mem_interior_iff_notMem_frontier (qTG hy.1)).mpr
        (fun hh => hy.2 ((ftS y hy.1).mp hh))
    have hh := hinterior (f0 y) ⟨hys,aB5⟩ (aNM.subset (mem_image_of_mem f0 hy.1))
    simpa only [aNM] using hh
  obtain ⟨⟨M⟩,⟨C⟩⟩ := keY he.compatible
    K J hK hJ hg hf0 hgi gSv B (frontier J.space) apy hbc hic
  refine ⟨J,hJ,hJs,C,?_,⟨M⟩⟩
  intro adX
  obtain ⟨k,hk,hki,hkR,hfix,aRx,hsub,aas,hcount,⟨W,hW,hRW,hagree⟩,mD⟩ :=
    aaHu hR he J hJ bze
      (K.adC hK) hf0 hg gSv hgi qTG hgR ftS aQQ
      C M adX hic
  let k0 : V2 → X := k ∘ a
  have aMM : k0 '' D2 = k '' J.space := by
    rw [hJs,Set.image_image]
    rfl
  obtain ⟨_,_,_,_,_,_,⟨_,⟨J0,hJ0,iO2,_⟩,_⟩,_⟩ := arl (ι := Fin 2)
  have hk0 : e5 e k0 D2 := by
    rw [←iO2]
    exact hk.afH J0 hJ0
      ((J0.wY a.toContinuousLinearMap.toContinuousAffineMap).afb hJ0)
      (fun x hx => yI x (iO2.subset hx))
  let H : D2 ≃ₜ J.space := (a.toHomeomorph.image D2).trans (Homeomorph.setCongr hJs.symm)
  have iO3 : IsEmbedding (fun x : D2 => k0 x) := hki.comp H.isEmbedding
  have mJ8 : MapsTo k0 D2 R := fun x hx => hkR (yI x hx)
  have mJ9 : ∀ x : D2,k0 x ∈ frontier R ↔ (x : V2) ∈ Q2 := by
    intro x
    exact (aRx (a x) (yI x x.property)).trans
      ((gSu (a x)).trans (by simp))
  have aaH4 : EqOn k0 f Q2 := by
    intro x hx
    exact (hfix ((gSu (a x)).mpr (by simpa using hx))).trans (by simp [f0])
  have iO4 : ¬ ∃ F : C(D2,frontier R),∀ x : Q2,
      (F ⟨x,sphere_subset_closedBall x.property⟩ : X) = k0 x := by
    rintro ⟨F,hF⟩
    exact cVm ⟨F,fun x => (hF x).trans (aaH4 x.property)⟩
  have mKa : ∀ y ∈ (g '' K.space) ∩ frontier R,y ∈ k0 '' D2 →
      ∃ C : aes e (g '' K.space) (k0 '' D2) y true,
        (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔ 0 ≤ (C.coordinates v).1.2) ∧
        ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔ (C.coordinates v).1.2 = 0 := by
    intro y hy hyk
    have hyW := hRW hy.2
    have hyf := aNM.subset ((hagree y hyW).mp (aMM.subset hyk))
    obtain ⟨A,hAR,hAfr⟩ := fq y hy hyf
    exact A.aaH6 hW hyW
      (fun z hz => by rw [aMM,←aNM]; exact hagree z hz) hAR hAfr
  have mKb : ∀ y ∈ (g '' K.space) ∩ interior R,y ∈ k0 '' D2 →
      Nonempty (aes e (g '' K.space) (k0 '' D2) y false) := by
    intro y hy hyk
    obtain ⟨x,hx,hxy⟩ := aMM.subset hyk
    have aUm : x ∈ J.space ∩ k ⁻¹' (g '' K.space) :=
      ⟨hx,show k x ∈ g '' K.space from hxy.symm ▸ hy.1⟩
    have hyf : y ∈ f '' D2 := aNM.subset
      ⟨x,(hsub aUm).1,(aas x aUm).symm.trans hxy⟩
    obtain ⟨A⟩ := hinterior y hy hyf
    have hh := mD y false ⟨hy.1,aMM.subset hyk⟩ (aNM.symm ▸ A)
    simpa only [aMM] using hh
  have hmin := ai4 k0 hk0 iO3 mJ8 mJ9 iO4 mKa mKb
  have ftT := keZ a.toHomeomorph D2 f (g '' K.space)
  have f7g := keZ a.toHomeomorph D2 k0 (g '' K.space)
  change Nat.card (ConnectedComponents ((a '' D2) ∩ (k0 ∘ a.symm) ⁻¹' (g '' K.space) : Set P2)) = _ at f7g
  change Nat.card (ConnectedComponents ((a '' D2) ∩ f0 ⁻¹' (g '' K.space) : Set P2)) = _ at ftT
  have fO3 : k0 ∘ a.symm = k := by
    funext x
    simp [k0]
  rw [fO3,←hJs] at f7g
  rw [←hJs] at ftT
  change Nat.card (ConnectedComponents (J.space ∩ f0 ⁻¹' (g '' K.space) : Set P2)) = _ at ftT
  rw [f7g,ftT] at hcount
  exact (not_lt_of_ge hmin) hcount
open Classical in
theorem aiV.aaH7
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (s : oG e S)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2}
    (p : P2 → lY ι κ L)
    (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ closure (p7 ι κ L \ D))
    (hpp : ∀ x ∈ K.space,p x ∈ frontier (closure (p7 ι κ L \ D)) ↔ x ∈ B)
    (mD : ∀ x ∈ S ∩ frontier (closure (p7 ι κ L \ D)),
      ∃ Q : OpenPartialHomeomorph (lY ι κ L) V3,
        x ∈ Q.source ∧ Q x = 0 ∧
        (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
        (∀ y ∈ Q.source,y ∈ S ↔ Q y 1 = 0) ∧
        ∀ y ∈ Q.source,y ∈ frontier (closure (p7 ι κ L \ D)) ↔ Q y 0 = 0) :
    let X := lY ι κ L
    let E := closure (p7 ι κ L \ D)
    let disks : Set (V2 → X) := {j |
      e5 e j D2 ∧ IsEmbedding (fun x : D2 => j x) ∧
      MapsTo j D2 E ∧ (∀ x : D2,j x ∈ frontier E ↔ (x : V2) ∈ Q2) ∧
      (¬ ∃ F : C(D2,frontier E),∀ x : Q2,
        (F ⟨x,sphere_subset_closedBall x.property⟩ : X) = j x) ∧
      (∀ y ∈ S ∩ frontier E,y ∈ j '' D2 →
        ∃ C : aes e (S ∩ E) (j '' D2) y true,
          (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ E ↔ 0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier E ↔ (C.coordinates v).1.2 = 0) ∧
      ∀ y ∈ S ∩ interior E,y ∈ j '' D2 →
        Nonempty (aes e (S ∩ E) (j '' D2) y false)}
    let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    ∃ f ∈ disks,
      (∀ k ∈ disks,Nat.card (ConnectedComponents (D2 ∩ f ⁻¹' S : Set V2)) ≤
        Nat.card (ConnectedComponents (D2 ∩ k ⁻¹' S : Set V2))) ∧
      Nonempty (aIt K.space D2 p f Q2) ∧
      ∃ (J : SimplicialComplex ℝ P2),J.faces.Finite ∧ J.space = a '' D2 ∧
        ∃ C : aIt J.space K.space (f ∘ a.symm) p B,
          (¬ ∃ i,∃ (n : ℕ) (P : Polygon P2 (n+3)),Function.Injective P ∧
            P.vH ∧ P.boundary ℝ = C.pieces i ∧
            closure P.inside ⊆ interior K.space \ B) ∧
          Nonempty (aIt K.space J.space p (f ∘ a.symm) (frontier J.space)) := by
  classical
  intro X E disks a
  obtain ⟨f,hf,hmin,oq⟩ := b.aaED he hdim hi
    s K hK p hp hpi hps mD
  refine ⟨f,hf,hmin,oq,?_⟩
  obtain ⟨asx,hfi,hfR,aBq,cVm,hfbc,ftQ⟩ := hf
  have hpR : MapsTo p K.space E := fun x hx => (hps.subset (mem_image_of_mem p hx)).2
  have kS (k : V2 → X) (hk : MapsTo k D2 E) :
      D2 ∩ k ⁻¹' (p '' K.space) = D2 ∩ k ⁻¹' S := by
    ext x
    simp only [mem_inter_iff,mem_preimage,hps]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hk h.1⟩⟩
  have hbc : ∀ y ∈ (p '' K.space) ∩ frontier E,y ∈ f '' D2 →
      ∃ C : aes e (p '' K.space) (f '' D2) y true,
        (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ E ↔ 0 ≤ (C.coordinates v).1.2) ∧
        ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier E ↔ (C.coordinates v).1.2 = 0 := by
    intro y hy hyf
    rw [hps]
    exact hfbc y ⟨(hps.subset hy.1).1,hy.2⟩ hyf
  have hic : ∀ y ∈ (p '' K.space) ∩ interior E,y ∈ f '' D2 →
      Nonempty (aes e (p '' K.space) (f '' D2) y false) := by
    intro y hy hyf
    simpa only [hps] using ftQ y ⟨(hps.subset hy.1).1,hy.2⟩ hyf
  apply aaH3
    (b.bQQ he hdim hi).1 (b.dX2 he hdim hi)
    K hK hp hpi hpR hpp f asx hfi hfR aBq cVm hbc hic
  intro k hk hki hkR aRx f66 hkbc hkic
  have hkb : ∀ y ∈ S ∩ frontier E,y ∈ k '' D2 →
      ∃ C : aes e (S ∩ E) (k '' D2) y true,
        (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ E ↔ 0 ≤ (C.coordinates v).1.2) ∧
        ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier E ↔ (C.coordinates v).1.2 = 0 := by
    intro y hy hyk
    have hyE : y ∈ E := by
      obtain ⟨x,hx,rfl⟩ := hyk
      exact hkR hx
    have hh := hkbc y ⟨hps.symm.subset ⟨hy.1,hyE⟩,hy.2⟩ hyk
    rw [hps] at hh
    exact hh
  have hki' : ∀ y ∈ S ∩ interior E,y ∈ k '' D2 →
      Nonempty (aes e (S ∩ E) (k '' D2) y false) := by
    intro y hy hyk
    simpa only [hps] using hkic y ⟨hps.symm.subset ⟨hy.1,interior_subset hy.2⟩,hy.2⟩ hyk
  rw [kS f hfR,kS k hkR]
  exact hmin k ⟨hk,hki,hkR,aRx,f66,hkb,hki'⟩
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
theorem aaJX
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → Qb X V3} {R O : Set X}
    (hR : Qc R) (he : j3 e R) (hO : IsOpen O)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {T₀ Q₀ D₀ E₀ U₀ S₀ H₀ D₁ E₁ U₁ S₁ Q₁ H₁ : Set P2}
    {c₀ c₁ : P2 → P2} {f₀ f₁ : P2 → X} {τ : C3 → X}
    (hT₀ : c8 P2 T₀ Q₀)
    (aaKe : T₀ = J.space) (afyD : S₀ = J.space) (afyE : H₀ = ∅)
    (hD₀ : c8 P2 D₀ (U₀ ∪ c₀ '' arm 0))
    (hE₀ : c8 P2 E₀ ((E₀ ∩ Q₀) ∪ c₀ '' arm 0))
    (hU₀ : c8 ℝ U₀ {c₀ (0, 0), c₀ (1, 0)})
    (cww : D₀ ∩ Q₀ = U₀) (a5N : D₀ ∪ E₀ = T₀)
    (cLX : D₀ ∩ E₀ = c₀ '' arm 0)
    (hD₁ : c8 P2 D₁ (U₁ ∪ c₁ '' arm 0))
    (egS : D₁ ∩ Q₁ = U₁)
    (a8F : S₁ ⊆ E₁ ∪ D₁) (c4M : E₁ ∩ D₁ = c₁ '' arm 0)
    (hc₀ : fF c₀ source) (hi₀ : InjOn c₀ source)
    (hc₁ : fF c₁ source) (hi₁ : InjOn c₁ source)
    (cSC : MapsTo c₀ source S₀) (cL1 : MapsTo c₁ source S₁)
    (dgD : ∀ p ∈ source, c₀ p ∈ Q₀ ↔ p.1 = 0 ∨ p.1 = 1)
    (e1A : ∀ p ∈ source, c₁ p ∈ Q₁ ↔ p.1 = 0 ∨ p.1 = 1)
    (bRV : c₀ '' aow false ⊆ E₀) (bHG : c₁ '' aow true ⊆ D₁)
    (hS₀ : Qc S₀) (hS₁ : Qc S₁) (hE₁ : Qc E₁)
    (e1B : S₀ ⊆ T₀) (dIn : D₀ ⊆ S₀) (cL2 : D₁ ⊆ S₁)
    (dIo : Disjoint D₀ H₀) (ft3 : Disjoint (c₀ '' source) H₀)
    (dtI : Disjoint D₁ H₁)
    (hf₀ : e5 e f₀ S₀) (hf₁ : e5 e f₁ S₁)
    (bQT : InjOn f₀ S₀) (bK5 : InjOn f₁ S₁)
    (b3l : MapsTo f₀ S₀ R) (b7M : MapsTo f₁ S₁ R)
    (e1x : MapsTo f₀ D₀ O) (e1y : MapsTo f₁ D₁ O)
    (hp₀ : ∀ x ∈ S₀, f₀ x ∈ frontier R ↔ x ∈ Q₀ ∪ H₀)
    (hp₁ : ∀ x ∈ S₁, f₁ x ∈ frontier R ↔ x ∈ Q₁ ∪ H₁)
    (cL3 : ∀ x ∈ D₁, f₁ x ∈ f₀ '' S₀ → x ∈ c₁ '' arm 0)
    (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (hτR : MapsTo τ iG R) (hτO : MapsTo τ iG O)
    (a4U : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (ba4 : ∀ z ∈ iG, τ z ∈ f₀ '' S₀ ↔ z.1.2 = -z.1.1)
    (a5v : ∀ z ∈ iG, τ z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1)
    (cLF : ∀ p ∈ source, f₀ (c₀ p) = τ ((p.2, -p.2), p.1))
    (dtH : ∀ p ∈ source, f₁ (c₁ p) = τ ((p.2, p.2), p.1) )
    {u : P2 → X} (hu : ContinuousOn u T₀)
    (huq : ∀ x ∈ Q₀,u x ∈ frontier R)
    (dgx : u '' T₀ = f₀ '' E₀ ∪ f₁ '' D₁)
    (hne : ¬∃ F : C(T₀,frontier R),∀ x : Q₀,(F ⟨x,hT₀.1 x.property⟩:X) = u x)
    (pieces : κ → Set P2) (hclosed : ∀ i,IsClosed (pieces i))
    (hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (aiE : ⋃ i,pieces i = J.space ∩ f₀ ⁻¹' (f₁ '' S₁))
    (hconn : ∀ i,IsConnected (pieces i)) :
    ∃ k : P2 → X,e5 e k J.space ∧
      IsEmbedding (fun x : J.space => k x) ∧ MapsTo k J.space R ∧
      (∀ x ∈ J.space,k x ∈ frontier R ↔ x ∈ Q₀) ∧
      J.space ∩ k ⁻¹' (f₁ '' S₁) ⊆ J.space ∩ f₀ ⁻¹' (f₁ '' S₁) ∧
      EqOn k f₀ (J.space ∩ k ⁻¹' (f₁ '' S₁)) ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (f₁ '' S₁) : Set P2)) <
        Nat.card (ConnectedComponents (J.space ∩ f₀ ⁻¹' (f₁ '' S₁) : Set P2)) ∧
      (¬∃ F : C(J.space,frontier R),
        ∀ x : Q₀,(F ⟨x,aaKe ▸ hT₀.1 x.property⟩:X) = k x) ∧
      ∃ W : Set X,IsOpen W ∧ (f₁ '' S₁) ∩ (k '' J.space) ⊆ W ∧
        ∀ z ∈ W,z ∈ k '' J.space ↔ z ∈ f₀ '' J.space := by
  subst S₀
  subst T₀
  subst H₀
  let S₀ := J.space
  let T₀ := J.space
  let H₀ : Set P2 := ∅
  obtain ⟨N, C, U, V, hN, hC, hU, hUZ, hNC, hNZ, hNQ, bNh, aLJ,
    hNS, hNH, hcenter, _⟩ := qUA hT₀ hc₀ hi₀ cSC e1B
      dIn dgD hE₀ a5N cLX bRV dIo ft3
  obtain ⟨B, V₁, _, hB, hV₁, hVZ, hBQ, hBD, ft2, aIF, dbd⟩ :=
    qUB hD₁ egS hc₁ hi₁ e1A bHG
  have hUW : U₀ ∩ (c₀ '' arm 0) = {c₀ (0, 0), c₀ (1, 0)} := by
    rw [← cww, inter_assoc,
      inter_eq_right.mpr (inter_subset_right.trans (subset_union_right.trans hD₀.1))]
    exact gSC (by norm_num) dgD
  have mKL (x : P2) (hx : x ∈ N) : f₀ x ∈ frontier R ↔ x ∈ U := by
    rw [hp₀ x (hNS hx)]
    constructor
    · rintro (hQ | hH)
      · exact hNQ.subset ⟨hx, hQ⟩
      · exact (disjoint_left.mp hNH hx hH).elim
    · exact fun h ↦ Or.inl (hNQ.superset h).2
  have mKM (x : P2) (hx : x ∈ B) : f₁ x ∈ frontier R ↔ x ∈ V₁ := by
    rw [hp₁ x (cL2 (hBD hx))]
    constructor
    · rintro (hQ | hH)
      · exact hBQ.subset ⟨hx, hQ⟩
      · exact (disjoint_left.mp dtI (hBD hx) hH).elim
    · exact fun h ↦ Or.inl (hBQ.superset h).2
  have hNO : MapsTo f₀ N O := by
    intro x hx
    rcases bNh.subset hx with hx | ⟨p, hp, rfl⟩
    · exact e1x hx
    · rw [cLF p (bNo false hp)]
      exact hτO (brU true (bNo false hp))
  have hBT : Disjoint (f₁ '' B) (f₀ '' S₀) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ht
    exact disjoint_left.mp dbd hx (cL3 x (hBD hx) ht)
  have acH (t : Icc (0 : ℝ) 1) :
      f₀ (c₀ ((t : ℝ), -1)) = τ ((-1, 1), (t : ℝ)) := by
    simpa using cLF ((t : ℝ), -1) ⟨t.property, by norm_num⟩
  obtain ⟨v,g,hv,hvi,f7l,afyF,aaKf,bJC,hvR,dIl,
    hg,hgi,hgR,hgO,a5W,e1z,eCl,aQQ,H,hH0,hH1,hHR,bDZ,auH⟩ :=
    aaJC hR he hO hc₀ hi₀ hc₁ hi₁
      hD₀ hB hU₀ hV₁ hUW hVZ (qUC cLX bRV)
      cww hNQ dgD bNh hN hU hUZ hS₀ hS₁ hE₁ hNS (hBD.trans cL2) cL1
      a8F c4M aIF ft2 hf₀ hf₁ bQT bK5 b3l b7M hNO
      (fun _ hx => e1y (hBD hx)) mKL mKM hτ hτi hτR hτO a4U
      a5v ba4 hBT acH dtH
  have hCS : C ⊆ J.space := fun x hx => hNC.subset (Or.inr hx)
  have hE₀S : E₀ ⊆ J.space := fun x hx => a5N.subset (Or.inr hx)
  have hWN : c₀ '' arm (-1) ⊆ N := subset_union_right.trans hN.1
  have mKC (x : P2) (hx : x ∈ N) :
      v x ∈ f₀ '' J.space ↔ x ∈ c₀ '' arm (-1) := by
    constructor
    · intro ht
      obtain ⟨y,hy,hyx⟩ := aaKf.subset ⟨⟨x,hx,rfl⟩,ht⟩
      exact (hvi (hWN hy) hx ((f7l hy).trans hyx)) ▸ hy
    · intro hxW
      exact ⟨x,hNS hx,(f7l hxW).symm⟩
  have aaKh (x : P2) (hx : x ∈ N) : v x ∈ frontier R ↔ x ∈ Q₀ :=
    (dIl x hx).trans
      ⟨fun h => (hNQ.superset h).2,fun h => hNQ.subset ⟨hx,h⟩⟩
  obtain ⟨F,hF1,hFR,bDQ,arE,hFi,bhU⟩ :=
    cpf.aaIp cSC hi₀ cL1 hi₁
      hE₀S (hBD.trans cL2) aLJ bRV aIF ft2 hC.isCompact hB.isCompact
      (hf₀.continuousOn.mono hCS) (hf₁.continuousOn.mono (hBD.trans cL2))
      bQT bK5 (fun x hx => b3l (hCS hx)) (fun x hx => b7M (cL2 (hBD hx)))
      hτ.continuousOn hτi hτR a4U a5v ba4 hBT cLF dtH
  let Y := v '' N ∪ f₀ '' (J.space ∩ C)
  let Z := (f₁ '' B ∪ f₀ '' C) ∪ τ '' (cpf.bNn '' aow false)
  have hYZ : Y = Z := by
    dsimp only [Y,Z]
    rw [bJC,inter_eq_right.mpr hCS]
    ext x
    simp only [mem_union]
    tauto
  let L : Y ≃ₜ Z := Homeomorph.setCongr hYZ
  let G : C(↥(Icc (0:ℝ) 1) × ↥Y,X) := F.comp ⟨fun z => (z.1,L z.2),by fun_prop⟩
  have hG1 (z : Y) : G (⟨1,by norm_num⟩,z) = z := hF1 (L z)
  have bpx (z) : G z ∈ frontier R ↔ (z.2:X) ∈ frontier R := bDQ (z.1,L z.2)
  have hGi : Function.Injective (fun z : Y => G (⟨0,by norm_num⟩,z)) := by
    intro z w hzw
    exact L.injective (hFi hzw)
  have a15 : u '' J.space ⊆ Set.range (fun z : Y => G (⟨0,by norm_num⟩,z)) := by
    change u '' J.space ⊆ Set.range ((fun z : Z => F (⟨0,by norm_num⟩,z)) ∘ L)
    rw [range_comp,L.surjective.range_eq,image_univ,bhU,dgx]
  have h00 : ((0,0):P2) ∈ source := by norm_num [source]
  have c1c : c₀ (0,0) ∈ c₀ '' arm 0 := ⟨(0,0),by norm_num [arm],rfl⟩
  have hvalue : f₁ (c₁ (0,0)) = f₀ (c₀ (0,0)) := by
    rw [cLF _ h00,dtH _ h00]
    simp
  have iPb : ((J.space ∩ f₀ ⁻¹' (f₁ '' S₁)) \ C).Nonempty :=
    ⟨c₀ (0,0),⟨cSC h00,⟨c₁ (0,0),cL1 h00,hvalue⟩⟩,(hcenter c1c).2⟩
  obtain ⟨k,hk,hke,hkR,hkC,aRx,gQT,dgC,cIE,acP⟩ :=
    aaJH he.compatible J hJ hT₀ hN hC hNS
      (hNC.symm.subset) hNZ hf₀ bQT b3l
      (fun x hx => by simpa only [union_empty] using hp₀ x hx)
      hv hvi f7l mKC hvR aaKh hg hgi a5W eCl e1z H hH0 hH1 hHR bDZ auH
      hu huq hne G hG1 bpx hGi a15 pieces hclosed hdis aiE hconn iPb
  refine ⟨k,hk,hke,hkR,aRx,gQT.subset.trans inter_subset_left,?_,dgC,cIE,acP⟩
  intro x hx
  have hxc := gQT.subset hx
  exact hkC ⟨hxc.1.1,hxc.2⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.qNA
    {X E α κ : Type*} [TopologicalSpace X] [T2Space X] [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : α → OpenPartialHomeomorph X V3} {R P : Set X}
    (c : aA6 e R κ) (hP : IsCompact P) (heP : j3 e P)
    (hRP : R ⊆ interior P)
    (heB : j3 e (P \ ⋃ i,c.collar i))
    (aCk : frontier (P \ ⋃ i,c.collar i) = frontier P ∪ ⋃ i,c.ports i)
    (Q : κ × Bool → Set X) (t : Finset (κ × Bool))
    (hQ : ∀ i : t, IsCompact (Q i))
    (bQI : ∀ i : t, frontier (Q i) = c.ports i)
    (hball : ∀ i : t, aPk V3 (Q i) (c.ports i))
    (lU : ∀ i : t, Q i ⊆ interior R)
    (bYP : Pairwise fun i j : t => Disjoint (Q i) (Q j))
    (hinner : (R \ ⋃ i : t, interior (Q i)) ⊆ c.carrier)
    (aeG : ∀ i, (c.ports i ∩ (R \ ⋃ j : t,interior (Q j))).Nonempty ↔ i ∈ t)
    (f : X → E) (hf : Continuous f) (hfi : InjOn f (P \ ⋃ i,c.collar i))
    (C : κ × Bool → Set E) (hC : ∀ i, c8 V3 (C i) (f '' c.ports i))
    (dG0 : Pairwise fun i j => Disjoint (C i) (C j))
    (f3Q : ∀ i, (f '' (P \ ⋃ j,c.collar j)) ∩ C i = f '' c.ports i) :
    let A := P \ ⋃ i : t, interior (Q i)
    let W := (f '' (P \ ⋃ i,c.collar i) ∪ ⋃ i,C i) \ f '' frontier P
    let V := (f '' A ∪ ⋃ i : t,C i) \ f '' frontier P
    V ⊆ W ∧ IsOpen ((Subtype.val : W → E) ⁻¹' V) ∧
      ∃ H : interior P ≃ₜ V,
        (∀ x : interior P, (x : X) ∈ A → (H x : E) = f x) ∧
        ∀ x : interior P, (x : X) ∈ R ↔
          (H x : E) ∈ f '' (R \ ⋃ i : t,interior (Q i)) ∪ ⋃ i : t,C i := by
  classical
  let A := P \ ⋃ i : t, interior (Q i)
  let B := P \ ⋃ i,c.collar i
  let Y := f '' A ∪ ⋃ i : t,C i
  let Z := f '' B ∪ ⋃ i,C i
  let W := Z \ f '' frontier P
  let V := Y \ f '' frontier P
  obtain ⟨hAc,heA,hAf,cW,hAB,hclopen,hrest,hAR⟩ :=
    c.aaCq hP heP hRP heB aCk Q t hQ bQI hball lU bYP hinner
  have f6W (i : t) : A ∩ Q i = c.ports i := by
    rw [←bQI i,(hQ i).isClosed.frontier_eq]
    apply Subset.antisymm
    · rintro x ⟨hxA,hxQ⟩
      exact ⟨hxQ,fun hx => hxA.2 (mem_iUnion.mpr ⟨i,hx⟩)⟩
    · rintro x ⟨hxQ,aga⟩
      refine ⟨⟨interior_subset (hRP (interior_subset (lU i hxQ))),?_⟩,hxQ⟩
      intro hx
      obtain ⟨j,hxj⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact aga (hij.symm ▸ hxj)
      · exact disjoint_left.mp (bYP hij) hxQ (interior_subset hxj)
  have hcover : A ∪ ⋃ i : t,Q i = P := by
    apply Subset.antisymm
    · exact union_subset sdiff_subset
        (iUnion_subset fun i => (lU i).trans (interior_subset.trans (hRP.trans interior_subset)))
    · intro x hx
      by_cases hh : x ∈ ⋃ i : t,Q i
      · exact Or.inr hh
      · exact Or.inl ⟨hx,fun hi => hh (iUnion_mono (fun _ => interior_subset) hi)⟩
  have hSP (i : κ × Bool) : c.ports i ⊆ B := by
    intro x hx
    have hc := c.f51 i hx
    exact ⟨interior_subset (hRP hc.1),hc.2⟩
  have bOz (i : κ × Bool) (hi : i ∈ t) : c.ports i ⊆ A :=
    (f6W ⟨i,hi⟩).symm.subset.trans inter_subset_left
  have aaCr (i : κ × Bool) (hi : i ∉ t) : Disjoint (c.ports i) A := by
    apply disjoint_left.mpr
    intro x hxS hxA
    exact hi ((aeG i).mp ⟨x,hxS,⟨(c.f51 i hxS).1,hxA.2⟩⟩)
  have aaCs : IsClosed (f '' B \ f '' A) := by
    have heq := hfi.image_sdiff_subset hAB
    exact heq ▸ (hrest.image hf).isClosed
  have aaCt : IsClopen ((Subtype.val : Z → E) ⁻¹' Y) :=
    aaBI (hAc.image hf).isClosed aaCs (image_mono hAB)
      C (fun i => f '' c.ports i) hC dG0 f3Q t
      (fun i hi => image_mono (bOz i hi)) (by
        intro i hi
        apply disjoint_left.mpr
        rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
        have hxy := hfi (hSP i hx) (hAB hy) (hxz.trans hyz.symm)
        exact disjoint_left.mp (aaCr i hi) hx (hxy.symm ▸ hy))
  have hYW : Y ⊆ Z := union_subset_union (image_mono hAB)
    (iUnion_subset fun i => subset_iUnion C (i : κ × Bool))
  have hVW : V ⊆ W := sdiff_subset_sdiff_left hYW
  have hVopen : IsOpen ((Subtype.val : W → E) ⁻¹' V) := by
    have h := aaCt.isOpen.preimage (continuous_inclusion (show W ⊆ Z from sdiff_subset))
    convert h using 1
    ext x
    exact and_iff_left x.property.2
  obtain ⟨G,hG,_,hGQ⟩ := aaBA hAc hAB
    (fun i : t => Q i) (fun i : t => c.ports i) hball bYP f6W hcover f hf hfi
    (fun i : t => C i) (fun i => hC i)
    (fun i j hij => dG0 (Subtype.val_injective.ne hij)) (fun i => f3Q i)
  obtain ⟨_,H,_,hH,hHR⟩ := aaCg
    (show A ⊆ P from sdiff_subset) cW (fun i : t => Q i) (fun i : t => C i)
    hcover (fun i => (lU i).trans interior_subset) f G hG hGQ
  refine ⟨hVW,hVopen,H,hH,?_⟩
  change A ∩ R = R \ ⋃ i : t,interior (Q i) at hAR
  simpa only [hAR] using hHR
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaqH
    {ι κ α β E : Type*} [Fintype ι] [Fintype κ] [Finite β]
    [Qh E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qb (lY ι κ L) V3}
    {f : lY ι κ L → E} {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 2)
    (c : aA6 e (p7 ι κ L) β)
    (hno : ank e f c.carrier)
    (K : SimplicialComplex ℝ E) (g : E → lY ι κ L)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ p7 ι κ L, f x ∈ K.space ∧ g (f x) = x) :
    ∃ d : aA6 e (p7 ι κ L) β,
      ank e f d.carrier ∧
      ∀ i, Disjoint (d.spheres i) D := by
  classical
  obtain ⟨p,t,ht,hp,hpi,hpD,kZ,_,S,sS,hdis,hSR,hfree,
      O,W,B,sB,hO,blM,hopen,hcenter,hSC,e0v,e0w,e0k,avM,hBsub,cW⟩ :=
    b.aaBV he hdim hi c.collar c.spheres c.dHG
      c.product rfl c.dfT c.b2Y c.dXo c.cwh c.dXn
      c.dfU c.dXp c.dsZ c.ports c.bDP
      c.cU3 c.ciG c.cLv hno K g hf hg hgi hreal
  have hR := bDR ι κ L
  obtain ⟨d,hdS,_,_,mEj⟩ := aalG
    O S sS hdis W rfl e0v e0w (fun i => (hO i).1) (fun i => (hO i).2)
    blM hopen hcenter hSC B sB avM hBsub cW e0k hR he hSR
    K g hg hgi hreal isOpen_univ (fun _ => subset_univ _)
  obtain ⟨F,hF,_,hFR,_,hFD⟩ := aaC2
    hR he b.a0c p hp hpi hpD kZ t
      (by constructor <;> linarith [ht.1,ht.2])
      (isCompact_iUnion fun i => (sS i).isCompact) (iUnion_subset hSR) hfree
  refine ⟨d.image F hFR hF,
    d.aamk mEj F hFR hF K g hf hg hgi hreal,?_⟩
  intro i
  change Disjoint (F '' d.spheres i) D
  rw [congrFun hdS i]
  exact hFD.mono_left (image_mono (subset_iUnion S i))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
def dtS {E : Type*} [Qa E] (A : Set E) :
    (A ×ˢ I : Set (E × ℝ)) ≃ₜ (A ×ˢ I : Set (E × ℝ)) :=
  (Homeomorph.Set.prod A I).trans
    (((Homeomorph.refl A).prodCongr unitInterval.symmHomeomorph).trans
      (Homeomorph.Set.prod A I).symm)
theorem mNd {E : Type*} [Qa E] (A : Set E)
    (x : (A ×ˢ I : Set (E × ℝ))) :
    (dtS A x : E × ℝ) = ((x : E × ℝ).1,1-(x : E × ℝ).2) := rfl
theorem aaVo {E : Type*} [Qa E] (A : Set E) :
    Function.Involutive (dtS A) := by
  intro x
  apply Subtype.ext
  ext
  · rfl
  · change 1-(1-(x : E × ℝ).2) = (x : E × ℝ).2
    ring
def beA {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) : B ≃ₜ B :=
  H.symm.trans ((dtS A).trans H)
theorem mNe {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) : Function.Involutive (beA H) := by
  intro x
  simp only [beA,Homeomorph.trans_apply,H.symm_apply_apply,
    aaVo A (H.symm x),H.apply_symm_apply]
theorem qYD
    {E V : Type*} [Qh E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Qh V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A r B : Set E} (hA : c8 V A r)
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (hH : H.f8) :
    (beA H).f8 := by
  obtain ⟨K,_,hK,hKs,_,_⟩ := hA.aN8
  have hprod : (dtS A).f8 :=
    (Homeomorph.cD4 rfl K hK hKs).prod (mMY true)
  exact hH.symm.trans (hprod.trans hH)
theorem kgq
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) :
    beA H x = x ↔ (H.symm x : E × ℝ).2 = 1/2 := by
  rw [←H.symm.injective.eq_iff]
  change H.symm (H (dtS A (H.symm x))) = H.symm x ↔ _
  rw [H.symm_apply_apply,Subtype.ext_iff,mNd,Prod.mk.injEq]
  simp only [true_and]
  constructor <;> intro h <;> linarith
theorem kgs
    {E : Type*} [Qa E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (u t : I) :
    (beA H ⟨G ⟨(u,t),u.property,t.property⟩,hMB (G _).property⟩ : E) =
      G ⟨(u,unitInterval.symm t),u.property,(unitInterval.symm t).property⟩ := by
  have h0 := dYv H G hMB flip oA u t
  have h1 := dYv H G hMB flip oA u (unitInterval.symm t)
  apply congrArg (fun x : B => (x : E)) (a₂ :=
    ⟨G ⟨(u,unitInterval.symm t),u.property,(unitInterval.symm t).property⟩,hMB (G _).property⟩)
  apply H.symm.injective
  apply Subtype.ext
  change (H.symm (H (dtS A (H.symm _))) : E × ℝ) = _
  rw [H.symm_apply_apply,mNd,h0,h1]
  apply Prod.ext
  · rfl
  · cases flip <;> rfl
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab7m
    (phi : C(H0, H0)) {R S : Set X0} {cut alpha beta : ℝ}
    (ha : cut < alpha) (hab : alpha < beta) (hb : beta < cut + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (cW : frontier R ⊆ rG phi ⁻¹' {(alpha : C0), (beta : C0)})
    (hSR : S ⊆ R) (H : Ann ≃ₜ S)
    (lW : ∀ z : Ann,
      depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
        (H z : X0) ∈ frontier R) :
    ∃ (f : C(Ann, unitInterval × C0)) (label : Bool → Bool),
      (∀ z : Ann, (f z).2 = (Q0 (q5 phi (H z))).1.1) ∧
      (∀ z : Ann, (((beta - alpha) * ((f z).1 : ℝ) + alpha : ℝ) : C0) =
        rG phi (H z)) ∧
      ∀ side : Bool, ∀ z : Circle,
        f (dO.ab3 side z) =
          (if label side then 1 else 0,
            (Q0 (q5 phi (H (dO.ab3 side z)))).1.1) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let J := AddCircle.openPartialHomeomorphCoe p cut
  let normal : C(Ann, C0) := ⟨fun z => rG phi (H z),
    (rG phi).continuous.comp (continuous_subtype_val.comp H.continuous)⟩
  have hn (z : Ann) : normal z ∈ AddCircle.nV p alpha beta := hR (hSR (H z).property)
  have hsource (u : ℝ) (hu : u ∈ Icc alpha beta) : u ∈ J.source :=
    ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have htarget (z : Ann) : normal z ∈ J.target := by
    obtain ⟨u, hu, huf⟩ := hn z
    rw [← huf]
    exact J.map_source (hsource u hu)
  let lift : C(Ann, ℝ) := ⟨fun z => J.symm (normal z),
    J.continuousOn_symm.comp_continuous normal.continuous htarget⟩
  have hlift (z : Ann) : lift z ∈ Icc alpha beta ∧ (lift z : C0) = normal z := by
    obtain ⟨u, hu, huf⟩ := hn z
    have heq : lift z = u := by
      change J.symm (normal z) = u
      rw [← huf]
      exact J.left_inv (hsource u hu)
    rw [heq]
    exact ⟨hu, huf⟩
  let interval : C(Ann, Icc alpha beta) := ⟨fun z => ⟨lift z, (hlift z).1⟩,
    lift.continuous.subtype_mk _⟩
  let f : C(Ann, unitInterval × C0) :=
    ⟨fun z => (iccHomeoI alpha beta hab (interval z),
      (Q0 (q5 phi (H z))).1.1), by fun_prop⟩
  obtain ⟨label, agN⟩ := ab69 phi cW H lW
  refine ⟨f, label, fun _ => rfl, ?_, ?_⟩
  · intro z
    have hinv := iccHomeoI_symm_apply_coe alpha beta hab ((f z).1)
    have heq : (beta - alpha) * ((f z).1 : ℝ) + alpha = lift z := by
      rw [← hinv]
      change ((iccHomeoI alpha beta hab).symm
        ((iccHomeoI alpha beta hab) (interval z)) : ℝ) = lift z
      rw [Homeomorph.symm_apply_apply]
      rfl
    rw [heq]
    exact (hlift z).2
  · intro side z
    apply Prod.ext
    · apply Subtype.ext
      have hvalue : lift (dO.ab3 side z) = if label side then beta else alpha := by
        change J.symm (normal (dO.ab3 side z)) = _
        rw [show normal (dO.ab3 side z) =
          if label side then (beta : C0) else (alpha : C0) from agN side z]
        cases h : label side
        · exact J.left_inv (hsource alpha ⟨le_rfl, hab.le⟩)
        · exact J.left_inv (hsource beta ⟨hab.le, le_rfl⟩)
      change ((iccHomeoI alpha beta hab) (interval (dO.ab3 side z)) : ℝ) = _
      rw [iccHomeoI_apply_coe]
      change (lift (dO.ab3 side z) - alpha) / (beta - alpha) = _
      rw [hvalue]
      cases label side <;> simp [ne_of_gt (sub_pos.mpr hab)]
    · rfl
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
noncomputable def nbe : E3 ≃ᴬ[ℝ] V3 :=
  (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
    E3 ≃L[ℝ] V3).toContinuousAffineEquiv
noncomputable def na3 : Unit → Qb E3 V3 :=
  fun _ => nbe.toHomeomorph.transOpenPartialHomeomorph
    (Homeomorph.refl V3).toOpenPartialHomeomorph
theorem rsw {u v a b alpha beta : ℝ}
    (huv : u < v) (hab : a < b) (aal : alpha < beta) :
    j3 na3 ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) := by
  classical
  let S : Set E3 := (Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta
  let c := nbe
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ :=
    ((aa2 huv).prod (aa2 hab)).prod
      (aa2 aal)
  have hcK : K.n9 c := K.wY c.toContinuousAffineMap
  let J := hcK.afc c.injective.injOn
  have hJ : J.faces.Finite := hcK.apx _ hK
  have hJS : J.space = c '' S := by rw [hcK.akX, hKS]
  have hcompact : Qc (c '' S) :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image c.continuous
  have hcv : Convex ℝ (c '' S) :=
    (((convex_Icc u v).prod (convex_Icc a b)).prod (convex_Icc alpha beta)).affine_image
      c.toAffineEquiv.toAffineMap
  have hmid : (((u + v) / 2, (a + b) / 2), (alpha + beta) / 2) ∈ interior S := by
    simp only [S, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo]
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨by linarith, by linarith⟩⟩
  have hne : (interior (c '' S)).Nonempty := by
    change (interior (c.toHomeomorph '' S)).Nonempty
    rw [← c.toHomeomorph.image_interior]
    exact ⟨_, mem_image_of_mem c hmid⟩
  have hp : ((u, a), alpha) ∈ frontier S := by
    exact (naX
      (show ((u, a), alpha) ∈ S from
        ⟨⟨⟨le_rfl, huv.le⟩, ⟨le_rfl, hab.le⟩⟩, ⟨le_rfl, aal.le⟩⟩)).mpr
      (Or.inl (Or.inl rfl))
  have hq : ((v, a), alpha) ∈ frontier S := by
    exact (naX
      (show ((v, a), alpha) ∈ S from
        ⟨⟨⟨huv.le, le_rfl⟩, ⟨le_rfl, hab.le⟩⟩, ⟨le_rfl, aal.le⟩⟩)).mpr
      (Or.inl (Or.inr rfl))
  have cW {x : E3} (hx : x ∈ frontier S) : c x ∈ frontier (c '' S) := by
    change c.toHomeomorph x ∈ frontier (c.toHomeomorph '' S)
    rw [← c.toHomeomorph.image_frontier]
    exact mem_image_of_mem c hx
  have hdomain := J.iPk hJ hcompact hcv hne hJS
    (cW hp) (cW hq) (by
      intro h
      exact huv.ne (congrArg (fun z : E3 => z.1.1) (c.injective h)))
  have hpull := hdomain.df5 c.toHomeomorph
  have heq : c.toHomeomorph ⁻¹' (c '' S) = S := c.injective.preimage_image S
  rw [heq] at hpull
  exact hpull
theorem naW
    {E : Type*} [Qh E] [NormedSpace ℝ E]
    {S : Set E} {f : E → E3} (hf : fF f S) :
    e5 na3 f S := by
  obtain ⟨K, hK, hKS, hc⟩ := hf.postcomp nbe.toContinuousAffineMap
  refine ⟨hf.continuousOn, ?_⟩
  intro x
  refine ⟨(), K, univ, hK, hKS.subset, isOpen_univ, trivial, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact hKS.symm.subset z.property
  · intro z hz
    trivial
  · exact ⟨K, hK, rfl, hc⟩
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
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rsu
    {κ : Type*} {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite) :
    e5 d (fun z : (ℝ × ℝ) × ℝ =>
      (Q0).symm ((((z.1.1 : C0), (z.1.2 : C0))), (z.2 : C0))) K.space := by
  let i0j := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let v : ((ℝ × ℝ) × ℝ) →L[ℝ] V3 := ContinuousLinearMap.pi
    ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp i0j,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp i0j,
      ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ]
  let a : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((Fin 0 ⊕ Fin 3) → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 0) (Fin 3)
      (fun _ => ℝ)).symm.toContinuousAffineEquiv.toContinuousAffineMap.comp
        ((0 : ((ℝ × ℝ) × ℝ) →L[ℝ] (Fin 0 → ℝ)).prod v).toContinuousAffineMap
  apply (hd.cxg
    (show fF a K.space from ⟨K, hK, rfl, K.wY a⟩)).congr
  intro z hz
  apply (Q0).injective
  rw [(Q0).apply_symm_apply]
  rfl
theorem kqd
    {u v a b alpha beta : ℝ}
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p) :
    InjOn (fun z : (ℝ × ℝ) × ℝ =>
      (Q0).symm ((((z.1.1 : C0), (z.1.2 : C0))), (z.2 : C0)))
      ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) := by
  intro x hx y hy hxy
  have h := (Q0).symm.injective hxy
  have hcoe {l r s t : ℝ} (o8 : r < l + p) (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
      (heq : (s : C0) = (t : C0)) : s = t :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hs.1, hs.2.trans_lt o8⟩
      ⟨ht.1, ht.2.trans_lt o8⟩).mp heq
  exact Prod.ext (Prod.ext (hcoe apq hx.1.1 hy.1.1 (congrArg (fun z => z.1.1) h))
    (hcoe kJ hx.1.2 hy.1.2 (congrArg (fun z => z.1.2) h)))
    (hcoe fO hx.2 hy.2 (congrArg Prod.snd h))
theorem aa8.rsl
    {E ι κ : Type*} [Qh E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X0 V3} {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (j : E → X0) (hj : e5 e j K.space)
    {u v a b alpha beta : ℝ} (huv : u < v) (hab : a < b) (aal : alpha < beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (lift : E → (ℝ × ℝ) × ℝ) (hcont : ContinuousOn lift K.space)
    (agg : MapsTo lift K.space ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta))
    (hvalue : ∀ z ∈ K.space, Q0 (q5 phi (j z)) =
      ((((lift z).1.1 : C0), ((lift z).1.2 : C0)), ((lift z).2 : C0))) :
    fF lift K.space := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, ab5V, _⟩, _⟩, _⟩ :=
    ((aa2 huv).prod (aa2 hab)).prod
      (aa2 aal)
  have aAx := rsu hd B hB
  rw [ab5V] at aAx
  apply aAx.a4T jw.ciT.compatible
    (kqd apq kJ fO) K hK hcont agg
  apply (jw.cWY K hK hj).congr
  intro z hz
  dsimp only [Function.comp_apply]
  apply (Q0).injective
  rw [(Q0).apply_symm_apply]
  exact hvalue z hz
theorem rsv
    {ι κ : Type*} {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {N : Set X0} (he : j3 e N) (hN : Qc N) (hne : N.Nonempty)
    {u v a b alpha beta : ℝ} (huv : u < v) (hab : a < b) (aal : alpha < beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (aCm : C(frontier N, frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)))
    (hvalue : ∀ x : frontier N, Q0 (q5 phi x) =
      (((((aCm x : (ℝ × ℝ) × ℝ).1.1) : C0),
        (((aCm x : (ℝ × ℝ) × ℝ).1.2) : C0)),
        (((aCm x : (ℝ × ℝ) × ℝ).2) : C0))) :
    ∃ (s : Finset N) (A : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : A.space ≃ₜ frontier N) (j : (s → ℝ × V3) → X0)
      (lift : (s → ℝ × V3) → (ℝ × ℝ) × ℝ),
      A.faces.Finite ∧ e5 e j A.space ∧
      (∀ z : A.space, j z = (HB z : X0)) ∧
      fF lift A.space ∧
      ∀ z : A.space, lift z = (aCm (HB z) : (ℝ × ℝ) × ℝ) := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨s, F, K, A, H, inverse, HB, _, _, hK, hAK, hA, _, _, _, _, _, _,
    yQ, hHB, _, _, _⟩ := he.eiY hN hne
  let j : (s → ℝ × V3) → X0 := fun z => inverse z
  have hj : e5 e j A.space :=
    yQ.restrict_finite A hA (SimplicialComplex.zV hAK)
  let lift (z : s → ℝ × V3) : (ℝ × ℝ) × ℝ :=
    if hz : z ∈ A.space then aCm (HB ⟨z, hz⟩) else 0
  have hlift (z : A.space) : lift z = (aCm (HB z) : (ℝ × ℝ) × ℝ) := by
    simp only [lift, dif_pos z.property]
  have hcont : ContinuousOn lift A.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (aCm.continuous.comp HB.continuous)).congr
      (fun z => (hlift z).symm)
  have agg : MapsTo lift A.space ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) := by
    intro z hz
    rw [hlift ⟨z, hz⟩]
    exact ((isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc).frontier_subset
      (aCm (HB ⟨z, hz⟩)).property
  refine ⟨s, A, HB, j, lift, hA, hj, fun z => (hHB z).symm, ?_, hlift⟩
  apply jw.rsl hd A hA j hj huv hab aal
    apq kJ fO lift hcont agg
  intro z hz
  rw [hlift ⟨z, hz⟩, show j z = (HB ⟨z, hz⟩ : X0) from (hHB ⟨z, hz⟩).symm]
  exact hvalue (HB ⟨z, hz⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
theorem rod
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (a b : ℝ)
    (E : ↥(frontier (wQ phi a b)) ≃ₜ
      ↥(frontier (wQ (ContinuousMap.id H) a b)))
    (G : (phi.comp (b77 phi a b)).HomotopyRel
      ((b77 (ContinuousMap.id H) a b).comp ⟨E, E.continuous⟩)
      {x | (x : X) ∈ frontier R}) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(frontier (wQ phi a b), X)).Homotopic
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(frontier (wQ (ContinuousMap.id H) a b), X)).comp ⟨E, E.continuous⟩) := by
  let j : C(H, X) := ⟨fun x => ((aoO (Fin 1) (Fin 2) L).symm x : X),
    by fun_prop⟩
  have hstart : (b77 phi a b).Homotopic
      (phi.comp (b77 phi a b)) :=
    (show (ContinuousMap.id H).Homotopic phi from ⟨F.toHomotopy⟩).comp
      (.refl (b77 phi a b))
  have hh := (ContinuousMap.Homotopic.refl j).comp (hstart.trans ⟨G.toHomotopy⟩)
  have hleft : j.comp (b77 phi a b) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(frontier (wQ phi a b), X)) := by
    apply ContinuousMap.ext
    intro x
    exact congrArg Subtype.val ((aoO (Fin 1) (Fin 2) L).symm_apply_apply _)
  have hright : j.comp ((b77 (ContinuousMap.id H) a b).comp
      ⟨E, E.continuous⟩) =
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(frontier (wQ (ContinuousMap.id H) a b), X)).comp ⟨E, E.continuous⟩ := by
    apply ContinuousMap.ext
    intro x
    exact congrArg Subtype.val ((aoO (Fin 1) (Fin 2) L).symm_apply_apply _)
  rwa [hleft, hright] at hh
theorem abWA
    {α : Type*} (e : α → Qb X V3)
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : j3 e (wQ phi a b))
    (hinj : ∀ x : wQ phi a b, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(wQ phi a b, X)) x))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (A : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 phi theta)
    (hA : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)), ∀ side z,
      (A theta lX (dO.ab3 side z) : X) =
        (aU9 phi theta F (aQb side)
          (beK side)
          (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
            (by norm_num) (by norm_num) z) : X))
    (hhom : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)),
      Nonempty ((dvl phi theta (A theta lX)).HomotopyRel
        (dvl (ContinuousMap.id H) theta (bw2 theta))
        dO.bpH)) :
    ∃ E : ↥(frontier (wQ phi a b)) ≃ₜ
        ↥(frontier (wQ (ContinuousMap.id H) a b)),
      (∀ x : frontier (wQ phi a b), (x : X) ∈ frontier R → (E x : X) = x) ∧
      (∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C))
        (x : v7 phi theta),
        (E ⟨x, cW.symm ▸ Or.inr (by
          rcases lX with rfl | rfl
          · exact Or.inl x.property
          · exact Or.inr x.property)⟩ : X) =
          bw2 theta ((A theta lX).symm x)) ∧
      Nonempty ((phi.comp (b77 phi a b)).HomotopyRel
        ((b77 (ContinuousMap.id H) a b).comp ⟨E, E.continuous⟩)
        {x | (x : X) ∈ frontier R}) ∧
      ∃ (retract : C(frontier (wQ (ContinuousMap.id H) a b), Q))
        (j : V2 → X) (rim : C(Q, frontier (wQ phi a b))),
        e5 e j D ∧ Topology.IsEmbedding (fun x : D => j x) ∧
        MapsTo j D (wQ phi a b) ∧
        (∀ x : Q, j x = (rim x : X)) ∧
        (∀ x : D, j x ∈ frontier (wQ phi a b) ↔ (x : V2) ∈ Q) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((dO.acZ.map rim.continuous).map
            (retract.comp ⟨E, E.continuous⟩).continuous)) ≠ 1 := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  obtain ⟨E, cJT, gXM, ⟨G⟩⟩ := abWH
    phi F ha hab hb cW A hA hhom
  have tO : b < a + p := by linarith
  obtain ⟨ejq, iZJ, retract, fq, hleft, _⟩ :=
    abWG a b hab tO
  obtain ⟨j, rim, hj, hi, hmap, hbd, kZ, aze⟩ :=
    abWI e hN hinj E
      (rod phi F a b E G)
      ejq iZJ fq retract hleft
  exact ⟨E, cJT, gXM, ⟨G⟩, retract, j, rim, hj, hi, hmap, hbd, kZ, aze⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acwM
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R O : Set X}
    (hR : Qc R) (he : j3 e R) (hO : IsOpen O)
    {T₀ Q₀ D₀ E₀ U₀ S₀ H₀ D₁ E₁ U₁ S₁ Q₁ H₁ : Set P2}
    {c₀ c₁ : P2 → P2} {f₀ f₁ : P2 → X} {τ : C3 → X}
    (hT₀ : c8 P2 T₀ Q₀)
    (hD₀ : c8 P2 D₀ (U₀ ∪ c₀ '' arm 0))
    (hE₀ : c8 P2 E₀ ((E₀ ∩ Q₀) ∪ c₀ '' arm 0))
    (hU₀ : c8 ℝ U₀ {c₀ (0, 0), c₀ (1, 0)})
    (cww : D₀ ∩ Q₀ = U₀) (a5N : D₀ ∪ E₀ = T₀)
    (cLX : D₀ ∩ E₀ = c₀ '' arm 0)
    (hD₁ : c8 P2 D₁ (U₁ ∪ c₁ '' arm 0))
    (egS : D₁ ∩ Q₁ = U₁)
    (a8F : S₁ ⊆ E₁ ∪ D₁) (c4M : E₁ ∩ D₁ = c₁ '' arm 0)
    (hc₀ : fF c₀ source) (hi₀ : InjOn c₀ source)
    (hc₁ : fF c₁ source) (hi₁ : InjOn c₁ source)
    (cSC : MapsTo c₀ source S₀) (cL1 : MapsTo c₁ source S₁)
    (dgD : ∀ p ∈ source, c₀ p ∈ Q₀ ↔ p.1 = 0 ∨ p.1 = 1)
    (e1A : ∀ p ∈ source, c₁ p ∈ Q₁ ↔ p.1 = 0 ∨ p.1 = 1)
    (bRV : c₀ '' aow false ⊆ E₀) (bHG : c₁ '' aow true ⊆ D₁)
    (hS₀ : Qc S₀) (hS₁ : Qc S₁) (hE₁ : Qc E₁)
    (e1B : S₀ ⊆ T₀) (dIn : D₀ ⊆ S₀) (cL2 : D₁ ⊆ S₁)
    (dIo : Disjoint D₀ H₀) (ft3 : Disjoint (c₀ '' source) H₀)
    (dtI : Disjoint D₁ H₁)
    (hf₀ : e5 e f₀ S₀) (hf₁ : e5 e f₁ S₁)
    (bQT : InjOn f₀ S₀) (bK5 : InjOn f₁ S₁)
    (b3l : MapsTo f₀ S₀ R) (b7M : MapsTo f₁ S₁ R)
    (e1x : MapsTo f₀ D₀ O) (e1y : MapsTo f₁ D₁ O)
    (hp₀ : ∀ x ∈ S₀, f₀ x ∈ frontier R ↔ x ∈ Q₀ ∪ H₀)
    (hp₁ : ∀ x ∈ S₁, f₁ x ∈ frontier R ↔ x ∈ Q₁ ∪ H₁)
    (cL3 : ∀ x ∈ D₁, f₁ x ∈ f₀ '' S₀ → x ∈ c₁ '' arm 0)
    (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (hτR : MapsTo τ iG R) (hτO : MapsTo τ iG O)
    (a4U : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (ba4 : ∀ z ∈ iG, τ z ∈ f₀ '' S₀ ↔ z.1.2 = -z.1.1)
    (a5v : ∀ z ∈ iG, τ z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1)
    (cLF : ∀ p ∈ source, f₀ (c₀ p) = τ ((p.2, -p.2), p.1))
    (dtH : ∀ p ∈ source, f₁ (c₁ p) = τ ((p.2, p.2), p.1)) :
    ∃ (N C U V : Set P2) (g : P2 → X),
      c8 P2 N (U ∪ c₀ '' arm (-1)) ∧
      c8 P2 C ((c₀ '' arm (-1)) ∪ V) ∧
      N ⊆ S₀ ∧ S₀ ⊆ N ∪ C ∧ N ∩ C = c₀ '' arm (-1) ∧
      Disjoint N H₀ ∧ c₀ '' arm 0 ⊆ N \ C ∧
      e5 e g N ∧ InjOn g N ∧ MapsTo g N R ∧ MapsTo g N O ∧
      EqOn g f₀ (c₀ '' arm (-1)) ∧ Disjoint (g '' N) (f₁ '' S₁) ∧
      (∀ x ∈ N, g x ∈ f₀ '' S₀ ↔ x ∈ c₀ '' arm (-1)) ∧
      ∀ x ∈ N, g x ∈ frontier R ↔ x ∈ Q₀ := by
  obtain ⟨N, C, U, V, hN, hC, hU, hUZ, hNC, hNZ, hNQ, bNh, _,
    hNS, hNH, hcenter, _⟩ := qUA hT₀ hc₀ hi₀ cSC e1B
      dIn dgD hE₀ a5N cLX bRV dIo ft3
  obtain ⟨B, V₁, _, hB, hV₁, hVZ, hBQ, hBD, ft2, aIF, dbd⟩ :=
    qUB hD₁ egS hc₁ hi₁ e1A bHG
  have hUW : U₀ ∩ (c₀ '' arm 0) = {c₀ (0, 0), c₀ (1, 0)} := by
    rw [← cww, inter_assoc,
      inter_eq_right.mpr (inter_subset_right.trans (subset_union_right.trans hD₀.1))]
    exact gSC (by norm_num) dgD
  have mKL (x : P2) (hx : x ∈ N) : f₀ x ∈ frontier R ↔ x ∈ U := by
    rw [hp₀ x (hNS hx)]
    constructor
    · rintro (hQ | hH)
      · exact hNQ.subset ⟨hx, hQ⟩
      · exact (disjoint_left.mp hNH hx hH).elim
    · exact fun h ↦ Or.inl (hNQ.superset h).2
  have mKM (x : P2) (hx : x ∈ B) : f₁ x ∈ frontier R ↔ x ∈ V₁ := by
    rw [hp₁ x (cL2 (hBD hx))]
    constructor
    · rintro (hQ | hH)
      · exact hBQ.subset ⟨hx, hQ⟩
      · exact (disjoint_left.mp dtI (hBD hx) hH).elim
    · exact fun h ↦ Or.inl (hBQ.superset h).2
  have hNO : MapsTo f₀ N O := by
    intro x hx
    rcases bNh.subset hx with hx | ⟨p, hp, rfl⟩
    · exact e1x hx
    · rw [cLF p (bNo false hp)]
      exact hτO (brU true (bNo false hp))
  have hBT : Disjoint (f₁ '' B) (f₀ '' S₀) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ht
    exact disjoint_left.mp dbd hx (cL3 x (hBD hx) ht)
  have acH (t : Icc (0 : ℝ) 1) :
      f₀ (c₀ ((t : ℝ), -1)) = τ ((-1, 1), (t : ℝ)) := by
    simpa using cLF ((t : ℝ), -1) ⟨t.property, by norm_num⟩
  obtain ⟨g, hg, hgi, hgR, hgO, a5W, e1z, eCl, aQQ⟩ :=
    acwN hR he hO hc₀ hi₀ hc₁ hi₁
      hD₀ hB hU₀ hV₁ hUW hVZ (qUC cLX bRV)
      cww hNQ dgD bNh hN hU hUZ hS₀ hS₁ hE₁ hNS (hBD.trans cL2) cL1
      a8F c4M aIF ft2 hf₀ hf₁ bQT bK5 b3l b7M hNO
      (fun _ hx ↦ e1y (hBD hx)) mKL mKM hτ hτi hτR hτO a4U
      a5v ba4 hBT acH dtH
  refine ⟨N, C, U, V, g, hN, hC, hNS, e1B.trans hNC.symm.subset, hNZ,
    hNH, hcenter, hg, hgi, hgR, hgO, a5W, e1z, eCl, ?_⟩
  intro x hx
  exact (aQQ x hx).trans
    ⟨fun h ↦ (hNQ.superset h).2, fun h ↦ hNQ.subset ⟨hx, h⟩⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aht aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aclY
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X} {j₀ j₁ : V2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R) (hconn : IsPreconnected R)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (P₀ : uY e (R \ U.map '' akT r) j₀)
    (P₁ : uY e P₀.vY j₁)
    (hdis : Disjoint P₀.wR P₁.wR)
    (aEU : IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹' P₀.acw))
    (bkR : IsOpen ((Subtype.val : P₀.vY → X) ⁻¹' P₁.acw))
    (kpz : j3 e P₁.vY) {x : X} (hx : x ∈ P₁.vY)
    (ahi : U.map '' arn r \ (P₀.acw ∪ P₁.acw) ⊆
      connectedComponentIn P₁.vY x)
    (j6 : P₀.agy ∪ P₁.agy ⊆ connectedComponentIn P₁.vY x) :
    connectedComponentIn P₁.vY x = P₁.vY := by
  have hQ := aht.af0.dKq U hR he hr hr1
  obtain ⟨hc₀,_,hf₀,hi₀,hu₀,_⟩ := P₀.a9y hQ aEU
  obtain ⟨hc₁,_,hf₁,hi₁,hu₁,_⟩ := P₁.a9y hc₀ bkR
  obtain ⟨_,_,ajU,aa9,hcover⟩ :=
    aht.af0.ndW U hR he hr hr1
      P₀ P₁ hdis hf₀ hf₁ hi₀ hu₀ hi₁ hu₁
  have aclZ : IsClosed (U.map '' aS6 r) :=
    ((i19 r).image_of_continuousOn
      (U.pl.continuousOn.mono (bHl hr1))).isClosed
  have cKW : IsClosed P₀.wR :=
    (P₀.brI (by norm_num : (1/2 : ℝ) ≤ 1)).isClosed
  have ezS : IsClosed P₁.wR :=
    (P₁.brI (by norm_num : (1/2 : ℝ) ≤ 1)).isClosed
  apply acl0 hconn
    (aclZ.union (cKW.union ezS)) hc₁ kpz hx hcover
  rw [union_inter_distrib_right,ajU,aa9,
    ← e5n.eEM,← e5n.eEM]
  exact union_subset ahi j6
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Q₀" => frontier br9
local notation "Q₁" => frontier bw7
structure dKp {X : Type*} [Qa X]
    (c : P2 → P2) (f : P2 → X) (exterior : Set X) (center : Set P2) where
  carrier : Set P2
  bVh : ℝ
  bVi : ℝ
  ball : c8 P2 carrier (frontier carrier)
  ejW : carrier ⊆ Ann
  cover : carrier ∪ c '' source = Ann
  contact : carrier ∩ (c '' source) = c '' (arm (-1) ∪ arm 1)
  gYV : (bVh = 0 ∧ bVi = 1) ∨ (bVh = 1 ∧ bVi = 0)
  ryl : ∀ p ∈ source, c p ∈ Q₀ ↔ p.1 = bVh
  rym : ∀ p ∈ source, c p ∈ Q₁ ↔ p.1 = bVi
  frontier_eq : frontier carrier = ((carrier ∩ Q₀) ∪ (carrier ∩ Q₁)) ∪
    ((c '' arm (-1)) ∪ (c '' arm 1))
  i2e : c8 ℝ (carrier ∩ Q₀) {c (bVh,-1), c (bVh,1)}
  ndX : c8 ℝ (carrier ∩ Q₁) {c (bVi,-1), c (bVi,1)}
  krz : c8 ℝ (c '' arm (-1)) {c (bVh,-1), c (bVi,-1)}
  krA : c8 ℝ (c '' arm 1) {c (bVh,1), c (bVi,1)}
  ndY : Disjoint (carrier ∩ Q₀) (carrier ∩ Q₁)
  i2d : Disjoint (c '' arm (-1)) (c '' arm 1)
  krB : ∀ v, v = -1 ∨ v = 1 →
    (carrier ∩ Q₀) ∩ (c '' arm v) = {c (bVh,v)}
  krC : ∀ v, v = -1 ∨ v = 1 →
    (carrier ∩ Q₁) ∩ (c '' arm v) = {c (bVi,v)}
  ndI : Disjoint carrier center
  ndB : MapsTo f carrier exterior
  proper : ∀ x ∈ carrier, f x ∈ frontier exterior ↔ x ∈ frontier carrier
namespace aht
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {C D : Set P2} {f₀ f₁ : P2 → X}
theorem af0.acjc
    (U : af0 e R W Ann Ann C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    (hfR : MapsTo f₀ Ann R)
    (aBq : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ x ∈ frontier Ann)
    (o9 : (C ∩ {p : P2 | depth 8 p = -1}).Nonempty)
    (hinner : (C ∩ {p : P2 | depth 8 p = 1}).Nonempty) :
    Nonempty (dKp U.first f₀ (R \ U.map '' akT 1) C) := by
  have hi : InjOn U.first source := fun x hx y hy h =>
    congrArg Subtype.val (U.dgz.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
  have hp : ∀ p ∈ source, U.first p ∈ frontier Ann ↔ p.1 = 0 ∨ p.1 = 1 := by
    intro p hp
    rw [← aBq _ (U.ciU hp), U.cwD p hp,
      U.brS _ (brU false hp)]
    rfl
  obtain ⟨E,t₀,t₁,hE,hcover,kS,hEA,horder,h0,h1,cW,hB₀,hB₁,h5Y,am1,
      apy,amI,aWG,a4L⟩ := ryj
    U.first U.cVp hi U.ciU hp (U.b3j.symm ▸ o9)
      (U.b3j.symm ▸ hinner)
  have lW : Q₀ ∪ Q₁ = frontier Ann := by
    ext p
    simp only [mem_union, b8g, bY9,
      bzm]
  have arA : frontier E = (E ∩ frontier Ann) ∪ U.first '' (arm (-1) ∪ arm 1) := by
    rw [← lW, inter_union_distrib_left, image_union]
    exact cW
  obtain ⟨hmaps,kZ⟩ := aht.af0.aclr
    U hR he hfR aBq hEA kS arA
  exact ⟨{
    carrier := E
    bVh := t₀
    bVi := t₁
    ball := hE
    ejW := hEA
    cover := hcover
    contact := kS
    gYV := horder
    ryl := h0
    rym := h1
    frontier_eq := cW
    i2e := hB₀
    ndX := hB₁
    krz := h5Y
    krA := am1
    ndY := apy
    i2d := amI
    krB := aWG
    krC := a4L
    ndI := U.b3j ▸ ryk hi kS
    ndB := hmaps
    proper := kZ }⟩
theorem af0.acje
    (U : af0 e R W Ann Ann C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    (hfR : MapsTo f₁ Ann R)
    (aBq : ∀ x ∈ Ann, f₁ x ∈ frontier R ↔ x ∈ frontier Ann)
    (o9 : (D ∩ {p : P2 | depth 8 p = -1}).Nonempty)
    (hinner : (D ∩ {p : P2 | depth 8 p = 1}).Nonempty) :
    Nonempty (dKp U.second f₁ (R \ U.map '' akT 1) D) := by
  have hi : InjOn U.second source := fun x hx y hy h =>
    congrArg Subtype.val (U.dgA.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
  have hp : ∀ p ∈ source, U.second p ∈ frontier Ann ↔ p.1 = 0 ∨ p.1 = 1 := by
    intro p hp
    rw [← aBq _ (U.cEi hp), U.cEj p hp,
      U.brS _ (brU true hp)]
    rfl
  obtain ⟨E,t₀,t₁,hE,hcover,kS,hEA,horder,h0,h1,cW,hB₀,hB₁,h5Y,am1,
      apy,amI,aWG,a4L⟩ := ryj
    U.second U.cVq hi U.cEi hp (U.ciV.symm ▸ o9)
      (U.ciV.symm ▸ hinner)
  have lW : Q₀ ∪ Q₁ = frontier Ann := by
    ext p
    simp only [mem_union, b8g, bY9,
      bzm]
  have arA : frontier E = (E ∩ frontier Ann) ∪ U.second '' (arm (-1) ∪ arm 1) := by
    rw [← lW, inter_union_distrib_left, image_union]
    exact cW
  obtain ⟨hmaps,kZ⟩ := aht.af0.acls
    U hR he hfR aBq hEA kS arA
  exact ⟨{
    carrier := E
    bVh := t₀
    bVi := t₁
    ball := hE
    ejW := hEA
    cover := hcover
    contact := kS
    gYV := horder
    ryl := h0
    rym := h1
    frontier_eq := cW
    i2e := hB₀
    ndX := hB₁
    krz := h5Y
    krA := am1
    ndY := apy
    i2d := amI
    krB := aWG
    krC := a4L
    ndI := U.ciV ▸ ryk hi kS
    ndB := hmaps
    proper := kZ }⟩
end aht
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht.aAr
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
def dvB (r δ : ℝ) : Set P2 := Icc (-r + δ) (r - δ) ×ˢ Icc 0 1
noncomputable def d0D (r : ℝ) (i : Bool × Bool) : P2 →ᴬ[ℝ] C3 :=
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let b := ContinuousAffineMap.const ℝ P2 (sign i.2 * r)
  (if i.1 then a.prod b else b.prod a).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
theorem aclM (r : ℝ) (i : Bool × Bool) : Function.Injective (d0D r i) := by
  intro p q h
  apply Prod.ext
  · rcases i with ⟨axis,s⟩
    cases axis
    · exact congrArg (fun z : C3 => z.1.2) h
    · exact congrArg (fun z : C3 => z.1.1) h
  · exact congrArg (fun z : C3 => z.2) h
theorem krp (r δ : ℝ) (i : Bool × Bool) :
    d0D r i '' dvB r δ = panel r δ i := by
  rcases i with ⟨axis,s⟩
  cases axis <;> ext z
  · constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨rfl,hp.1⟩,hp.2⟩
    · rintro ⟨⟨hx,hy⟩,ht⟩
      exact ⟨(z.1.2,z.2),⟨hy,ht⟩,Prod.ext (Prod.ext hx.symm rfl) rfl⟩
  · constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨hp.1,rfl⟩,hp.2⟩
    · rintro ⟨⟨hx,hy⟩,ht⟩
      exact ⟨(z.1.1,z.2),⟨hx,ht⟩,Prod.ext (Prod.ext rfl hy.symm) rfl⟩
theorem rx4 {r δ : ℝ} (hδr : δ < r) (i : Bool × Bool) :
    fF (d0D r i) (dvB r δ) := by
  have hball := (aa2 (show -r + δ < r - δ by linarith)).prod
    (aa2 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
  exact ⟨K,hK,hKs,K.wY (d0D r i)⟩
theorem gdY {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (i : Bool × Bool) :
    panel r δ i ⊆ arn r := fun _ hz =>
  ((i2b hδ hδr).symm.subset (mem_iUnion.mpr ⟨i,hz⟩)).1
theorem aclN {r δ : ℝ} (hδ : 0 < δ)
    {i : Bool × Bool} {z : C3} (hz : z ∈ panel r δ i) :
    z.1.2 ≠ z.1.1 ∧ z.1.2 ≠ -z.1.1 := by
  have hh := hz.1
  rcases i with ⟨axis,s⟩
  cases axis <;> cases s <;>
    simp only [d0C,sign,Bool.false_eq_true,if_false,if_true,
      one_mul,neg_one_mul,mem_prod,mem_singleton_iff,mem_Icc] at hh
  all_goals constructor <;> intro h <;> linarith [hh.1,hh.2]
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
noncomputable def d0E
    (U : af0 e R W S T C D f₀ f₁) (r : ℝ) (i : Bool × Bool) : P2 → X :=
  U.map ∘ d0D r i
theorem aclO
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hr1 : r ≤ 1) (i : Bool × Bool) :
    e5 e (d0E U r i) (dvB r δ) ∧
      IsEmbedding (fun p : dvB r δ => d0E U r i p) ∧
      MapsTo (d0E U r i) (dvB r δ) (frontier (R \ U.map '' akT r)) ∧
      (∀ p ∈ dvB r δ, d0E U r i p ∉ f₀ '' S ∧
        d0E U r i p ∉ f₁ '' T) ∧
      (∀ p ∈ dvB r δ, d0E U r i p ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1) ∧
      d0E U r i '' dvB r δ = U.map '' panel r δ i := by
  have bNL : MapsTo (d0D r i) (dvB r δ) (panel r δ i) :=
    fun p hp => (krp r δ i).subset (mem_image_of_mem _ hp)
  have hmap : MapsTo (d0D r i) (dvB r δ) iG := fun p hp =>
    bHl hr1 (b3Q r (gdY hδ hδr i (bNL hp)))
  have hPL : e5 e (d0E U r i) (dvB r δ) := by
    have hf := rx4 hδr i
    have hf' := hf
    obtain ⟨K,hK,hKs,_⟩ := hf'
    have h := U.pl.afH K hK (hKs.symm ▸ hf)
      (fun p hp => hmap (hKs.subset hp))
    exact hKs ▸ h
  let : CompactSpace (dvB r δ) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hinj : InjOn (d0E U r i) (dvB r δ) := by
    intro p hp q hq hpq
    apply aclM r i
    exact congrArg Subtype.val (U.embedding.injective
      (a₁ := ⟨_,hmap hp⟩) (a₂ := ⟨_,hmap hq⟩) hpq)
  refine ⟨hPL,?_,?_,?_,?_,?_⟩
  · exact (hPL.continuousOn.domRestrict.isClosedEmbedding
      (fun p q h => Subtype.ext (hinj p.property q.property h))).isEmbedding
  · intro p hp
    rw [aht.af0.dvz U hR he (hδ.trans hδr) hr1]
    exact Or.inr ⟨_,gdY hδ hδr i (bNL hp),rfl⟩
  · intro p hp
    have h := aclN hδ (bNL hp)
    exact ⟨fun hx => h.1 ((U.cVr _ (hmap hp)).mp hx),
      fun hx => h.2 ((U.cVs _ (hmap hp)).mp hx)⟩
  · intro p hp
    exact U.brS _ (hmap hp)
  · change (U.map ∘ d0D r i) '' _ = _
    rw [← krp r δ i,image_image]
    rfl
end PoincareMT.aY.dO.Annuli.aht.aAr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem af0.aclA
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {z : C3} (hz : z ∈ arn r) :
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : Qb X V3),
      ell.contLinear v = 1 ∧ U.map z ∈ B.source ∧ ell (B (U.map z)) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ x ∈ B.source, x ∈ R \ U.map '' akT r ↔ 0 ≤ ell (B x) := by
  obtain ⟨H, hzH, hHt, hHz, lV, hpair⟩ :=
    af0.aclg U he hr hr1.le hz
  have hcv : Convex ℝ H.target := by
    rw [hHt]
    exact (((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod
      (convex_Icc (-1 : ℝ) 1)).interior
  have hpR : U.map z ∈ R := U.cwC (bHl hr1.le (b3Q r hz))
  have ah0 : (⟨U.map z, hpR⟩ : R) ∈
      frontier ((Subtype.val : R → X) ⁻¹' (R \ U.map '' akT r)) := by
    rw [af0.ndS U he hr hr1.le]
    exact ⟨z, hz, rfl⟩
  have hclosed : IsClosed ((Subtype.val : R → X) ⁻¹' (R \ U.map '' akT r)) :=
    (af0.dKq U hR he hr hr1.le).isClosed.preimage
      continuous_subtype_val
  have ao3 (M : Set C3) (himage : H.IsImage R M)
      (hconvex : Convex ℝ (H.target ∩ M))
      (cW : ∀ x : R, (x : X) ∈ H.source →
        (x ∈ frontier ((Subtype.val : R → X) ⁻¹' (R \ U.map '' akT r)) ↔
          (H x).2 = 0)) :
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ x ∈ H.source, x ∈ R \ U.map '' akT r ↔ x ∈ R ∧ 0 ≤ ε * (H x).2 := by
    rcases mLf sdiff_subset hclosed
        (af0.aclB U hR he hr hr1)
        ah0 H hzH himage hconvex cW with h | h
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul, neg_nonneg] using h⟩
  rcases hpair with ⟨lU, adH⟩ | ⟨wD, adH⟩
  · have himage : H.IsImage R univ := fun x hx =>
      ⟨fun _ => interior_subset (lU hx), fun _ => mem_univ _⟩
    have hconvex : Convex ℝ (H.target ∩ (univ : Set C3)) := by
      simpa only [inter_univ] using hcv
    have cW : ∀ x : R, (x : X) ∈ H.source →
        (x ∈ frontier ((Subtype.val : R → X) ⁻¹' (R \ U.map '' akT r)) ↔
          (H x).2 = 0) := by
      intro x hx
      rw [af0.ndS U he hr hr1.le]
      exact adH x hx
    obtain ⟨ε, hε, kH⟩ := ao3 univ himage hconvex cW
    apply iOF e H hzH hHz
      (fun i => (lV i).1) ε hε
    exact Or.inl (fun x hx => (kH x hx).trans
      (and_iff_right (interior_subset (lU hx))))
  · let a : C3 →ₗ[ℝ] ℝ :=
      (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ P2 ℝ)
    let M : Set C3 := {y | 0 ≤ y.1.1}
    have himage : H.IsImage R M := fun _ hx => (wD _ hx).symm
    have hconvex : Convex ℝ (H.target ∩ M) :=
      hcv.inter ((convex_Ici (0 : ℝ)).linear_preimage a)
    have cW : ∀ x : R, (x : X) ∈ H.source →
        (x ∈ frontier ((Subtype.val : R → X) ⁻¹' (R \ U.map '' akT r)) ↔
          (H x).2 = 0) := by
      intro x hx
      rw [af0.ndS U he hr hr1.le]
      exact (adH x hx).trans (and_iff_right ((wD x hx).mp x.property))
    obtain ⟨ε, hε, kH⟩ := ao3 M himage hconvex cW
    apply iOF e H hzH hHz
      (fun i => (lV i).1) ε hε
    exact Or.inr (fun x hx => (kH x hx).trans ((wD x hx).and Iff.rfl))
theorem af0.i1Z
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    j3 e (R \ U.map '' akT r) := by
  have hK := af0.dKq U hR he hr hr1.le
  have hclosed : IsClosed (U.map '' aS6 r) :=
    ((i19 r).image_of_continuousOn
      (af0.ej0 U hr hr1.le).1.continuousOn).isClosed
  refine ⟨he.cover, he.compatible, hK.isClosed, ?_⟩
  intro x hx
  by_cases hxC : x ∈ U.map '' aS6 r
  · have kro : x ∈ U.map '' arn r :=
      (af0.ndP U hr hr1.le).subset
        ⟨hxC, hK.isClosed.frontier_subset hx⟩
    obtain ⟨z, hz, rfl⟩ := kro
    exact af0.aclA U hR he hr hr1 hz
  · have hxR : x ∈ frontier R := by
      rw [af0.dvz U hR he hr hr1.le] at hx
      rcases hx with hx | hx
      · exact hx.1
      · exact False.elim (hxC (image_mono (b3Q r) hx))
    obtain ⟨ell, v, H, hv, hxH, hzero, lV, kF⟩ := he.halfspace x hxR
    let B := H.restrOpen (U.map '' aS6 r)ᶜ hclosed.isOpen_compl
    refine ⟨ell, v, B, hv, ⟨hxH, hxC⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG H (lV i) hclosed.isOpen_compl
    · intro y hy
      change y ∈ R \ U.map '' akT r ↔ 0 ≤ ell (H y)
      exact ⟨fun h => (kF y hy.1).mp h.1, fun h =>
        ⟨(kF y hy.1).mpr h, fun hyU => hy.2 (image_mono (d0B r) hyU)⟩⟩
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
open aqa dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem j3.aciY
    {X ι : Type} [Qa X] [T2Space X]
    (O : aqA X)
    {e : ι → Qb X V3} {R S₀ S₁ : Set X}
    (he : j3 e R) (cff : Qc R) (hR : IsConnected R)
    (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R)
    (hdis : Disjoint S₀ S₁) (x₀ : S₀) (x₁ : S₁)
    (b8b : _root_.connectedComponentIn (frontier R) (x₀ : X) = S₀)
    (bY8 : _root_.connectedComponentIn (frontier R) (x₁ : X) = S₁)
    (hinj : Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀))
    (k₀ : Path
      ((ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀)
      ((ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)) x₁))
    (hcomm : (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k₀.symm).toMonoidHom.comp
        (FundamentalGroup.map
          (ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)) x₁)).range))
    {p : ℝ} [Fact (0 < p)] (h : (AddCircle p × AddCircle p) ≃ₜ S₀)
    (v : ℝ × ℝ → X) (hv : e5 e v (aMN p))
    (bvh : ∀ z : Square p, v (z.1, z.2) = (h (projection p z) : X)) :
    IsClopen ((Subtype.val : frontier R → X) ⁻¹' S₀) ∧
    ∃ (s : Finset R) (phi : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3)) (F : (s → ℝ × V3) → X)
      (H : K.space ≃ₜ S₀) (M : aGT p K)
      (g : Bool → V1 × V2 → X) (q : Bool → Q2 ≃ₜ AddCircle p),
      Continuous phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ e5 e F K.space ∧
      (∀ z : K.space, F z = (H z : X)) ∧
      (∀ z ∈ K.space, phi (F z) = z) ∧
      (∀ z : Square p, h (projection p z) = H (M.map z)) ∧
      fF (phi ∘ v) (aMN p) ∧
      (∀ b, e5 e (g b) source ∧
        InjOn (g b) source ∧ MapsTo (g b) source R ∧
        (∀ z ∈ source, g b z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1) ∧
        (∀ z : Q2, g b (endpoint false, z) =
          (h (if b then (((p / 2 : ℝ) : AddCircle p), q b z)
            else (q b z, ((p / 2 : ℝ) : AddCircle p))) : X)) ∧
        ∀ z : Q2, g b (endpoint true, z) ∈ S₁) := by
  classical
  obtain ⟨hclopen, s, phi, K, F, H, M, jw, aDI, hK, hF, aos, yQ,
      hvalue, bY1⟩ :=
    he.rw6 cff hS₀ x₀ b8b h v hv bvh
  letI : PathConnectedSpace S₀ := h.surjective.pathConnectedSpace h.continuous
  have aci6 (x : S₀) : Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x) :=
    Poincare.Topology.rtL
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset))
      (PathConnectedSpace.somePath x x₀) hinj
  obtain ⟨h', g, q, eXF, hg⟩ :=
    M.aci0 O he cff hR hS₀ hS₁
      hdis x₀ x₁ b8b bY8 aci6 k₀ hcomm H F hF aos
  have hh : h' = h := by
    apply Homeomorph.ext
    intro z
    obtain ⟨w, rfl⟩ := e5f p z
    exact (eXF w).trans (hvalue w).symm
  subst h'
  exact ⟨hclopen, s, phi, K, F, H, M, g, q, jw, aDI, hK, hF, aos,
    yQ, hvalue, bY1, hg⟩
end PoincareMT.aY
end
