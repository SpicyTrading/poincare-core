/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import PoincareCore.Part202
import PoincareCore.Part203
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => BorelSpace
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => IsCompact
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => IntervalIntegrable
local notation:max "Qn" => ContDiffAt
local notation:max "Qo" => ContDiff
local notation:max "Qp" => PartialDiffeomorph
local notation:max "Qq" => Continuous
local notation:max "Qr" => LocallyPathConnectedSpace
local notation:max "Qs" => MeasurableSet
local notation:max "Qt" => NormedAddCommGroup
local notation:max "Qu" => MetricSpace
local notation:max "Qv" => Diffeomorph
local notation:max "Qw" => OpenPartialHomeomorph
local notation:max "Qx" => SimplyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
def kEf : Prop :=
  ∀ {M E : Type u}
    [Qb M] [Qc lQ M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Qh M]
    [Qb E] [Qc lQ E] [Qe (𝓡 3) ∞ E]
    [T2Space E] [SecondCountableTopology E] [CompactSpace E] [Qx E]
    (p : C(E, M)), IsCoveringMap p → ∀ (d : C(E, E)), p.comp d = p →
      ∀ (c : E) (r : Path c (d c)) (a : HomotopyGroup.Pi 3 E c),
        aBg (n := 3) d rfl a =
          (dLI E 3).map r a
theorem aeMR
    (av3 : kEf.{u}) (q : aGf) :
    kEh.{u} q := by
  classical
  intro M _ _ _ _ _ hcompact hconnected x hpi Gamma Delta ahj aOs hfree
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Qh M := connectedSpace_iff_univ.mpr hconnected
  let : Qr M := ChartedSpace.locallyPathConnectedSpace lQ M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : b8G M := ChartedSpace.sjF lQ M
  by_cases hcover : Qi (univ : Set (aBw x))
  · let hp := aBw.kEb x
    let : CompactSpace (aBw x) := isCompact_univ_iff.mp hcover
    let : T2Space (aBw x) := hp.t2Space
    let : Qc lQ (aBw x) := hp.isLocalHomeomorph.dHE
    let : Qe (𝓡 3) ∞ (aBw x) :=
      hp.isLocalHomeomorph.aeMS (𝓡 3) ∞
    let : SecondCountableTopology (aBw x) :=
      ChartedSpace.secondCountable_of_sigmaCompact lQ (aBw x)
    let c := aBw.basepoint x
    let p : C(aBw x, M) := ⟨aBw.endpoint, hp.continuous⟩
    have nIM : Subsingleton (HomotopyGroup.Pi 2 (aBw x) c) := by
      constructor
      intro a b
      exact (hp.kEc (N := Fin 2) c).injective (hpi.elim _ _)
    apply aeMT hcompact q p hp c nIM
      ?_ Gamma Delta ahj aOs hfree
    intro c' hc' r
    obtain ⟨alpha, aal⟩ := aBw.aeMU c c' hc'.symm
    let d : C(aBw x, aBw x) :=
      ⟨aBw.a0O alpha, (aBw.a0O alpha).continuous⟩
    have hd : d c = c' := aal
    refine ⟨d, hd, fun _ => rfl, ?_⟩
    subst c'
    intro a
    exact av3 p hp d (by ext e; rfl) c r a
  · exact aeMB
      hcompact hconnected q x hpi hcover Gamma Delta ahj aOs
noncomputable def aeMH
    (av3 : kEf.{u}) : aPQ.{u} :=
  aeMV
    (aeMR av3 jcD)
end PoincareMT
end
section
noncomputable section
open Set Filter Topology MeasureTheory Function
open Poincare.GromovHausdorff
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
namespace PoincareMT
structure a2u (m k : ℕ) (δ H : ℝ) where
  carrier : Type
  [topology : Qb carrier]
  [measurable : Qf carrier]
  [borel : Qg carrier]
  [separation : T3Space carrier]
  [charts : Qc (Qa ℝ (Fin (m+k))) carrier]
  [smooth : Qe (𝓡 (m+k)) ∞ carrier]
  [connected : PreconnectedSpace carrier]
  metric : RiemannianMetric (m+k) carrier
  connection : aO metric
  complete : mC metric
  a6h : ∀ x (v w : Qd (𝓡 (m+k)) x),
    -1 ≤ connection.oH x v w
  f : Fin k → carrier → ℝ
  h : Fin k → carrier → ℝ
  f_smooth : ∀ i, Qk (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (f i)
  h_smooth : ∀ i, Qk (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (h i)
  domain : TopologicalSpace.Opens carrier
  unit : ∀ x ∈ domain, ∀ i,
    metric.cV x (connection.gradient (f i) x) ≤ 1 ∧
    metric.cV x (connection.gradient (h i) x) ≤ 1
  opposite : ∀ x ∈ domain, ∀ i,
    metric.inner x (connection.gradient (f i) x) (connection.gradient (h i) x) ≤ -1+2*δ
  cross : ∀ x ∈ domain, ∀ i j, i ≠ j →
    |metric.inner x (connection.gradient (f i) x) (connection.gradient (f j) x)| ≤ δ ∧
    |metric.inner x (connection.gradient (f i) x) (connection.gradient (h j) x)| ≤ δ ∧
    |metric.inner x (connection.gradient (h i) x) (connection.gradient (f j) x)| ≤ δ ∧
    |metric.inner x (connection.gradient (h i) x) (connection.gradient (h j) x)| ≤ δ
  tight : ∀ x ∈ domain, ∀ i j, i ≠ j →
    metric.inner x (connection.gradient (f i) x) (connection.gradient (f j) x) ≤ 0
  k8_upper : ∀ x ∈ domain, ∀ i z,
    connection.k8 (f i) x z z ≤ H * metric.inner x z z ∧
    connection.k8 (h i) x z z ≤ H * metric.inner x z z
  regular : ∀ x ∈ domain, Surjective
    (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) (fun y i => f i y) x)
  value : Fin k → ℝ
  point : afj (fun y i => f i y) domain value
  buffer : ∀ y, metric.edist (abe (fun y i => f i y) domain value point) y ≤
    ENNReal.ofReal 2 → y ∈ domain
  error : afj (fun y i => f i y) domain value → ℝ
  gkJ : Qq error
  gkP : ∀ x, 0 ≤ error x
  gkO :
    let hf : Qk (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ (fun y i => f i y) :=
      contMDiff_pi_space.mpr f_smooth
    letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf domain regular value
    letI := akU (m := m) hf domain regular value
    let gL := metric.aoz hf domain regular value
    ∀ x (v w : Qd (𝓡 m) x),
      -error x ≤ gL.abj.oH x v w
attribute [instance] a2u.topology a2u.measurable
  a2u.borel a2u.separation a2u.charts
  a2u.smooth a2u.connected
namespace a2u
variable {m k : ℕ} {δ H : ℝ}
abbrev joint (A : a2u m k δ H) : A.carrier → Fin k → ℝ :=
  fun x i => A.f i x
theorem aoa (A : a2u m k δ H) :
    Qk (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ A.joint :=
  contMDiff_pi_space.mpr A.f_smooth
def a0i (A : a2u m k δ H) : A.carrier :=
  abe A.joint A.domain A.value A.point
def cN4 (A : a2u m k δ H) : axe.{0} :=
  A.metric.toBasedMetricSpace A.a0i
def cN1 (A : a2u m k δ H) : Set A.carrier :=
  abe A.joint A.domain A.value ''
    {z : afj A.joint A.domain A.value |
      (A.metric.edist A.a0i (abe A.joint A.domain A.value z)).toReal ≤ (3/2 : ℝ)}
def cj9 (A : a2u m k δ H) : ℝ :=
  A.metric.emF A.aoa A.domain A.regular A.value
    A.error A.a0i 1 2
theorem e8E (A : a2u m k δ H)
    (x : A.cN4.carrier) (hx : x ∈ A.cN1) :
    dist A.cN4.base x ≤ (3/2 : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact hz
end a2u
def d2C {m k : ℕ} {δ H : ℝ}
    (A : ℕ → a2u m k δ H)
    (S : aQW.{0})
    (K : TopologicalSpace.NonemptyCompacts S.aoy.carrier) : Prop :=
  ProperSpace S.aoy.carrier ∧
  (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
    γ 0 = x ∧ γ 1 = y ∧
    ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      dist (γ a) (γ b) = |a-b| * dist x y) ∧
  aVe (fun j => (A j).cN4) S.aoy ∧
  ∃ s t ε : ℕ → ℝ,
    Tendsto s atTop atTop ∧ Tendsto t atTop atTop ∧
    (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∃ hs : ∀ j, (3/2 : ℝ) < s j, ∃ ht : ∀ j, (3/2 : ℝ) < t j,
    ∃ Q : ∀ j, bpS
      (asB (A j).cN4 (s j) ((by norm_num : (0:ℝ)<3/2).trans (hs j)))
      (asB S.aoy (t j) ((by norm_num : (0:ℝ)<3/2).trans (ht j))),
    Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0) ∧
    ∃ hK : (K : Set S.aoy.carrier) ⊆ Metric.closedBall S.aoy.base (3/2),
      S.aoy.base ∈ K ∧
      (∀ j (x : (A j).cN1), ∃ y : K,
        dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr
          (((A j).e8E x.val x.property).trans_lt (hs j))⟩)
          ((Q j).right ⟨y.val, Metric.mem_ball.mpr
            ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j) ∧
      (∀ j (y : K), ∃ x : (A j).cN1,
        dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr
          (((A j).e8E x.val x.property).trans_lt (hs j))⟩)
          ((Q j).right ⟨y.val, Metric.mem_ball.mpr
            ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j)
theorem ssB
    {m k : ℕ} {δ H : ℝ}
    (abo : ∀ C : ℝ, ∃ A : a2u m k δ H, C < A.cj9) :
    ∃ A : ℕ → a2u m k δ H,
      (∀ j : ℕ, (j : ℝ) < (A j).cj9) ∧
      Tendsto (fun j => (A j).cj9) atTop atTop := by
  classical
  choose A hA using fun j : ℕ => abo (j : ℝ)
  exact ⟨A, hA, tendsto_atTop_mono (fun j => (hA j).le)
    tendsto_natCast_atTop_atTop⟩
theorem nM2
    {m k : ℕ} {δ H : ℝ} (hn : 1 ≤ m+k)
    (A : ℕ → a2u m k δ H) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ S : aQW.{0},
      ∃ K : TopologicalSpace.NonemptyCompacts S.aoy.carrier,
        d2C (fun j => A (φ j)) S K := by
  obtain ⟨φ, S, hφ, kZ, ow, hconv, s, t, ε, bZz, ced, hεpos,
    emG, hs, ht, Q, hQzero, K, hK, hbase, yI, aEm⟩ :=
    RiemannianMetric.ssC
      (fun j => (A j).metric) (fun j => (A j).connection) (fun j => (A j).complete) hn
      (fun j => (A j).a6h) (fun j => (A j).joint)
      (fun j => (A j).aoa.continuous) (fun j => (A j).domain)
      (fun j => (A j).value) (fun j => (A j).point) (ρ := 3/2) (by norm_num)
  exact ⟨φ, hφ, S, K, kZ, ow, hconv, s, t, ε, bZz, ced, hεpos,
    emG, hs, ht, Q, hQzero, hK, hbase, yI, aEm⟩
theorem d2C.comp
    {m k : ℕ} {δ H : ℝ} {A : ℕ → a2u m k δ H}
    {S : aQW.{0}}
    {K : TopologicalSpace.NonemptyCompacts S.aoy.carrier}
    (h : d2C A S K) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    d2C (fun j => A (φ j)) S K := by
  obtain ⟨hp,hg,hc,s,t,ε,bZz,ced,hεp,emG,hs,ht,Q,hQ,hK,hbase,hf,hb⟩ := h
  have hc' : aVe (fun j => (A (φ j)).cN4)
      S.aoy := by
    intro r hr
    obtain ⟨d,hd,hpos,⟨⟨C,hC⟩,hdist⟩⟩ := hc r hr
    exact ⟨fun j => d (φ j), hd.comp hφ, fun j => hpos (φ j),
      ⟨C,fun j => hC (φ j)⟩, hdist.comp hφ⟩
  exact ⟨hp,hg,hc',fun j => s (φ j),fun j => t (φ j),fun j => ε (φ j),
    bZz.comp hφ,ced.comp hφ,fun j => hεp (φ j),emG.comp hφ,
    (fun j => hs (φ j)),(fun j => ht (φ j)),(fun j => Q (φ j)),hQ.comp hφ,
    hK,hbase,(fun j => hf (φ j)),(fun j => hb (φ j))⟩
end PoincareMT
end
end
attribute [-instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
section
open Set Filter MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.RiemannianMetric.nNi
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M) (hc : PoincareMT.mC g)
    {f : M → Fin k → ℝ}
    (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (p : afj f U c)
    {a r₀ R C : ℝ} {d L : ℕ}
    (ha : 0 < a) (hr₀ : 0 < r₀) (hR : 0 ≤ R) (hR' : R < 19*r₀/16)
    (hC : 0 ≤ C) (hd : 1 ≤ d) (hL : 3 * (227 / 228 : ℝ)^L < 1/2)
    (hball : ∀ y, g.edist (abe f U c p) y ≤ ENNReal.ofReal (3*r₀) → y ∈ U) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    ∀ (D : PoincareMT.aO gL) (W : Set (afj f U c))
      (K : afj f U c → ℝ),
    MeasurableSet W → IntegrableOn K W gL.e6 → (∀ x, 0 ≤ K x) →
    ({x | (g.edist (incl p) (incl x)).toReal ≤ 3*r₀} ⊆ W) →
    (∀ r : ℝ, 2*a ≤ r → r ≤ r₀ →
      (∫ x in {x | (g.edist (incl p) (incl x)).toReal ∈ Icc (113*r/96) (19*r/16)},
        max 0 (D.aF x) ∂gL.e6) ≤
        C * (r^d + ∫ x in {x | (g.edist (incl p) (incl x)).toReal ∈ Icc (r/2) (3*r)},
          K x ∂gL.e6)) →
    (∫ x in incl ⁻¹' (g.ball (incl p) R) \ incl ⁻¹' (g.ball (incl p) (4*a)),
      max 0 (D.aF x) ∂gL.e6) ≤
      C*r₀^d/(1-(227/228:ℝ)^d) + C*(L:ℝ)*∫ x in W, K x ∂gL.e6 := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  dsimp only
  intro D W K hW cN5 hKn adr hbound
  let : ConnectedSpace M := { toNonempty := ⟨incl p⟩ }
  let := g.toMetricSpace
  let : MetricSpace (afj f U c) :=
    (b8O f U c).comapMetricSpace incl
  have hdist (x y : afj f U c) :
      dist x y = (g.edist (incl x) (incl y)).toReal := rfl
  have bxj (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 3*r₀) :
      IsCompact (Metric.closedBall p s : Set (afj f U c)) := by
    have hh := g.e8D hc hf.continuous U c
      (incl p) s (fun y hy => hball y (hy.trans (ENNReal.ofReal_le_ofReal hs')))
    convert hh using 1
    ext z
    change dist z p ≤ s ↔ g.edist (incl p) (incl z) ≤ ENNReal.ofReal s
    rw [dist_comm, hdist]
    constructor
    · intro hz
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top (incl p) (incl z))]
      exact ENNReal.ofReal_le_ofReal hz
    · exact ENNReal.toReal_le_of_le_ofReal hs
  let E := Metric.closedBall p R \ Metric.ball p (4*a)
  let H := fun x => max 0 (D.aF x)
  have hE : IsCompact E := (bxj R hR (by linarith)).diff Metric.isOpen_ball
  have hcont : Continuous H := continuous_const.max D.ayr
  have hEi : IntegrableOn H E gL.e6 := hcont.continuousOn.integrableOn_compact hE
  have hsub : E ⊆ {x | (19/16:ℝ)*(2*a)<dist p x ∧ dist p x<(19/16:ℝ)*r₀} := by
    intro x hx
    have hlo : 4*a ≤ dist p x := by
      simpa only [Metric.mem_ball, not_lt, dist_comm] using hx.2
    have hhi : dist p x ≤ R := by
      simpa only [Metric.mem_closedBall, dist_comm] using hx.1
    constructor <;> linarith
  have hri (j : ℕ) : r₀*(227/228:ℝ)^j ≤ r₀ :=
    mul_le_of_le_one_right hr₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hi (j : ℕ) :
      IntegrableOn H {x | (g.edist (incl p) (incl x)).toReal ∈
        Icc (113*(r₀*(227/228:ℝ)^j)/96) (19*(r₀*(227/228:ℝ)^j)/16)} gL.e6 := by
    apply (hcont.continuousOn.integrableOn_compact (bxj (2*r₀) (by positivity) (by linarith))).mono_set
    intro x hx
    rw [Metric.mem_closedBall, dist_comm, hdist]
    exact hx.2.trans (by nlinarith only [hri j, hr₀])
  have hopen (r : ℝ) :
      {x : afj f U c | (113/96:ℝ)*r<dist p x ∧ dist p x<(19/16:ℝ)*r} ⊆
        {x | (g.edist (incl p) (incl x)).toReal ∈ Icc (113*r/96) (19*r/16)} := by
    intro x hx
    change dist p x ∈ Icc (113*r/96) (19*r/16)
    constructor <;> linarith only [hx.1,hx.2]
  have zL (j : ℕ) :
      {x : afj f U c | (1/2:ℝ)*(r₀*(227/228:ℝ)^j) ≤ dist p x ∧
        dist p x ≤ 3*(r₀*(227/228:ℝ)^j)} ⊆ W := by
    intro x hx
    apply adr
    change dist p x ≤ 3*r₀
    exact hx.2.trans (mul_le_mul_of_nonneg_left (hri j) (by norm_num))
  have hset (r : ℝ) :
      {x : afj f U c | (1/2:ℝ)*r ≤ dist p x ∧ dist p x ≤ 3*r} =
        {x | (g.edist (incl p) (incl x)).toReal ∈ Icc (r/2) (3*r)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    rw [hdist]
    rw [show (1/2:ℝ)*r=r/2 by ring]
  have hb := Poincare.apI.ssZ
    hE p hW cN5 hKn (A := 113/96) (B := 19/16) (A' := 1/2) (B' := 3)
    (by norm_num) (by norm_num) (by norm_num) hr₀
    (q := 227/228) (by norm_num) (by norm_num) (by norm_num)
    hL hC hC hd (s := 2*a) (by positivity) (h := H)
    (fun x => le_max_left _ _) hEi hsub (fun j => (hi j).mono_set (hopen _)) zL
    (fun j hj => (setIntegral_mono_set (hi j)
      (Filter.Eventually.of_forall (fun _ => le_max_left _ _))
      (Filter.Eventually.of_forall (hopen _))).trans (by
        rw [hset, ← mul_add]
        exact hbound _ hj (hri j)))
  apply (setIntegral_mono_set hEi
    (Filter.Eventually.of_forall (fun _ => le_max_left _ _)) ?_).trans hb
  apply Filter.Eventually.of_forall
  intro x hx
  have bxk (s : ℝ) : incl ⁻¹' (g.ball (incl p) s) = Metric.ball p s := by
    rw [← g.toMetricSpace_ball]
    rfl
  rw [bxk, bxk] at hx
  exact ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
theorem PoincareMT.RiemannianMetric.ss0
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M) (hc : PoincareMT.mC g)
    {f : M → Fin k → ℝ}
    (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (p : afj f U c)
    {r₀ R C : ℝ} {d L : ℕ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hR : 0 ≤ R) (hR' : R < 19*r₀/16)
    (hC : 0 ≤ C) (hd : 1 ≤ d) (hL : 3 * (227 / 228 : ℝ)^L < 1/2)
    (hball : ∀ y, g.edist (abe f U c p) y ≤ ENNReal.ofReal (3*r₀) → y ∈ U) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    ∀ (D : PoincareMT.aO gL) (W : Set (afj f U c))
      (K : afj f U c → ℝ),
    MeasurableSet W → IntegrableOn K W gL.e6 → (∀ x, 0 ≤ K x) →
    ({x | (g.edist (incl p) (incl x)).toReal ≤ 3*r₀} ⊆ W) →
    (∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∫ x in {x | (g.edist (incl p) (incl x)).toReal ∈ Icc (113*r/96) (19*r/16)},
        max 0 (D.aF x) ∂gL.e6) ≤
        C * (r^d + ∫ x in {x | (g.edist (incl p) (incl x)).toReal ∈ Icc (r/2) (3*r)},
          K x ∂gL.e6)) →
    (∫ x in incl ⁻¹' (g.ball (incl p) R),
      max 0 (D.aF x) ∂gL.e6) ≤
      C*r₀^d/(1-(227/228:ℝ)^d) + C*(L:ℝ)*∫ x in W, K x ∂gL.e6 := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  dsimp only
  intro D W K hW cN5 hKn adr hbound
  let : ConnectedSpace M := { toNonempty := ⟨incl p⟩ }
  let := g.toMetricSpace
  let : MetricSpace (afj f U c) :=
    (b8O f U c).comapMetricSpace incl
  have hdist (x y : afj f U c) :
      dist x y = (g.edist (incl x) (incl y)).toReal := rfl
  have bxj (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 3*r₀) :
      IsCompact (Metric.closedBall p s : Set (afj f U c)) := by
    have hh := g.e8D hc hf.continuous U c
      (incl p) s (fun y hy => hball y (hy.trans (ENNReal.ofReal_le_ofReal hs')))
    convert hh using 1
    ext z
    change dist z p ≤ s ↔ g.edist (incl p) (incl z) ≤ ENNReal.ofReal s
    rw [dist_comm, hdist]
    constructor
    · intro hz
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top (incl p) (incl z))]
      exact ENNReal.ofReal_le_ofReal hz
    · exact ENNReal.toReal_le_of_le_ofReal hs
  let : NullSingletonClass gL.e6 := gL.kGO hm
  have bxk (s : ℝ) : incl ⁻¹' (g.ball (incl p) s) = Metric.ball p s := by
    rw [← g.toMetricSpace_ball]
    rfl
  have hi : IntegrableOn (fun x => max 0 (D.aF x))
      (incl ⁻¹' (g.ball (incl p) R)) gL.e6 := by
    rw [bxk]
    exact ((continuous_const.max D.ayr).continuousOn.integrableOn_compact
      (bxj R hR (by linarith))).mono_set Metric.ball_subset_closedBall
  apply Poincare.apI.nM7
    (by rw [bxk]; exact Metric.isOpen_ball.measurableSet) hi p
  intro a ha
  have hb := g.nNi hc hf U hreg c p
    (a := a/4) (by positivity) hr₀ hR hR' hC hd hL hball D W K hW cN5 hKn adr
    (fun r hr hr' => hbound r (by linarith) hr')
  rw [show 4*(a/4)=a by ring, bxk a] at hb
  exact hb
theorem PoincareMT.RiemannianMetric.ss3
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M) (hc : PoincareMT.mC g)
    {f : M → Fin k → ℝ}
    (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (p : afj f U c)
    {a r₀ R C : ℝ} {d L : ℕ}
    (hm : 0 < m) (ha : 0 ≤ a) (hr₀ : 0 < r₀) (hR : 0 ≤ R) (hR' : R < 19*r₀/16)
    (hC : 0 ≤ C) (hd : 1 ≤ d) (hL : 3 * (227 / 228 : ℝ)^L < 1/2)
    (hball : ∀ y, g.edist (abe f U c p) y ≤ ENNReal.ofReal (3*r₀) → y ∈ U) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    ∀ (D : PoincareMT.aO gL) (W : Set (afj f U c))
      (K : afj f U c → ℝ),
    MeasurableSet W → IntegrableOn K W gL.e6 → (∀ x, 0 ≤ K x) →
    ({x | (g.edist (incl p) (incl x)).toReal ≤ 3*r₀} ⊆ W) →
    (∀ r : ℝ, 0 < r → 2*a ≤ r → r ≤ r₀ →
      (∫ x in {x | (g.edist (incl p) (incl x)).toReal ∈ Icc (113*r/96) (19*r/16)},
        max 0 (D.aF x) ∂gL.e6) ≤
        C * (r^d + ∫ x in {x | (g.edist (incl p) (incl x)).toReal ∈ Icc (r/2) (3*r)},
          K x ∂gL.e6)) →
    (∫ x in incl ⁻¹' (g.ball (incl p) R) \ incl ⁻¹' (g.ball (incl p) (4*a)),
      max 0 (D.aF x) ∂gL.e6) ≤
      C*r₀^d/(1-(227/228:ℝ)^d) + C*(L:ℝ)*∫ x in W, K x ∂gL.e6 := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  dsimp only
  intro D W K hW cN5 hKn adr hbound
  rcases ha.eq_or_lt with rfl | ha
  · let : ConnectedSpace M := { toNonempty := ⟨incl p⟩ }
    let := g.toMetricSpace
    have hb := g.ss0 hc hf U hreg c p
      hm hr₀ hR hR' hC hd hL hball D W K hW cN5 hKn adr
      (fun r hr hr' => hbound r hr (by simpa using hr.le) hr')
    have he : g.ball (abe f U c p) 0 = ∅ := by
      rw [← g.toMetricSpace_ball]
      exact Metric.ball_zero
    simpa only [mul_zero, he, preimage_empty, sdiff_empty] using hb
  · exact g.nNi hc hf U hreg c p
      ha hr₀ hR hR' hC hd hL hball D W K hW cN5 hKn adr
      (fun r hr hr' => hbound r (by linarith) hr hr')
theorem PoincareMT.RiemannianMetric.ss4
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M) (hc : PoincareMT.mC g)
    {f : M → Fin k → ℝ}
    (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (p : afj f U c) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let incl := abe f U c
    let gL := g.aoz hf U hreg c
    ∀ (D : PoincareMT.aO gL)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (o : κ → afj f U c) (s C₀ D₀ : κ → ℝ)
    (q : ι → afj f U c) (a r₀ R C : ι → ℝ) {d : ℕ}
    (hm : 0 < m) (hs : ∀ i, 0 ≤ s i) (hRn : ∀ i, 0 ≤ R i)
    (g6x : ∀ y, g.edist (incl p) y ≤ ENNReal.ofReal 1 → y ∈ U)
    (gkL : ∀ i y, g.edist (incl (o i)) y ≤ ENNReal.ofReal (3*s i) → y ∈ U)
    (fCF : ∀ i y, g.edist (incl (q i)) y ≤ ENNReal.ofReal (3*r₀ i) → y ∈ U)
    (ha : ∀ i, 0 ≤ a i) (hr₀ : ∀ i, 0 < r₀ i)
    (hR : ∀ i, R i < 19 * r₀ i / 16) (hC : ∀ i, 0 ≤ C i) (hd : 1 ≤ d)
    {W : Set (afj f U c)} {K : (afj f U c) → ℝ} (hW : MeasurableSet W)
    (hKi : IntegrableOn K W gL.e6) (hKn : ∀ x, 0 ≤ K x)
    {L : ℕ} (hL : 3 * (227 / 228 : ℝ) ^ L < 1 / 2)
    (hD₀ : ∀ i, 0 ≤ D₀ i)
    (gkM : ∀ i,
      {x : afj f U c | (g.edist (incl (o i)) (incl x)).toReal ∈ Icc (s i / 2) (3 * s i)} ⊆ W)
    (gkN : ∀ i, {x : afj f U c | (g.edist (incl (q i)) (incl x)).toReal ≤ 3 * r₀ i} ⊆ W)
    (hcover : (incl ⁻¹' g.ball (incl p) 1) ⊆
      (⋃ i, {x : afj f U c | (g.edist (incl (o i)) (incl x)).toReal ∈ Icc (113 * s i / 96) (19 * s i / 16)}) ∪
        ⋃ i, (incl ⁻¹' g.ball (incl (q i)) (R i)))
    (b8P : ∀ i,
      (∫ x in {x : afj f U c | (g.edist (incl (o i)) (incl x)).toReal ∈ Icc (113 * s i / 96) (19 * s i / 16)},
        max 0 (D.aF x) ∂gL.e6) ≤ C₀ i + D₀ i *
        ∫ x in {x : afj f U c | (g.edist (incl (o i)) (incl x)).toReal ∈ Icc (s i / 2) (3 * s i)}, K x ∂gL.e6)
    (hbound : ∀ i, ∀ r : ℝ, 0 < r → 2 * a i ≤ r → r ≤ r₀ i →
      (∫ x in {x : afj f U c | (g.edist (incl (q i)) (incl x)).toReal ∈ Icc (113 * r / 96) (19 * r / 16)},
        max 0 (D.aF x) ∂gL.e6) ≤ C i * (r ^ d +
        ∫ x in {x : afj f U c | (g.edist (incl (q i)) (incl x)).toReal ∈ Icc (r / 2) (3 * r)}, K x ∂gL.e6)),
    (∫ x in (incl ⁻¹' g.ball (incl p) 1) \ ⋃ i, (incl ⁻¹' g.ball (incl (q i)) (4 * a i)),
      max 0 (D.aF x) ∂gL.e6) ≤
        (∑ i, C₀ i) + (∑ i, C i * r₀ i ^ d / (1 - (227 / 228 : ℝ) ^ d)) +
          ((∑ i, D₀ i) + (L : ℝ) * ∑ i, C i) * ∫ x in W, K x ∂gL.e6 := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let incl := abe f U c
  let gL := g.aoz hf U hreg c
  dsimp only
  intro D ι κ _ _ o s C₀ D₀ q a r₀ R C d hm hs hRn g6x gkL fCF
    ha hr₀ hR hC hd W K hW hKi hKn L hL hD₀ gkM gkN hcover b8P hbound
  let : ConnectedSpace M := { toNonempty := ⟨incl p⟩ }
  let := g.toMetricSpace
  let : MetricSpace (afj f U c) :=
    (b8O f U c).comapMetricSpace incl
  have hdist (x y : afj f U c) :
      dist x y = (g.edist (incl x) (incl y)).toReal := rfl
  have bxk (x : afj f U c) (r : ℝ) :
      incl ⁻¹' g.ball (incl x) r = Metric.ball x r := by
    rw [← g.toMetricSpace_ball]
    rfl
  have bxj (x : afj f U c) (r : ℝ) (hr : 0 ≤ r)
      (hball : ∀ y, g.edist (incl x) y ≤ ENNReal.ofReal r → y ∈ U) :
      IsCompact (Metric.closedBall x r : Set (afj f U c)) := by
    have hh := g.e8D hc hf.continuous U c (incl x) r hball
    convert hh using 1
    ext z
    change dist z x ≤ r ↔ g.edist (incl x) (incl z) ≤ ENNReal.ofReal r
    rw [dist_comm, hdist]
    constructor
    · intro hz
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top (incl x) (incl z))]
      exact ENNReal.ofReal_le_ofReal hz
    · exact ENNReal.toReal_le_of_le_ofReal hr
  have hint (x : afj f U c) (r : ℝ) (hr : 0 ≤ r)
      (hball : ∀ y, g.edist (incl x) y ≤ ENNReal.ofReal r → y ∈ U) :
      IntegrableOn (fun z => max 0 (D.aF z))
        (Metric.closedBall x r) gL.e6 :=
    (continuous_const.max D.ayr).continuousOn.integrableOn_compact
      (bxj x r hr hball)
  let E := (incl ⁻¹' g.ball (incl p) 1) \ ⋃ i, (incl ⁻¹' g.ball (incl (q i)) (4 * a i))
  let A := fun i => {x : afj f U c | (g.edist (incl (o i)) (incl x)).toReal ∈
    Icc (113 * s i / 96) (19 * s i / 16)}
  let B := fun i => (incl ⁻¹' g.ball (incl (q i)) (R i)) \ (incl ⁻¹' g.ball (incl (q i)) (4 * a i))
  let T : κ ⊕ ι → Set (afj f U c) := Sum.elim A B
  let h : afj f U c → ℝ := fun x => max 0 (D.aF x)
  have hmeas (x : afj f U c) (r : ℝ) :
      MeasurableSet (incl ⁻¹' g.ball (incl x) r) := by
    rw [bxk]
    exact Metric.isOpen_ball.measurableSet
  have hcont : Continuous h := continuous_const.max D.ayr
  have hEm : MeasurableSet E := (hmeas p 1).diff
    (MeasurableSet.iUnion (fun i => hmeas (q i) (4 * a i)))
  have hAm (i : κ) : MeasurableSet (A i) := by
    change MeasurableSet {x : afj f U c | dist (o i) x ∈ Icc _ _}
    exact (isClosed_Icc.preimage (continuous_const.dist continuous_id)).measurableSet
  have hBm (i : ι) : MeasurableSet (B i) :=
    (hmeas (q i) (R i)).diff (hmeas (q i) (4 * a i))
  have hEi : IntegrableOn h E gL.e6 := by
    apply (hint p 1 (by norm_num) g6x).mono_set
    intro x hx
    exact Metric.ball_subset_closedBall (by simpa only [bxk] using hx.1)
  have hAi (i : κ) : IntegrableOn h (A i) gL.e6 := by
    apply (hint (o i) (3*s i) (mul_nonneg (by norm_num) (hs i)) (gkL i)).mono_set
    intro x hx
    change dist (o i) x ∈ Icc _ _ at hx
    rw [Metric.mem_closedBall, dist_comm]
    linarith [hs i, hx.2]
  have hBi (i : ι) : IntegrableOn h (B i) gL.e6 := by
    apply (hint (q i) (3*r₀ i) (mul_nonneg (by norm_num) (hr₀ i).le) (fCF i)).mono_set
    intro x hx
    have hx' : dist (q i) x < R i := by
      simpa only [bxk, Metric.mem_ball, dist_comm] using hx.1
    rw [Metric.mem_closedBall, dist_comm]
    linarith [hR i, hr₀ i]
  have hTm (i : κ ⊕ ι) : MeasurableSet (T i) := by
    cases i with
    | inl i => exact hAm i
    | inr i => exact hBm i
  have hTi (i : κ ⊕ ι) : IntegrableOn h (T i) gL.e6 := by
    cases i with
    | inl i => exact hAi i
    | inr i => exact hBi i
  have hET : E ⊆ ⋃ i ∈ (Finset.univ : Finset (κ ⊕ ι)), T i := by
    intro x hx
    rcases hcover hx.1 with ho | hq
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ho
      exact mem_iUnion₂.mpr ⟨.inl i, Finset.mem_univ _, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      refine mem_iUnion₂.mpr ⟨.inr i, Finset.mem_univ _, hi, ?_⟩
      exact fun hb => hx.2 (mem_iUnion.mpr ⟨i, hb⟩)
  apply (Poincare.apI.fCG hEm
    Finset.univ T (fun i _ => hTm i) (fun _ => le_max_left _ _) hEi
    (fun i _ => hTi i) hET).trans
  rw [Fintype.sum_sum_type]
  have hord (i : κ) : (∫ x in A i, h x ∂gL.e6) ≤
      C₀ i + D₀ i * ∫ x in W, K x ∂gL.e6 := by
    apply (b8P i).trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (hD₀ i)
    exact setIntegral_mono_set hKi (Filter.Eventually.of_forall hKn)
      (Filter.Eventually.of_forall (gkM i))
  have aqb (i : ι) :=
    g.ss3 hc hf U hreg c (q i)
      hm (ha i) (hr₀ i) (hRn i) (hR i) (hC i) hd hL (fCF i)
      D W K hW hKi hKn (gkN i) (hbound i)
  calc
    _ ≤ (∑ i, (C₀ i + D₀ i * ∫ x in W, K x ∂gL.e6)) +
        ∑ i, (C i * r₀ i ^ d / (1 - (227 / 228 : ℝ) ^ d) +
          C i * (L : ℝ) * ∫ x in W, K x ∂gL.e6) :=
      add_le_add (Finset.sum_le_sum fun i _ => hord i)
        (Finset.sum_le_sum fun i _ => aqb i)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; ring
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
theorem stT
    {n : ℕ} {M : Type*} [Qb M]
    [Qf M] [Qg M] [T3Space M] [PreconnectedSpace M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hn : 0 < n) (hcomplete : mC g) (p : M)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (o : κ → M) (s C₀ : κ → ℝ)
    (q : ι → M) (a r₀ R C : ι → ℝ) {m : ℕ}
    (ha : ∀ i, 0 ≤ a i) (hr₀ : ∀ i, 0 < r₀ i)
    (hR : ∀ i, R i < 19 * r₀ i / 16) (hC : ∀ i, 0 ≤ C i) (hm : 1 ≤ m)
    (hcover : g.ball p 1 ⊆
      (⋃ i, {x : M | (g.edist (o i) x).toReal ∈ Icc (113 * s i / 96) (19 * s i / 16)}) ∪
        ⋃ i, g.ball (q i) (R i))
    (b8P : ∀ i,
      (∫ x in {x : M | (g.edist (o i) x).toReal ∈ Icc (113 * s i / 96) (19 * s i / 16)},
        max 0 (D.aF x) ∂g.e6) ≤ C₀ i)
    (hbound : ∀ i, ∀ r : ℝ, 0 < r → 2 * a i ≤ r → r ≤ r₀ i →
      (∫ x in {x : M | (g.edist (q i) x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)},
        max 0 (D.aF x) ∂g.e6) ≤ C i * r ^ m) :
    (∫ x in g.ball p 1 \ ⋃ i, g.ball (q i) (4 * a i),
      max 0 (D.aF x) ∂g.e6) ≤
        (∑ i, C₀ i) + ∑ i, C i * r₀ i ^ m / (1 - (227 / 228 : ℝ) ^ m) := by
  classical
  let : Qh M := { toNonempty := ⟨p⟩ }
  let := g.toMetricSpace
  let E := g.ball p 1 \ ⋃ i, g.ball (q i) (4 * a i)
  let A := fun i => {x : M | (g.edist (o i) x).toReal ∈
    Icc (113 * s i / 96) (19 * s i / 16)}
  let B := fun i => g.ball (q i) (R i) \ g.ball (q i) (4 * a i)
  let T : κ ⊕ ι → Set M := Sum.elim A B
  let h : M → ℝ := fun x => max 0 (D.aF x)
  have hmeas (x : M) (r : ℝ) : Qs (g.ball x r) := by
    rw [← g.toMetricSpace_ball]
    exact Metric.isOpen_ball.measurableSet
  have hcont : Qq h := continuous_const.max D.ayr
  have hEm : Qs E := (hmeas p 1).diff
    (MeasurableSet.iUnion (fun i => hmeas (q i) (4 * a i)))
  have hAm (i : κ) : Qs (A i) := by
    change MeasurableSet {x : M | dist (o i) x ∈ Icc _ _}
    exact (isClosed_Icc.preimage (continuous_const.dist continuous_id)).measurableSet
  have hBm (i : ι) : Qs (B i) :=
    (hmeas (q i) (R i)).diff (hmeas (q i) (4 * a i))
  have hEi : IntegrableOn h E g.e6 :=
    (g.cx5 hcomplete hcont p 1).mono_set sdiff_subset
  have hAi (i : κ) : IntegrableOn h (A i) g.e6 := by
    apply (g.cx5 hcomplete hcont (o i) (19 * s i / 16 + 1)).mono_set
    intro x hx
    rw [← g.toMetricSpace_ball, Metric.mem_ball, dist_comm]
    change dist (o i) x ∈ Icc _ _ at hx
    linarith only [hx.2]
  have hBi (i : ι) : IntegrableOn h (B i) g.e6 :=
    (g.cx5 hcomplete hcont (q i) (R i)).mono_set sdiff_subset
  have hTm (i : κ ⊕ ι) : Qs (T i) := by
    cases i with
    | inl i => exact hAm i
    | inr i => exact hBm i
  have hTi (i : κ ⊕ ι) : IntegrableOn h (T i) g.e6 := by
    cases i with
    | inl i => exact hAi i
    | inr i => exact hBi i
  have hET : E ⊆ ⋃ i ∈ (Finset.univ : Finset (κ ⊕ ι)), T i := by
    intro x hx
    rcases hcover hx.1 with ho | hq
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ho
      exact mem_iUnion₂.mpr ⟨.inl i, Finset.mem_univ _, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      refine mem_iUnion₂.mpr ⟨.inr i, Finset.mem_univ _, hi, ?_⟩
      exact fun hb => hx.2 (mem_iUnion.mpr ⟨i, hb⟩)
  apply (Poincare.apI.fCG hEm
    Finset.univ T (fun i _ => hTm i) (fun _ => le_max_left _ _) hEi
    (fun i _ => hTi i) hET).trans
  rw [Fintype.sum_sum_type]
  exact add_le_add
    (Finset.sum_le_sum fun i _ => b8P i)
    (Finset.sum_le_sum fun i _ =>
      D.stF
        hn hcomplete (q i) (ha i) (hr₀ i) (hR i) (hC i) hm (hbound i))
end PoincareMT.aO
namespace PoincareMT
theorem stU
    {n : ℕ} {M : ℕ → Type*}
    [∀ j, Qb (M j)] [∀ j, T3Space (M j)]
    [∀ j, Qf (M j)] [∀ j, Qg (M j)]
    [∀ j, Qc (Qa ℝ (Fin n)) (M j)]
    [∀ j, Qe (𝓡 n) ∞ (M j)] [∀ j, PreconnectedSpace (M j)]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ∀ j, RiemannianMetric n (M j)) (D : ∀ j, aO (g j))
    (p : ∀ j, M j) (o : ∀ j, κ → M j) (s C₀ : κ → ℝ)
    (q : ∀ j, ι → M j) (a : ℕ → ι → ℝ) (r₀ R C : ι → ℝ)
    (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m)
    (hcomplete : ∀ j, mC (g j))
    (hsec : ∀ j x (v w : Qd (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    {A : ℝ} (hA : 0 < A) (ha : ∀ j i, 0 ≤ a j i) (haA : ∀ j i, a j i ≤ A)
    (hr₀ : ∀ i, 0 < r₀ i) (hR : ∀ i, R i < 19 * r₀ i / 16)
    (hC : ∀ i, 0 ≤ C i)
    (ae3 : ∀ᶠ j in atTop,
      ((g j).ball (p j) 1 ⊆
        (⋃ i, {x : M j | ((g j).edist (o j i) x).toReal ∈
          Icc (113 * s i / 96) (19 * s i / 16)}) ∪
            ⋃ i, (g j).ball (q j i) (R i)) ∧
      (∀ i, (∫ x in {x : M j | ((g j).edist (o j i) x).toReal ∈
          Icc (113 * s i / 96) (19 * s i / 16)},
        max 0 ((D j).aF x) ∂(g j).e6) ≤ C₀ i) ∧
      (∀ i, ∀ r : ℝ, 0 < r → 2 * a j i ≤ r → r ≤ r₀ i →
        (∫ x in {x : M j | ((g j).edist (q j i) x).toReal ∈
            Icc (113 * r / 96) (19 * r / 16)},
          max 0 ((D j).aF x) ∂(g j).e6) ≤ C i * r ^ m))
    (abo : Tendsto (fun j => ∫ x in (g j).ball (p j) 1,
      (D j).aF x ∂(g j).e6) atTop atTop) :
    ∃ i : ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ j, 0 < a (φ j) i) ∧
      Tendsto (fun j => ∫ x in (g (φ j)).ball (q (φ j) i) (4 * a (φ j) i),
        (D (φ j)).aF x ∂(g (φ j)).e6) atTop atTop := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ae3
  let B := (∑ i, C₀ i) + ∑ i, C i * r₀ i ^ m / (1 - (227 / 228 : ℝ) ^ m)
  have abY (j : ℕ) :
      (∫ x in (g (j + J)).ball (p (j + J)) 1 \
          ⋃ i, (g (j + J)).ball (q (j + J) i) (4 * a (j + J) i),
        max 0 ((D (j + J)).aF x) ∂(g (j + J)).e6) ≤ B := by
    obtain ⟨hcov, hord, aqb⟩ := hJ (j + J) (by omega)
    exact (D (j + J)).stT
      hn (hcomplete (j + J)) (p (j + J)) (o (j + J)) s C₀
      (q (j + J)) (a (j + J)) r₀ R C (ha (j + J)) hr₀ hR hC hm hcov hord aqb
  have e8M : ∀ B : ℝ, ∃ j, B < ∫ x in (g (j + J)).ball (p (j + J)) 1,
      (D (j + J)).aF x ∂(g (j + J)).e6 := by
    intro B
    exact ((abo.comp (tendsto_add_atTop_nat J)).eventually (eventually_gt_atTop B)).exists
  obtain ⟨i, φ, hφ, hpos, hdiv⟩ :=
    stl
      (fun j => g (j + J)) (fun j => D (j + J)) (fun j => p (j + J))
      (fun j => q (j + J)) (fun j i => 4 * a (j + J) i)
      hn (show 0 < 4 * A by positivity)
      (fun j i => mul_le_mul_of_nonneg_left (haA (j + J) i) (by norm_num))
      (fun j => hcomplete (j + J)) (fun j => hsec (j + J)) B abY e8M
  refine ⟨i, fun j => φ j + J,
    fun x y hxy => Nat.add_lt_add_right (hφ hxy) J, ?_, hdiv⟩
  intro j
  linarith only [hpos j]
end PoincareMT
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff Poincare.Alexandrov Poincare.apI
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
private theorem nNo
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    (S : beS X Y) (u : ∀ j, (X j).carrier)
    (hu : Tendsto (fun j => dist (X j).base (u j)) atTop (𝓝 0)) :
    S.bj2 u Y.base := by
  change Tendsto (fun j => dist (S.left j (u j)) (S.right j Y.base)) atTop (𝓝 0)
  simpa only [← S.dL5, (S.bgE _).dist_eq, dist_comm] using hu
private theorem stv
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (hc : PoincareMT.mC g)
    (x y : M) :
    letI := g.toMetricSpace
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y := by
  obtain ⟨_, _, γ, _, h0, h1, hmin⟩ :=
    g.bzJ hc x y
  refine ⟨γ, h0, h1, ?_⟩
  intro s hs t ht
  change (g.edist (γ s) (γ t)).toReal = |s - t| * (g.edist x y).toReal
  rw [hmin s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
theorem jeF
    {n : ℕ} {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hcomplete : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (p q : ∀ j, M j)
    {V : axe.{u}} [ProperSpace V.carrier]
    (cX3 : aVe (fun j => (g j).toBasedMetricSpace (p j)) V)
    {σ aMd c aJv b ρ cap : ℝ}
    (hσ : 0 < σ)
    (hc : 0 ≤ c)
    (aec : aMd < c) (aeB : c < aJv)
    (hρ : 0 < ρ) (hρb : ρ < σ * b / 2) (bBN : b ≤ cap)
    (aLC : ∀ y : V.carrier, 0 < dist V.base y → dist V.base y ≤ b →
      aNs aJv V.base y)
    (B : V.carrier → ℝ)
    (hmax : ∀ x : V.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
      (∀ y : V.carrier, 0 < dist x y → dist x y < 2 * a →
        aNs aMd x y) → a ≤ B x)
    (cj4 : ∀ y : V.carrier, y ≠ V.base → σ * B y ≤ dist y V.base)
    (aV6 : ∀ j, ((g j).edist (p j) (q j)).toReal ≤ ρ)
    (cqL : ∀ j, letI := (g j).toMetricSpace
      aoR c b (q j) ≤ aoR c b (p j)) :
    Tendsto (fun j => letI := (g j).toMetricSpace; aoR c b (q j))
      atTop (𝓝 0) ∧
    Tendsto (fun j => ((g j).edist (p j) (q j)).toReal) atTop (𝓝 0) := by
  classical
  let (j : ℕ) : MetricSpace (M j) := (g j).toMetricSpace
  let (j : ℕ) : ProperSpace (M j) := (g j).a0j (hcomplete j)
  have hb : 0 < b :=
    pos_of_mul_pos_right (by linarith only [hρ, hρb] : 0 < σ * b) hσ.le
  let L₀ : ℝ := ρ + 2 * b + 1
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  have hρL : ρ < L₀ := by dsimp [L₀]; linarith only [hb]
  obtain ⟨δ₀, hδ₀, cqN, fCL⟩ := cX3 L₀ hL₀
  let A₀ : ℕ → aIy.{u} := fun j =>
    asB ((g j).toBasedMetricSpace (p j)) (L₀ + δ₀ j) (cqN j)
  let V₀ : aIy.{u} := asB V L₀ hL₀
  let S₀ := fCM A₀ V₀ fCL
  have stw : S₀.bj2 (fun j => (A₀ j).base) V₀.base :=
    nNo S₀ (fun j => (A₀ j).base)
      (by
        change Tendsto (fun j => dist (A₀ j).base (A₀ j).base) atTop (𝓝 0)
        simpa only [dist_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have g6y : dist V.base V₀.base.val + 2 * b < L₀ := by
    change dist V.base V.base + 2 * b < L₀
    simp only [dist_self, zero_add]
    dsimp [L₀]
    linarith only [hρ]
  have hpzero : Tendsto (fun j => aoR c b (p j)) atTop (𝓝 0) :=
    kGN g D hcomplete hsec p
      hL₀ δ₀ hδ₀ cqN S₀ (fun j => (A₀ j).base) V₀.base stw hb aeB
      g6y aLC
  have ajO : Tendsto (fun j => aoR c b (q j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => djB c b (q j)) cqL hpzero
  let q₀ : ∀ j, (A₀ j).carrier := fun j =>
    if h : dist (q j) (p j) < L₀ + δ₀ j then ⟨q j, h⟩ else (A₀ j).base
  have nNp : ∀ᶠ j in atTop, (q₀ j).val = q j := by
    filter_upwards [hδ₀.eventually_const_lt (show ρ - L₀ < 0 by linarith)] with j hj
    have lU : dist (q j) (p j) < L₀ + δ₀ j := by
      rw [dist_comm]
      change ((g j).edist (p j) (q j)).toReal < _
      linarith only [aV6 j, hj]
    simp only [q₀, dif_pos lU]
  have stz (j : ℕ) :
      dist ((g j).toBasedMetricSpace (p j)).base (q₀ j).val ≤ ρ := by
    dsimp only [q₀]
    split_ifs
    · exact aV6 j
    · change dist (p j) (p j) ≤ ρ
      simpa only [dist_self] using hρ.le
  have stA : Tendsto (fun j => aoR c b (q₀ j).val) atTop (𝓝 0) :=
    ajO.congr' (by filter_upwards [nNp] with j hj; rw [hj])
  let : ∀ j, ProperSpace ((g j).toBasedMetricSpace (p j)).carrier :=
    fun j => (g j).a0j (hcomplete j)
  have stB : Tendsto (fun j => dist (p j) (q₀ j).val) atTop (𝓝 0) :=
    ssF hσ hL₀ hρ hρb bBN
      (by dsimp [L₀]; linarith only [hb])
      δ₀ hδ₀ cqN S₀ q₀ stz hc aec B hmax cj4 stA
  have hpq : Tendsto (fun j => dist (p j) (q j)) atTop (𝓝 0) :=
    stB.congr' (by filter_upwards [nNp] with j hj; rw [hj])
  exact ⟨ajO, hpq⟩
theorem ssT
    {n : ℕ} {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hcomplete : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (p q : ∀ j, M j)
    {V Y : axe.{u}} [ProperSpace V.carrier] [ProperSpace Y.carrier]
    (cX3 : aVe (fun j => (g j).toBasedMetricSpace (p j)) V)
    {σ θ aMd c aJv b ρ cap : ℝ}
    (hσ : 0 < σ)
    (hθ : 0 < θ) (bN7 : θ < Real.pi / 2)
    (hc : 0 ≤ c) (hcθ : c < Real.cos (2 * θ))
    (aec : aMd < c) (aeB : c < aJv)
    (hρ : 0 < ρ) (hρb : ρ < σ * b / 2) (bBN : b ≤ cap)
    (aLC : ∀ y : V.carrier, 0 < dist V.base y → dist V.base y ≤ b →
      aNs aJv V.base y)
    (B : V.carrier → ℝ)
    (hmax : ∀ x : V.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
      (∀ y : V.carrier, 0 < dist x y → dist x y < 2 * a →
        aNs aMd x y) → a ≤ B x)
    (cj4 : ∀ y : V.carrier, y ≠ V.base → σ * B y ≤ dist y V.base)
    (aV6 : ∀ j, ((g j).edist (p j) (q j)).toReal ≤ ρ)
    (cqL : ∀ j, letI := (g j).toMetricSpace
      aoR c b (q j) ≤ aoR c b (p j))
    (aKC : ∀ j, letI := (g j).toMetricSpace
      ∀ z : M j, dist (p j) z ≤ ρ →
        aoR c b (q j) ≤ 2 * aoR c b z)
    (κ : ℝ) (hκ : 0 < κ)
    (t : ℕ → ℝ)
    (ht : ∀ j, 0 < t j)
    (kGU : ∀ j, t j = κ * (letI := (g j).toMetricSpace; aoR c b (q j)))
    {Z : ℕ → axe.{u}}
    (F : ∀ j, M j ≃ (Z j).carrier)
    (djD : ∀ j, F j (q j) = (Z j).base)
    (jg : ∀ j (x y : M j),
      ((g j).edist x y).toReal = t j * dist (F j x) (F j y))
    (fCJ : aVe Z Y) :
    Tendsto t atTop (𝓝 0) ∧ (∀ᶠ j in atTop, t j ≤ 1) ∧
    (∀ k : ℕ, bEv θ V.base k →
      ∀ y : Y.carrier, bEv θ y (k + 1)) ∧
    (∀ NV NY : ℕ, bdk V.carrier θ NV →
      bdk Y.carrier θ NY →
        cF0 V.carrier θ < cF0 Y.carrier θ) := by
  classical
  let (j : ℕ) : MetricSpace (M j) := (g j).toMetricSpace
  let (j : ℕ) : ProperSpace (M j) := (g j).a0j (hcomplete j)
  have hb : 0 < b :=
    pos_of_mul_pos_right (by linarith only [hρ, hρb] : 0 < σ * b) hσ.le
  let L₀ : ℝ := ρ + 2 * b + 1
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  obtain ⟨δ₀, hδ₀, cqN, fCL⟩ := cX3 L₀ hL₀
  let A₀ : ℕ → aIy.{u} := fun j =>
    asB ((g j).toBasedMetricSpace (p j)) (L₀ + δ₀ j) (cqN j)
  let V₀ : aIy.{u} := asB V L₀ hL₀
  let S₀ := fCM A₀ V₀ fCL
  have g6y : dist V.base V₀.base.val + 2 * b < L₀ := by
    change dist V.base V.base + 2 * b < L₀
    simp only [dist_self, zero_add]
    dsimp [L₀]
    linarith only [hρ]
  obtain ⟨ajO, hpq⟩ := jeF
    g D hcomplete hsec p q cX3 hσ hc aec aeB hρ hρb bBN
    aLC B hmax cj4 aV6 cqL
  change Tendsto (fun j => dist (p j) (q j)) atTop (𝓝 0) at hpq
  have aBR : Tendsto t atTop (𝓝 0) := by
    simpa only [← kGU, mul_zero] using ajO.const_mul κ
  have hgrowth : ∀ k : ℕ, bEv θ V.base k →
      ∀ y : Y.carrier, bEv θ y (k + 1) := by
    intro k hold y₀
    let L : ℝ := dist Y.base y₀ + 1
    have hL : 0 < L := by dsimp [L]; positivity
    have stC : y₀ ∈ Metric.ball Y.base L := by
      change dist y₀ Y.base < dist Y.base y₀ + 1
      rw [dist_comm]
      linarith
    let Y₀ : aIy.{u} := asB Y L hL
    let u₀ : Y₀.carrier := ⟨y₀, stC⟩
    obtain ⟨δ, hδ, hpos, hconv⟩ := fCJ L hL
    let A : ℕ → aIy.{u} := fun j =>
      asB (Z j) (L + δ j) (hpos j)
    let S := fCM A Y₀ hconv
    have hcompact : IsCompact (Metric.closedBall Y₀.base (L / 2)) :=
      g6s Y hL Y₀.base
        (by change dist Y.base Y.base + L / 2 < L; simp only [dist_self, zero_add]; linarith)
    obtain ⟨f, hf, _⟩ := e8I S
      (ρ := 0) (σ := L / 2) (half_pos hL) hcompact
      (fun j => (A j).base) (fun j => by simp)
    let u : ∀ j, (A j).carrier := fun j => f j u₀
    have hu : S.bj2 u u₀ := hf u₀
    let z : ∀ j, M j := fun j => (F j).symm (u j).val
    have hFz (j : ℕ) : F j (z j) = (u j).val := (F j).apply_symm_apply _
    have hqz : Tendsto (fun j => dist (q j) (z j)) atTop (𝓝 0) := by
      have hprod := aBR.mul (S.e8G u u₀ hu)
      simp only [zero_mul] at hprod
      convert hprod using 1
      funext j
      change ((g j).edist (q j) (z j)).toReal = t j * dist (Z j).base (u j).val
      rw [jg, djD, hFz]
    have hpz : Tendsto (fun j => dist (p j) (z j)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun j => dist_triangle (p j) (q j) (z j))
        (by simpa only [add_zero] using hpq.add hqz)
    have kGP : ∀ᶠ j in atTop, z j ∈ Metric.closedBall (p j) ρ :=
      nMZ p q z hρ hpq hqz
    have a9M : ∀ᶠ j in atTop, dist (z j) (p j) < L₀ + δ₀ j := by
      filter_upwards [hpz.eventually_lt_const (half_pos hL₀),
        hδ₀.eventually_const_lt (show -L₀ / 2 < 0 by linarith)] with j hj hk
      rw [dist_comm]
      linarith only [hj, hk]
    obtain ⟨φ, hφ, kGQ⟩ := Filter.extraction_of_frequently_atTop a9M.frequently
    have bZB : Tendsto φ atTop atTop := hφ.tendsto_atTop
    let v : ∀ j, (A₀ (φ j)).carrier := fun j => ⟨z (φ j), kGQ j⟩
    have hv : (S₀.comp φ bZB).bj2 v V₀.base :=
      nNo (S₀.comp φ bZB) v (hpz.comp bZB)
    have hazero : Tendsto (fun j => aoR c b (z (φ j))) atTop (𝓝 0) :=
      kGN
        (fun j => g (φ j)) (fun j => D (φ j)) (fun j => hcomplete (φ j))
        (fun j => hsec (φ j)) (fun j => p (φ j))
        hL₀ (fun j => δ₀ (φ j)) (hδ₀.comp bZB) (fun j => cqN (φ j))
        (S₀.comp φ bZB) v V₀.base hv hb aeB g6y aLC
    have iJ : ∀ᶠ j in atTop,
        aoR c b (q (φ j)) ≤ 2 * aoR c b (z (φ j)) := by
      filter_upwards [bZB.eventually kGP] with j hj
      exact aKC (φ j) (z (φ j)) (by simpa only [Metric.mem_closedBall, dist_comm] using hj)
    obtain ⟨w, _, hw, ara⟩ := nM0 c b
      (fun j => q (φ j)) (fun j => z (φ j))
      (Eventually.of_forall (fun j => (mul_pos_iff_of_pos_left hκ).mp
        (by rw [← kGU]; exact ht (φ j)))) iJ hazero
    let X : ℕ → axe.{u} := fun j =>
      (g (φ j)).toBasedMetricSpace (z (φ j))
    have hX (j : ℕ) : bsn (X j).carrier :=
      (g (φ j)).kGR
        (D (φ j)) (hcomplete (φ j)) (hsec (φ j))
    have ow (j : ℕ) (x y : (X j).carrier) :
        ∃ γ : ℝ → (X j).carrier, γ 0 = x ∧ γ 1 = y ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (γ s) (γ t) = |s - t| * dist x y :=
      stv (g (φ j)) (hcomplete (φ j)) x y
    apply nNl (X := X)
      (Z := fun j => Z (φ j)) hL₀ (S₀.comp φ bZB)
      (fun _ a => a.val) (fun _ => by intro x y; rfl)
      v V₀.base hv (fun _ => rfl)
      hL (fun j => δ (φ j)) (hδ.comp bZB) (fun j => hpos (φ j))
      (S.comp φ bZB) (fun j => u (φ j)) u₀ (hu.comp φ bZB)
      hX ow (fun j => t (φ j)) (fun j => ht (φ j)) (aBR.comp bZB)
      (fun j => F (φ j)) (fun j => hFz (φ j))
      (fun j x y => jg (φ j) x y)
      hθ bN7 hc hcθ (show 0 < 1 / (4 * κ) by positivity)
      hold w ara
    · filter_upwards [hw] with j hj
      change 1 / (4 * κ) * t (φ j) ≤ dist (z (φ j)) (w j)
      rw [kGU]
      have heq : 1 / (4 * κ) * (κ * aoR c b (q (φ j))) =
          aoR c b (q (φ j)) / 4 := by field_simp
      rw [heq]
      exact hj.1.le
    · filter_upwards [hw] with j hj
      exact hj.2.2
  refine ⟨aBR, ?_, hgrowth, ?_⟩
  · filter_upwards [aBR.eventually_lt_const zero_lt_one] with j hj
    exact hj.le
  · intro NV NY eHe dL4
    let : Nonempty V.carrier := ⟨V.base⟩
    let : Nonempty Y.carrier := ⟨Y.base⟩
    have hold := (gkT eHe V.base).1.mono
      ((jeD eHe).2.1 V.base)
    obtain ⟨y, hy⟩ := (jeD dL4).1
    have hlt := (hgrowth _ hold y).stD dL4
    rwa [hy] at hlt
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
theorem ss5
    {n : ℕ} {M : Type*} [Qb M]
    [Qf M] [Qg M] [T3Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {s t : Set M} (hs : Qs s) (hst : s ⊆ t) {K : M → ℝ}
    (hK : ∀ x, 0 ≤ K x)
    (hsec : ∀ x ∈ s, ∀ v w : Qd (𝓡 n) x,
      -K x ≤ D.oH x v w)
    (hR : IntegrableOn D.aF s g.e6)
    (hKi : IntegrableOn K t g.e6) :
    (∫ x in s, max 0 (D.aF x) ∂g.e6) /
        (1 + ∫ x in t, K x ∂g.e6) ≤
      (∫ x in s, D.aF x ∂g.e6) /
        (1 + ∫ x in t, K x ∂g.e6) + (n : ℝ) ^ 2 := by
  have hI : 0 ≤ ∫ x in t, K x ∂g.e6 := integral_nonneg hK
  have hp : 0 < 1 + ∫ x in t, K x ∂g.e6 := by linarith
  have hb := D.ss6 hs
    (fun x _ => hK x) hsec hR (hKi.mono_set hst)
  have hi := setIntegral_mono_set hKi (Filter.Eventually.of_forall hK)
    (Filter.Eventually.of_forall hst)
  change (∫ x in s, K x ∂g.e6) ≤ _ at hi
  have hc := mul_le_mul_of_nonneg_left hi (sq_nonneg (n : ℝ))
  apply (div_le_iff₀ hp).mpr
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith [sq_nonneg (n : ℝ)]
end PoincareMT.aO
namespace PoincareMT
end PoincareMT
end
end
section
noncomputable section
open Set Function TopologicalSpace PoincareMT
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
theorem PoincareMT.RiemannianMetric.svc
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + k))) M]
    [IsManifold (𝓡 (m + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m + k) M) (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hn : 1 ≤ m+k)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m+k)) x), -1 ≤ D.oH x v w)
    (f h : Fin k → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (h i))
    (U : Opens M) {δ H : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (256 * ((k : ℝ) + 1) ^ 2)) (bRP : 0 ≤ H)
    (hunit : ∀ x ∈ U, ∀ i,
      g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (g.gradient (h i) x) ≤ 1)
    (atY : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (g.gradient (h i) x) ≤ -1 + 2 * δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ ∧
      |g.inner x (g.gradient (h i) x) (g.gradient (f j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0)
    {r η : ℝ} (hr : 0 < r) (a9N : r ≤ 1/2) (hη : 0 < η)
    (hH : ∀ x ∈ U, ∀ i w,
      D.k8 (f i) x w w ≤ (H/r) * g.inner x w w ∧
      D.k8 (h i) x w w ≤ (H/r) * g.inner x w w) (p : M) :
    let ρ := min 1 (η/80)
    let A := 9 * Real.exp (256*H*ρ)
    let q := ρ / (4*A^k)
    let N := ⌈PoincareMT.RiemannianMetric.akE (m+k) 1 3 /
      PoincareMT.RiemannianMetric.akE (m+k) 1 (q/2)⌉₊
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
        (∀ x ∈ U, F x = c → x ∈ g.ball p (2*r)) →
        (∀ x ∈ U, F x = c → ∀ z,
          g.edist x z ≤ ENNReal.ofReal (η*r) → z ∈ U) →
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := m) hF U hreg c
        letI := akU (m := m) hF U hreg c
        let L := afj F U c
        let gL := g.aoz hF U hreg c
        IsCompact (Set.univ : Set L) ∧ PoincareMT.mC gL ∧
          Finite (ConnectedComponents L) ∧ Nat.card (ConnectedComponents L) ≤ N ∧
          ∀ x y : L, y ∈ connectedComponent x →
            gL.edist x y ≤ ENNReal.ofReal ((N:ℝ)*ρ*r) := by
  classical
  let F := fun y i => f i y
  let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F := contMDiff_pi_space.mpr hf
  let ρ := min 1 (η/80)
  let A := 9*Real.exp (256*H*ρ)
  let q := ρ/(4*A^k)
  let N := ⌈RiemannianMetric.akE (m+k) 1 3 /
    RiemannianMetric.akE (m+k) 1 (q/2)⌉₊
  have hρ : 0<ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ≤1 := min_le_left _ _
  have hρη : 80*ρ≤η := by
    have hh := min_le_right (1:ℝ) (η/80)
    dsimp only [ρ] at *
    linarith
  let a : ℝ := ((2*r)^2)⁻¹
  have ha : 0<a := by dsimp [a]; positivity
  let G := ac3 g a ha
  let DS := asA g D a ha
  let f' := fun i x => Real.sqrt a*f i x
  let h' := fun i x => Real.sqrt a*h i x
  let F' := fun x i => f' i x
  have hf' : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (f' i) :=
    fun i => contMDiff_const.mul (hf i)
  have hh' : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (h' i) :=
    fun i => contMDiff_const.mul (hh i)
  have hF' : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F' :=
    contMDiff_pi_space.mpr hf'
  have yT : Real.sqrt a=(2*r)⁻¹ := by
    dsimp [a]
    rw [Real.sqrt_inv,Real.sqrt_sq (by positivity)]
  have gk3 : 0<Real.sqrt a := Real.sqrt_pos.mpr ha
  have jg : (H/r)/Real.sqrt a=2*H := by
    rw [yT]
    field_simp
  have cX2 : ∀ x (v w:TangentSpace (𝓡 (m+k)) x),
      -1≤DS.oH x v w := by
    intro x v w
    rw [cN6]
    dsimp [a]
    rw [inv_inv]
    have he := mul_le_mul_of_nonneg_left (hsec x v w) (sq_nonneg (2*r))
    nlinarith
  have svd : ∀ x∈U, ∀ i,
      G.cV x (G.gradient (f' i) x)≤1 ∧
      G.cV x (G.gradient (h' i) x)≤1 := by
    intro x hx i
    simpa only [G,f',h',jeW] using hunit x hx i
  have g6N : ∀ x∈U, ∀ i,
      G.inner x (G.gradient (f' i) x) (G.gradient (h' i) x)≤ -1+2*δ := by
    intro x hx i
    simpa only [G,f',h',fCR] using atY x hx i
  have sve : ∀ x∈U, ∀ i j, i≠j →
      |G.inner x (G.gradient (f' i) x) (G.gradient (f' j) x)|≤δ ∧
      |G.inner x (G.gradient (h' i) x) (G.gradient (f' j) x)|≤δ := by
    intro x hx i j hij
    simpa only [G,f',h',fCR] using mD x hx i j hij
  have svf : ∀ x∈U, ∀ i j, i≠j →
      G.inner x (G.gradient (f' i) x) (G.gradient (f' j) x)≤0 := by
    intro x hx i j hij
    simpa only [G,f',h',fCR] using aJw x hx i j hij
  have hHG : ∀ x∈U, ∀ i w,
      DS.k8 (f' i) x w w≤(2*H)*G.inner x w w ∧
      DS.k8 (h' i) x w w≤(2*H)*G.inner x w w := by
    intro x hx i w
    exact ⟨by simpa only [jg] using
      gk4      g D a ha (f i) x w (H/r) (hH x hx i w).1,
      by simpa only [jg] using
        gk4 g D a ha (h i) x w (H/r) (hH x hx i w).2⟩
  obtain ⟨g6O,svh⟩ := G.svi DS
    (cj3 g a ha hc) hn cX2 f' h' hf' hh' U hδ cQ
    (show 0≤2*H by positivity) svd g6N sve svf hHG p hρ hρ1
  obtain ⟨hreg,_⟩ := g.kHc D hc
    f h hf hh U hδ cQ (show 0≤H/r by positivity) hunit atY
    mD aJw hH hr
  refine ⟨hreg,?_⟩
  intro c lU adr
  let c' : Fin k → ℝ := fun i => Real.sqrt a*c i
  have heq (x:M) : F' x=c' ↔ F x=c := by
    constructor
    · intro hh
      funext i
      exact mul_left_cancel₀ gk3.ne' (congrFun hh i)
    · intro hh
      funext i
      exact congrArg (fun z => Real.sqrt a*z) (congrFun hh i)
  have g6P : ∀ x∈U, F' x=c' → x∈G.ball p 1 := by
    intro x hx hfx
    rw [d2v,yT]
    simpa only [div_inv_eq_mul,one_mul] using lU x hx ((heq x).mp hfx)
  have g6w : ∀ x∈U, F' x=c' → ∀ y,
      G.edist x y≤ENNReal.ofReal (40*ρ) → y∈U := by
    intro x hx hfx y hy
    apply adr x hx ((heq x).mp hfx) y
    have hb := mul_le_mul' (le_refl (ENNReal.ofReal (2*r))) hy
    rw [beT,yT,←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤2*r),
      mul_inv_cancel₀ (by positivity : 2*r≠0),ENNReal.ofReal_one,one_mul,
      ←ENNReal.ofReal_mul (by positivity : 0≤2*r)] at hb
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k)))=m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg c
  let := akU (m := m) hF U hreg c
  let := ajb (m := m) hF' U g6O c'
  let := akU (m := m) hF' U g6O c'
  let L := afj F U c
  let L' := afj F' U c'
  let gL := g.aoz hF U hreg c
  let gL' := G.aoz hF' U g6O c'
  have he (x:M) : (x∈U ∧ F x=c) ↔ (x∈U ∧ F' x=c') :=
    and_congr_right fun _ => (heq x).symm
  let e := eG4 (m := m) hF hF' hreg g6O he
  obtain ⟨bBP,_,cyb,hcard',jeX⟩ := svh c' g6P g6w
  have hN : ⌈RiemannianMetric.akE (m+k) 1 3 /
      RiemannianMetric.akE (m+k) 1
        ((ρ/(4*(9*Real.exp (128*(2*H)*ρ))^k))/2)⌉₊=N := by
    dsimp only [N,q,A]
    rw [show 128*(2*H)*ρ=256*H*ρ by ring]
  rw [hN] at hcard' jeX
  let : CompactSpace L' := isCompact_univ_iff.mp bBP
  have hcompact : IsCompact (Set.univ : Set L) := by
    have hh := isCompact_range e.symm.contMDiff.continuous
    rwa [(show Surjective (e.symm : L' → L) from e.symm.surjective).range_eq] at hh
  let : CompactSpace L := isCompact_univ_iff.mp hcompact
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : L → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : L → Type _) :=
    ⟨⟨gL.inner,gL.toContinuousRiemannianMetric.continuous,fun _ _ _ => rfl⟩⟩
  let : EMetricSpace L := EMetricSpace.ofRiemannianMetric (𝓡 m) L
  have hcomplete : mC gL := by
    change CompleteSpace L
    infer_instance
  have hsurj := e.symm.contMDiff.continuous.connectedComponentsMap_surjective e.symm.surjective
  let := cyb
  have hfinite : Finite (ConnectedComponents L) := Finite.of_surjective _ hsurj
  have hcard : Nat.card (ConnectedComponents L)≤N :=
    (Nat.card_le_card_of_surjective _ hsurj).trans hcard'
  refine ⟨hcompact,hcomplete,hfinite,hcard,?_⟩
  intro x y hxy
  have hd := jeX (e x) (e y) (e.contMDiff.continuous.mapsTo_connectedComponent x hxy)
  have a49 := nNT hF hF' hreg g6O he G x y
  have hs : (G.aoz hF U hreg c).edist x y =
      ENNReal.ofReal (Real.sqrt a)*gL.edist x y :=
    beT gL a ha x y
  change gL'.edist (e x) (e y)=_ at a49
  rw [a49,hs,yT] at hd
  have hb := mul_le_mul' (le_refl (ENNReal.ofReal (2*r))) hd
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤2*r),
    mul_inv_cancel₀ (by positivity : 2*r≠0),ENNReal.ofReal_one,one_mul,
    ←ENNReal.ofReal_mul (by positivity : 0≤2*r)] at hb
  rw [show 2*r*((N:ℝ)*ρ/2)=(N:ℝ)*ρ*r by ring] at hb
  exact hb
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
def d2H (n : ℕ) : ℝ :=
  96 * axf (n + 1) * 2 ^ (n + 1) * Real.exp (57 * (n : ℝ))
theorem su8 (n : ℕ) : 0 < d2H n := by
  unfold d2H
  positivity [bzK (n + 1)]
private theorem svb (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    akE (n + 1) 1 (2 * r) ≤
      axf (n + 1) * 2 ^ (n + 1) *
        Real.exp (2 * (n : ℝ)) * r ^ (n + 1) := by
  have h := jeP (n := n + 1) (κ := 1)
    zero_le_one (by positivity : 0 ≤ 2 * r)
  rw [c7h (by omega : 1 ≤ n + 1)] at h
  simp only [Nat.add_sub_cancel, Real.sqrt_one, one_mul] at h
  calc
    _ ≤ axf (n + 1) * (2 * r) ^ (n + 1) *
        Real.exp ((n : ℝ) * (2 * r)) := h
    _ ≤ axf (n + 1) * (2 * r) ^ (n + 1) *
        Real.exp (2 * (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
      exact mul_nonneg (cF1 _) (pow_nonneg (by positivity) _)
    _ = _ := by rw [mul_pow]; ring
theorem su7 (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    2 * akE (n + 1) 1 (2 * r) / (7 * r / 6 - 55 * r / 48) *
        Real.exp (((n : ℝ) * (5 / r) / ((1 : ℝ) / 4) ^ 2) *
          (11 * r / 6 - 55 * r / 48)) ≤ d2H n * r ^ n := by
  have cya : ((n : ℝ) * (5 / r) / ((1 : ℝ) / 4) ^ 2) *
      (11 * r / 6 - 55 * r / 48) = 55 * n := by
    field_simp
    ring
  have aqD : 2 * akE (n + 1) 1 (2 * r) /
      (7 * r / 6 - 55 * r / 48) = 96 * akE (n + 1) 1 (2 * r) / r := by
    field_simp
    ring
  rw [cya, aqD]
  calc
    _ ≤ 96 * (axf (n + 1) * 2 ^ (n + 1) *
        Real.exp (2 * (n : ℝ)) * r ^ (n + 1)) / r * Real.exp (55 * n) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (svb n hr hr1) (by norm_num)) hr.le)
        (Real.exp_pos _).le
    _ = _ := by
      unfold d2H
      rw [show (57 : ℝ) * n = 2 * n + 55 * n by ring, Real.exp_add, pow_succ]
      field_simp
      ring
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
private theorem nNK {r δ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (bOb : δ ≤ 1 / 4) :
    (4 / (3 * (r / 2 - δ * r / 1024)) +
      (3 * r + δ * r / 1024) / 4 + δ / 8) * r ≤ 5 := by
  have hT : δ * r / 1024 ≤ r / 64 := by
    nlinarith [mul_le_mul_of_nonneg_right bOb hr.le]
  have hden : 0 < 3 * (r / 2 - δ * r / 1024) := by linarith
  have fO : 4 / (3 * (r / 2 - δ * r / 1024)) * r ≤ 3 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hsq : r ^ 2 ≤ 1 := by nlinarith
  have kJ : (3 * r + δ * r / 1024) / 4 * r ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hT hr.le]
  have hη : δ / 8 * r ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right bOb hr.le]
  nlinarith only [fO, kJ, hη]
private theorem suK {r δ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (bOb : δ ≤ 1 / 4) :
    let T := δ * r / 1024
    let ε := δ ^ 2 * r / 1048576
    let H := 4 / (3 * (r / 2 - T)) + (3 * r + T) / 4 + δ / 8
    ε < r / 8 ∧ 2 * ε / T + H * T / 2 < 1 - δ / 8 ∧
      (1 - δ) * (1 + δ / 8) ≤ 1 - δ / 8 - 2 * ε / T - H * T / 2 := by
  let T := δ * r / 1024
  let ε := δ ^ 2 * r / 1048576
  let H := 4 / (3 * (r / 2 - T)) + (3 * r + T) / 4 + δ / 8
  have hH : H * r ≤ 5 := nNK hr hr1 hδ bOb
  have yJ : 2 * ε / T = δ / 512 := by
    dsimp only [ε, T]
    field_simp
    ring
  have hHT : H * T / 2 ≤ 5 * δ / 2048 := by
    have h := mul_le_mul_of_nonneg_right hH hδ.le
    dsimp only [T]
    nlinarith only [h]
  have bdl : 2 * ε / T + H * T / 2 ≤ 9 * δ / 2048 := by
    rw [yJ]
    linarith
  have hε : ε < r / 8 := by
    have hsq : δ ^ 2 ≤ 1 / 16 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hsq hr.le
    dsimp only [ε]
    nlinarith only [h, hr]
  exact ⟨hε, by change 2 * ε / T + H * T / 2 < _; linarith,
    by change (1 - δ) * (1 + δ / 8) ≤ 1 - δ / 8 - 2 * ε / T - H * T / 2
       nlinarith [sq_nonneg δ]⟩
theorem suL
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      -1 ≤ D.oH x v w)
    (p : M) {r δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hδ : 0 < δ) (bOb : δ ≤ 1 / 4)
    (aLC : ∀ y : M, r / 2 < (g.edist p y).toReal →
      (g.edist p y).toReal < 3 * r → ∀ s : ℝ, 0 < s →
        ∃ z : M, (g.edist y z).toReal < s ∧
          (1 - δ / 8) * (g.edist y z).toReal <
            (g.edist p z).toReal - (g.edist p y).toReal) :
    let τ := 1 / (1 + δ / 8)
    let ε := δ ^ 2 * r / 1048576
    let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      IsProperMap (I.restrictPreimage f) ∧
      (∀ x : M, f x ∈ I → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      (∀ x : M, f x ∈ I →
        r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r) ∧
      ∀ x : M, r < (g.edist p x).toReal → (g.edist p x).toReal < 2 * r →
        |f x - τ * (g.edist p x).toReal| ≤ τ * ε ∧
        1 - δ ≤ g.cV x (D.gradient f x) ∧
        g.cV x (D.gradient f x) ≤ 1 ∧
        ∀ v : TangentSpace (𝓡 n) x,
          D.k8 f x v v ≤ (5 / r) * g.inner x v v := by
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  let T := δ * r / 1024
  let ε := δ ^ 2 * r / 1048576
  let η := δ / 8
  let H := 4 / (3 * (r / 2 - T)) + (3 * r + T) / 4 + η
  let L := 1 - δ / 8 - 2 * ε / T - H * T / 2
  let τ := 1 / (1 + δ / 8)
  have hT : 0 < T := by dsimp only [T]; positivity
  have dL7 : T ≤ r / 64 := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_right bOb hr.le]
  have hTr : T < r / 2 := by linarith
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hH : H * r ≤ 5 := nNK hr hr1 hδ bOb
  have a8C : 0 < H := by dsimp only [H]; positivity
  have bEw : H ≤ 5 / r := (le_div_iff₀ hr).mpr hH
  have hden : 0 < 1 + δ / 8 := by positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have kG6 : τ ≤ 1 := by
    dsimp only [τ]
    exact (div_le_one hden).mpr (by linarith)
  have bdl := suK hr hr1 hδ bOb
  change ε < r / 8 ∧ 2 * ε / T + H * T / 2 < 1 - δ / 8 ∧
    (1 - δ) * (1 + δ / 8) ≤ L at bdl
  have jG : 1 - δ ≤ τ * L := by
    dsimp only [τ]
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hden).mpr bdl.2.2
  obtain ⟨f, hf, kZ, _, sW, hbounds⟩ :=
    g.suM D hc (K := 1)
      zero_le_one hsec p (r₀ := r / 2) (r₁ := r) (R₀ := 2 * r) (R₁ := 3 * r)
      (T := T) (ε := ε) (η := η) (c := 1 - δ / 8)
      (a := 9 * r / 8) (b := 15 * r / 8)
      hT hTr (by linarith) (by linarith) (by linarith) hε hη
      (by linarith) (by positivity) (by linarith) (by linarith [bdl.1])
      (by linarith [bdl.1]) (by simpa only [one_mul] using bdl.2.1)
      (fun y hy hy' => aLC y (by linarith) (by linarith))
  let F := fun x => τ * f x
  have hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F := contMDiff_const.mul hf
  have oR (x : M) : D.gradient F x = τ • D.gradient f x := by
    apply (g.akx x).injective
    ext v
    rw [D.aha, bsq]
    simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
  have hnorm (x : M) :
      g.cV x (D.gradient F x) = τ * g.cV x (D.gradient f x) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rw [oR]
    change ‖τ • D.gradient f x‖ = τ * ‖D.gradient f x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
  let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
  have b4n (x : M) (hx : F x ∈ I) :
      r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r := by
    apply sW x
    simpa only [F, I, mem_Ioo, mul_lt_mul_iff_right₀ hτ] using hx
  have nNL (x : M) (hx : r < (g.edist p x).toReal)
      (hx' : (g.edist p x).toReal < 2 * r) :
      |F x - τ * (g.edist p x).toReal| ≤ τ * ε ∧
      1 - δ ≤ g.cV x (D.gradient F x) ∧
      g.cV x (D.gradient F x) ≤ 1 ∧
      ∀ v : TangentSpace (𝓡 n) x,
        D.k8 F x v v ≤ (5 / r) * g.inner x v v := by
    obtain ⟨hvalue, nW, apz, agQ⟩ := hbounds x hx hx'
    simp only [one_mul] at nW agQ
    change L ≤ g.cV x (D.gradient f x) at nW
    refine ⟨?_, ?_, ?_, ?_⟩
    · change |τ * f x - τ * (g.edist p x).toReal| ≤ τ * ε
      rw [← mul_sub, abs_mul, abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left hvalue hτ.le
    · rw [hnorm]
      exact jG.trans (mul_le_mul_of_nonneg_left nW hτ.le)
    · rw [hnorm]
      calc
        _ ≤ τ * (1 + η) := mul_le_mul_of_nonneg_left apz hτ.le
        _ = 1 := by dsimp only [τ, η]; field_simp
    · intro v
      change D.k8 (fun y => τ * f y) x v v ≤ _
      rw [D.ceg]
      have hv : 0 ≤ g.inner x v v := by
        let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
        change 0 ≤ inner ℝ v v
        exact real_inner_self_nonneg
      calc
        _ ≤ τ * (H * g.inner x v v) := mul_le_mul_of_nonneg_left (agQ v) hτ.le
        _ = (τ * H) * g.inner x v v := by ring
        _ ≤ (5 / r) * g.inner x v v := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right kG6 a8C.le).trans (by simpa using bEw)) hv
  have jeS : IsProperMap (I.restrictPreimage F) := by
    let target : Ioo (9 * r / 8) (15 * r / 8) ≃ₜ I :=
      (Homeomorph.mulLeft₀ τ hτ.ne').subtype (fun x => by
        change x ∈ Ioo (9 * r / 8) (15 * r / 8) ↔
          τ * x ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
        simp only [mem_Ioo, mul_lt_mul_iff_right₀ hτ])
    let source : (F ⁻¹' I) ≃ₜ (f ⁻¹' Ioo (9 * r / 8) (15 * r / 8)) :=
      (Homeomorph.refl M).subtype (fun x => by
        change τ * f x ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) ↔
          f x ∈ Ioo (9 * r / 8) (15 * r / 8)
        simp only [mem_Ioo, mul_lt_mul_iff_right₀ hτ])
    exact (target.isProperMap.comp kZ).comp source.isProperMap
  refine ⟨F, hF, jeS, ?_, b4n, nNL⟩
  intro x hx
  apply (g.b8S F x).mp
  exact (by linarith : 0 < 1 - δ).trans_le
    (nNL x (b4n x hx).1 (b4n x hx).2).2.1
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Topology MeasureTheory
open Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
section sqH
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf M] [Qg M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sqI
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (s : Set M) :
    (∫ x in s, (asA g D c hc).aF x
      ∂(ac3 g c hc).e6) =
      (Real.sqrt c) ^ n / c * ∫ x in s, D.aF x ∂g.e6 := by
  simp only [djz, Measure.restrict_smul,
    integral_smul_measure, bnW, integral_const_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg c), smul_eq_mul]
  rw [div_eq_mul_inv]
  ring
theorem sqJ
    (g : RiemannianMetric n M) (D : aO g)
    (c : ℝ) (hc : 0 < c) (p : M) (r : ℝ) :
    (∫ x in (ac3 g c hc).ball p r,
      (asA g D c hc).aF x
        ∂(ac3 g c hc).e6) =
      (Real.sqrt c) ^ n / c *
        ∫ x in g.ball p (r / Real.sqrt c), D.aF x ∂g.e6 := by
  rw [sqI, d2v]
theorem sqK
    (g : RiemannianMetric n M) (D : aO g)
    (hn : 2 ≤ n) (c : ℝ) (hc : 0 < c) (p : M) (r : ℝ) :
    (∫ x in (ac3 g c hc).ball p (Real.sqrt c * r),
      (asA g D c hc).aF x
        ∂(ac3 g c hc).e6) =
      (Real.sqrt c) ^ (n - 2) *
        ∫ x in g.ball p r, D.aF x ∂g.e6 := by
  rw [sqJ,
    mul_div_cancel_left₀ r (Real.sqrt_pos.mpr hc).ne']
  congr 1
  rw [pow_sub₀ (Real.sqrt c) (Real.sqrt_pos.mpr hc).ne' hn, Real.sq_sqrt hc.le,
    div_eq_mul_inv]
end sqH
theorem sqL
    {n : ℕ} {M : ℕ → Type}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)] [∀ j, PreconnectedSpace (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j)) (p : ∀ j, M j)
    (hn : 1 ≤ n) (hcomplete : ∀ j, PoincareMT.mC (g j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (c : ℕ → ℝ) (hc : ∀ j, 1 ≤ c j) :
    let G := fun j => PoincareMT.ac3 (g j) (c j) (zero_lt_one.trans_le (hc j))
    ∃ phi : ℕ → ℕ, ∃ S : aQW.{0},
      StrictMono phi ∧ ProperSpace S.aoy.carrier ∧
      (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
        γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y) ∧
      aVe
        (fun j => (G (phi j)).toBasedMetricSpace (p (phi j))) S.aoy := by
  let G := fun j => ac3 (g j) (c j) (zero_lt_one.trans_le (hc j))
  let DS := fun j => asA (g j) (D j) (c j)
    (zero_lt_one.trans_le (hc j))
  have fCu (j : ℕ) : mC (G j) :=
    cj3 (g j) (c j) (zero_lt_one.trans_le (hc j)) (hcomplete j)
  have hsec' (j : ℕ) (x : M j) (v w : TangentSpace (𝓡 n) x) :
      -1 ≤ (DS j).oH x v w := by
    have hfrac : (1 : ℝ) / c j ≤ 1 :=
      (div_le_one (zero_lt_one.trans_le (hc j))).2 (hc j)
    exact (neg_le_neg hfrac).trans
      (kGj (g j) (D j) (c j)
        (zero_lt_one.trans_le (hc j)) 1 (hsec j) x v w)
  exact RiemannianMetric.kGi
    G p hn 1 (by norm_num) fCu DS (fun j x v =>
      (DS         j).e8A x 1 (hsec' j x) v)
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
def cQw (H : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  g.zR id x * WithLp.ofLp (D.gradient H x) i
def bqy (H : Plane → ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  q6.crh (cQw D H 0) (cQw D H 1) x
private theorem oww {U : Plane → ℝ}
    (hU : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ U) (i : Fin 2) :
    Qo ℝ ∞ (cQw D U i) := by
  have jD : Qo ℝ ∞ (g.zR id) :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      (g.aFq (f := id) contMDiffAt_id
        (by simpa using Function.injective_id)).1
  have oR : Qo ℝ ∞ (D.gradient U) :=
    contDiff_iff_contDiffAt.mpr fun x => D.fDI
      ((contMDiff_iff_contDiff.mp hU).contDiffAt (x := x))
  exact jD.mul ((show Plane →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp oR)
theorem ujC {A B : Plane → ℝ}
    (hA : Qo ℝ ∞ A) (hB : Qo ℝ ∞ B) {x : Plane} {r : ℝ}
    (hr : 0 < r)
    (hdiv : ∀ y ∈ Metric.ball x r,
      fderiv ℝ A y (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        fderiv ℝ B y (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0) :
    ∃ V : Plane → ℝ, Qo ℝ ∞ V ∧ ∀ y ∈ Metric.ball x r,
      HasFDerivAt V (q6.crh A B y) y := by
  have hshift (f : Plane → ℝ) (hf : Qo ℝ ∞ f) (z : Plane) :
      fderiv ℝ (fun y => f (x + y)) z = fderiv ℝ f (x + z) := by
    have h := ((hf.differentiable (by simp) (x + z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_add x)).fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h
  obtain ⟨W, hW, hdW⟩ := q6.kL0
    (hA.comp (contDiff_const.add contDiff_id))
    (hB.comp (contDiff_const.add contDiff_id))
    ((convex_ball (0 : Plane) r).starConvex (Metric.mem_ball_self hr)) (fun z hz => by
      change fderiv ℝ (fun y => A (x + y)) z _ +
        fderiv ℝ (fun y => B (x + y)) z _ = 0
      rw [hshift A hA, hshift B hB]
      apply hdiv
      simpa only [Metric.mem_ball, dist_self_add_left, dist_zero_right] using hz)
  refine ⟨fun y => W (y - x), hW.comp (contDiff_id.sub contDiff_const), ?_⟩
  intro y hy
  have hy0 : y - x ∈ Metric.ball (0 : Plane) r := by
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hy
  have h := (hdW (y - x) hy0).comp y ((hasFDerivAt_id y).sub_const x)
  have hxy : x + (y - x) = y := by abel
  simpa only [Function.comp_def, id_eq, q6.crh, hxy,
    ContinuousLinearMap.comp_id] using h
theorem juZ {H : Plane → ℝ}
    (hHs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (gum : ∀ x ∈ aaP, D.laplacian H x = 0) {x : Plane}
    (hx : x ∈ aaP) :
    ∃ (r : ℝ) (V : Plane → ℝ), 0 < r ∧ Metric.ball x r ⊆ aaP ∧
      Qo ℝ ∞ V ∧ ∀ y ∈ Metric.ball x r,
        HasFDerivAt V (bqy D H y) y := by
  obtain ⟨U, hUs, -, -, hUH⟩ := dMM a5t hHs hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (a5t.mem_nhds hx) hUH.eventually_nhds)
  have hdiv (y : Plane) (hy : y ∈ Metric.ball x r) :
      fderiv ℝ (cQw D U 0) y (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        fderiv ℝ (cQw D U 1) y (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
    have hzero : D.laplacian U y = 0 :=
      (D.aUf (hball hy).2).trans (gum y (hball hy).1)
    have h := D.jgM
      ((contMDiff_iff_contDiff.mp hUs).contDiffAt (x := y))
    simpa only [hzero, mul_zero, Fin.sum_univ_two, cQw] using! h.symm
  obtain ⟨V, hVs, kYP⟩ := ujC
    (oww D hUs 0) (oww D hUs 1) hr hdiv
  refine ⟨r, V, hr, fun y hy => (hball hy).1, hVs, ?_⟩
  intro y hy
  have awQ : D.gradient U y = D.gradient H y := by
    simp only [aO.gradient,
      Poincare.aMc (hball hy).2]
  have zF : q6.crh (cQw D U 0) (cQw D U 1) y =
      bqy D H y := by
    simp only [bqy, q6.crh, cQw, awQ]
  exact zF ▸ kYP y hy
end PoincareMT.agK
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem dPU (x : Plane) :
    0 ≤ a2T x ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  have hn := norm_nonneg x
  change 0 ≤ (‖x‖ ^ 2 - 1) * (4 - ‖x‖ ^ 2) ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2
  constructor
  · intro h
    rcases mul_nonneg_iff.mp h with h | h <;> constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    apply mul_nonneg <;> nlinarith
theorem fKk (x : Plane) :
    a2T x = 0 ↔ ‖x‖ = 1 ∨ ‖x‖ = 2 := by
  have hn := norm_nonneg x
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  · rintro (h | h) <;> norm_num [a2T, h]
theorem owo (x : Plane)
    (hx : a2T x = 0) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a2T x) :=
  owp ((fKk x).mp hx)
theorem dAq :
    Qi {x : Plane | 0 ≤ a2T x} := by
  apply (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset
    (isClosed_le continuous_const eq8.continuous)
  intro x hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    ((dPU x).mp hx).2
theorem guk :
    IsConnected {x : Plane | 0 ≤ a2T x} := by
  have hs : IsConnected (Metric.sphere (0 : Plane) 1) :=
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one
  have hi : IsConnected (Icc (1 : ℝ) 2) := isConnected_Icc (by norm_num)
  have himage := (hs.prod hi).image (fun p : Plane × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have heq : {x : Plane | 0 ≤ a2T x} =
      (fun p : Plane × ℝ => p.2 • p.1) ''
        (Metric.sphere (0 : Plane) 1 ×ˢ Icc (1 : ℝ) 2) := by
    ext x
    simp only [mem_ofPred_eq, dPU, mem_image, mem_prod,
      mem_Icc, Prod.exists]
    constructor
    · intro hx
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx.1
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_norm, inv_mul_cancel₀ hxpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hs
      rw [norm_smul, hs, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le zero_lt_one ht.1)]
      exact ht
  rw [heq]
  exact himage
theorem k8c :
    interior {x : Plane | 0 ≤ a2T x} = aaP := by
  rw [← self_sdiff_frontier, Poincare.Manifold.spd
    eq8 0 owo]
  ext x
  change (0 ≤ a2T x ∧ ¬ a2T x = 0) ↔ _
  rw [← csL]
  exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
theorem owq :
    Nonempty (Poincare.Manifold.auB 2 aaP) := by
  obtain ⟨K, CS, _, _, hK, _, cj2, hemb⟩ :=
    Poincare.Manifold.nLT
      (n := 1) (by simp : Module.finrank ℝ Plane = 1 + 1)
      eq8 0 owo
  let := CS
  let := cj2
  have hcompact : Qi K := by
    rw [hK]
    exact dAq
  have hconnected : IsConnected K := by
    rw [hK]
    exact guk
  have hinterior : interior K = aaP := by
    rw [hK]
    exact k8c
  simpa only [hinterior] using
    Poincare.Manifold.jdY hcompact hconnected hemb
end PoincareMT.agK
end
end
section
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
def dF5
    {n : ℕ} {a b c d : ℝ} {S : auw n a b} {T : auw n c d}
    (G : adL S) (L : adL T)
    (f : G.f9.carrier → L.f9.carrier)
    (qG : G.f9.carrier) (qL : L.f9.carrier) :
    Set (Qa ℝ (Fin n)) :=
  (extChartAt (𝓡 n) qG).target ∩
    (fun y ↦ f ((extChartAt (𝓡 n) qG).symm y)) ⁻¹' (extChartAt (𝓡 n) qL).source
theorem j0b
    {n : ℕ} {a b c d : ℝ} {S : auw n a b} {T : auw n c d}
    (G : adL S) (L : adL T)
    (f : G.f9.carrier → L.f9.carrier) (hf : Qq f)
    (qG : G.f9.carrier) (qL : L.f9.carrier) :
    IsOpen (G.dF5 L f qG qL) := by
  exact (hf.comp_continuousOn
    (contMDiffOn_extChartAt_symm (n := ∞) qG).continuousOn).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 n) qG) (isOpen_extChartAt_source (I := 𝓡 n) qL)
theorem mdk
    {n : ℕ} {C : d5.{0} n} {a b c d : ℝ}
    {F : ℕ → anZ n a b C} {H : ℕ → anZ n c d C}
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    {σ : ℕ → ℕ}
    (f : G.f9.carrier → L.f9.carrier) (hf : Continuous f)
    (hconv : letI := (L.m4.w9 0).toMetricSpace
      ∀ Q : Set G.f9.carrier, IsCompact Q →
        TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) f atTop Q)
    (qG : G.f9.carrier) (qL : L.f9.carrier)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKΩ : K ⊆ G.dF5 L f qG qL) :
    ∃ T : Set (EuclideanSpace ℝ (Fin n)), IsCompact T ∧
      T ⊆ (extChartAt (𝓡 n) qL).target ∧
      ∀ᶠ k in atTop,
        MapsTo (G.bwu L qG qL (σ k)) K (interior T) ∧
        ∀ y ∈ K, ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, (extChartAt (𝓡 n) qG).symm y)).2)).2 ∈
            (extChartAt (𝓡 n) qL).source := by
  let := (L.m4.w9 0).toMetricSpace
  let : LocallyCompactSpace L.f9.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) _
  let cg := extChartAt (𝓡 n) qG
  let cl := extChartAt (𝓡 n) qL
  have hQc : IsCompact (cg.symm '' K) := hK.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (n := ∞) qG).continuousOn.mono (fun y hy ↦ (hKΩ hy).1))
  have b5A : MapsTo f (cg.symm '' K) cl.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hKΩ hy).2
  obtain ⟨R, hR, hRc, hmaps⟩ := evL hQc
    (isOpen_extChartAt_source (I := 𝓡 n) qL) hf.continuousOn b5A
    (hconv _ hQc)
  have hcl : ContinuousOn cl R := by
    apply (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := qL)).continuousOn.mono
    simpa only [extChartAt_source] using hRc
  obtain ⟨T, hT, hRT, hTc⟩ := exists_compact_between (hR.image_of_continuousOn hcl)
    (isOpen_extChartAt_target (I := 𝓡 n) qL)
    (by rintro _ ⟨x, hx, rfl⟩; exact cl.map_source (hRc hx))
  refine ⟨T, hT, hTc, ?_⟩
  filter_upwards [hmaps] with k hk
  refine ⟨?_, ?_⟩
  · intro y hy
    exact hRT (mem_image_of_mem cl (hk (mem_image_of_mem cg.symm hy)))
  · intro y hy
    exact hRc (hk (mem_image_of_mem cg.symm hy))
end PoincareMT.adL
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
theorem yEi
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    letI := (L.m4.w9 0).toMetricSpace
    letI := (G.m4.w9 0).toMetricSpace
    ∀ e : G.f9.carrier ≃ᵢ L.f9.carrier,
      (∀ Q : Set G.f9.carrier, IsCompact Q →
        TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) e atTop Q) →
      ∀ K : Set L.f9.carrier, IsCompact K →
        TendstoUniformlyOn (fun k y ↦ ((G.embedding (σ k)).inverse
          (0, ((L.embedding (σ k)).toFun (0, y)).2)).2) e.symm atTop K := by
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  intro e hconv K hK
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_ball L.m4.base
  let r := max r₀ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKr : K ⊆ L.m4.awj 0 r := by
    change K ⊆ (L.m4.w9 0).ball L.m4.base r
    rw [← (L.m4.w9 0).toMetricSpace_ball]
    exact hr₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  let Q := closure (G.m4.awj 0 (4 * r))
  have hQ : IsCompact Q :=
    (G.m4.w9 0).aLd azO
      G.m4.base (4 * r)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv Q hQ) ε hε,
    hσ.tendsto_atTop.eventually (eyI C H F L G aET aBC
      aHw azO (fun k r ↦ (hsource k r).symm) hr),
    hσ.tendsto_atTop.eventually (mdr C H F L G aET aBC
      aHw azO (fun k r ↦ (hsource k r).symm) hr)] with k hk hmap hinv y hy
  let x := ((G.embedding (σ k)).inverse (0, ((L.embedding (σ k)).toFun (0, y)).2)).2
  have hx : x ∈ Q := subset_closure (hmap.1 (hKr hy))
  have heq : ((L.embedding (σ k)).inverse
      (0, ((G.embedding (σ k)).toFun (0, x)).2)).2 = y := hinv y (hKr hy)
  change dist (e.symm y) x < ε
  rw [← e.dist_eq, e.apply_symm_apply, dist_comm]
  simpa only [heq] using hk x hx
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem mcV
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let u := fun k y => G.aA5 (σ k) (e y) τ
    let v := fun y => l (e y, τ)
    Tendsto (fun k => ∫ x in Metric.ball a (r / 2),
      |((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).zR
          (G.aBJ (σ k) q) x *
          fderiv ℝ (u k) x
            ((((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).c7
              (G.aBJ (σ k) q) x).inverse (fderiv ℝ (u k) x)) -
        (G.limit.flow.metric (-τ)).zR e x *
          fderiv ℝ v x (((G.limit.flow.metric (-τ)).c7 e x).inverse
            (fderiv ℝ v x))|) atTop (𝓝 0) := by
  dsimp only
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let u := fun k y => G.aA5 (σ k) (e y) τ
  let v := fun y => l (e y, τ)
  let A := fun k x => aO.Dirichlet.as3
    ((S.rescaling (G.subsequence (σ k))).flow.metric (-τ))
    (G.aBJ (σ k) q) x
  let B := fun x => aO.Dirichlet.as3
    (G.limit.flow.metric (-τ)) e x
  have cQ : Metric.closedBall a r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  have hUO : Metric.ball a (r / 2) ⊆ Metric.ball a r :=
    Metric.ball_subset_ball (by linarith)
  have hUC : Metric.ball a (r / 2) ⊆ Metric.closedBall a r :=
    hUO.trans Metric.ball_subset_closedBall
  obtain ⟨L, C₀, hC₀, z4⟩ :=
    G.iCl P q hr hτ lC
  have hu : ∀ᶠ k in atTop, LipschitzOnWith L (u k) (Metric.ball a r) :=
    (hσ.tendsto_atTop.eventually z4).mono fun k hk => hk.1
  have hv : LipschitzOnWith L v (Metric.ball a r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply le_of_tendsto ((hlim.tendsto_at (show (e x, τ) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hτ⟩)).dist
      (hlim.tendsto_at (show (e y, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hτ⟩)))
    filter_upwards [hu] with k hk
    exact hk.dist_le_mul x hx y hy
  obtain ⟨C, hC, hcoeff⟩ := G.jZX
    q (isCompact_closedBall a r) cQ hτ
  have hconv :=
    (G.iCm
      q (isCompact_closedBall a r) cQ hτ).seq_tendstoUniformlyOn σ hσ.tendsto_atTop
  have hpoint (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall a r)
      (i j : Fin n) : Tendsto (fun k => A k x i j) atTop (𝓝 (B x i j)) :=
    ((continuous_apply j).tendsto _).comp
      (((continuous_apply i).tendsto _).comp (hconv.tendsto_at hx))
  have hA : ∀ᶠ k in atTop, ∀ i j, AEStronglyMeasurable (fun x => A k x i j)
      (volume.restrict (Metric.ball a (r / 2))) := by
    filter_upwards [hσ.tendsto_atTop.eventually z4] with k hk i j
    obtain ⟨he, hei⟩ := G.drm (σ k) q
    exact ((aO.Dirichlet.b4z
      (G.aBJ (σ k) q) he hei i j).continuousOn.mono
        (hUC.trans hk.2.1)).aestronglyMeasurable measurableSet_ball
  have hB (i j : Fin n) : AEStronglyMeasurable (fun x => B x i j)
      (volume.restrict (Metric.ball a (r / 2))) :=
    ((aO.Dirichlet.b4z e
      contMDiffOn_chart_symm contMDiffOn_chart i j).continuousOn.mono
        (hUC.trans cQ)).aestronglyMeasurable measurableSet_ball
  have hAb : ∀ᶠ k in atTop, ∀ i j, ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      |A k x i j| ≤ C := by
    filter_upwards [hσ.tendsto_atTop.eventually hcoeff] with k hk i j
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hk x (hUC hx)).2 i j
  have hBb (i j : Fin n) : ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      |B x i j| ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    apply le_of_tendsto (hpoint x (hUC hx) i j).abs
    filter_upwards [hσ.tendsto_atTop.eventually hcoeff] with k hk
    exact (hk x (hUC hx)).2 i j
  have a0q (i j : Fin n) : ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      Tendsto (fun k => A k x i j) atTop (𝓝 (B x i j)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hpoint x (hUC hx) i j
  let : IsFiniteMeasure (volume.restrict (Metric.ball a (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h := Poincare.Analysis.Elliptic.yBn
    Metric.isOpen_ball Metric.isOpen_ball hUO hu hv hA hB hAb hBb a0q
    (fun i => G.p4b
      P hσ l hlim q hr hτ lC i)
  simpa only [A, B, aO.Dirichlet.cYh]
    using h
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
open mc5
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M] {K : oz n M}
theorem yC3
    (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z W : Qd (𝓡 n) p} {τ a A : ℝ}
    (hZ : (Z, τ) ∈ G.toapa.ahS)
    (hW : (W, τ) ∈ G.toapa.ahS)
    (ha : 0 < a) (haτ : a ≤ τ) (hA : 1 ≤ A)
    (gK4 : aat K.flow 0 p (G.gamma Z τ) τ ≤ A)
    (eyF : aat K.flow 0 p (G.gamma W τ) τ ≤ A) :
    ((K.flow.metric (-τ)).edist (G.gamma Z τ) (G.gamma W τ)).toReal ≤
      ((K.flow.metric (-a)).edist (G.gamma Z a) (G.gamma W a)).toReal +
        (2 * (n : ℝ) + 604) * (4 * Real.sqrt (A * Real.sqrt τ) *
          (Real.sqrt (Real.sqrt τ) - Real.sqrt (Real.sqrt a))) := by
  have hτ := hZ.1.choose
  have hR := hZ.1.choose_spec.choose
  have hcont (V : Qd (𝓡 n) p) : Qj (G.gamma V) (Icc a τ) := by
    have h := (G.path V τ hτ hR).continuous
    rw [G.aFA] at h
    exact h.mono (fun s hs => ⟨ha.le.trans hs.1, hs.2⟩)
  have hJ : Icc (-τ) (-a) ⊆ interior (Iic (0 : ℝ)) := by
    intro t ht
    rw [interior_Iic]
    exact ht.2.trans_lt (neg_neg_of_pos ha)
  have m5 (t : ℝ) (ht : t ∈ Icc (-τ) (-a)) (x : M) (v : Qd (𝓡 n) x) :
      0 ≤ (K.flow.connection t).e4 x v v :=
    ((K.flow.connection t).aH9
      (K.flow.connection t).bRZ x
      (K.au2 t (ht.2.trans (by linarith)) x) v).1
  let f : ℝ → ℝ := fun s => ((K.flow.metric (-s)).edist (G.gamma Z s) (G.gamma W s)).toReal
  have hf : Qj f (Icc a τ) := K.flow.woP
    hJ (K.complete (-a) (by linarith)) m5 (hcont Z) (hcont W)
  let C := 2 * (n : ℝ) + 604
  let V : ℝ → ℝ := fun s => 4 * Real.sqrt (A * Real.sqrt τ) * Real.sqrt (Real.sqrt s)
  let B : ℝ → ℝ := fun s => f a + C * (V s - V a)
  have hder (s : ℝ) (hs : s ∈ Icc a τ) :
      HasDerivAt B (C * ccj A τ s) s :=
    (((yC4 (ha.trans_le hs.1)).sub_const (V a)).const_mul C).const_add (f a)
  have hbound := image_le_of_liminf_slope_right_le_deriv_boundary hf
    (B := B) (B' := fun s => C * ccj A τ s)
    (by simp [B])
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs r hr => (P.yCY G hZ hW
      (ha.trans_le hs.1) hs.2.le hA gK4 eyF hr).frequently)
    (show τ ∈ Icc a τ from ⟨haτ, le_rfl⟩)
  convert! hbound using 1
  dsimp only [f, B, C, V]
  ring
end PoincareMT.agf
end
section
noncomputable section
open Set Function TopologicalSpace Filter
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem yIp
    (N : d9 g) {f : M → ℝ}
    (hf : Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {W m c : ℝ} (hW : 0 < W) (c3w : W < N.epsilon⁻¹) (hm : 0 < m)
    (hderiv : ∀ (q : aZ) (t : ℝ), t ∈ Icc (-W) W →
      m ≤ |deriv (fun s : ℝ => f (N.cO (q, s))) t|)
    (hcenter : ∀ q : aZ, |f (N.cO (q, 0)) - c| < m * W) :
    ∃ h : aZ → ℝ, Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ q, h q ∈ Ioo (-W) W) ∧
      (∀ q, f (N.cO (q, h q)) = c) ∧
      Qk (𝓡 2) (𝓡 3) ∞ (fun q => N.cO (q, h q)) ∧
      {x | x ∈ N.region (-W) W ∧ f x = c} =
        range (fun q => N.cO (q, h q)) := by
  let U : Opens M := ⟨N.region (-W) W, N.a5F (-W) W⟩
  have hdom {t : ℝ} (ht : t ∈ Icc (-W) W) :
      t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨(neg_lt_neg c3w).trans_le ht.1, ht.2.trans_lt c3w⟩
  have jU (q : aZ) {t : ℝ} (ht : t ∈ Icc (-W) W) :
      (q, t) ∈ N.acG := ⟨mem_univ _, hdom ht⟩
  have hF (q : aZ) (t : ℝ) (ht : t ∈ Icc (-W) W) :
      Qn ℝ ∞ (fun s : ℝ => f (N.cO (q, s))) t := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (hf _).comp t
      ((N.acz.contMDiffAt
        (N.aJf.mem_nhds (jU q ht))).comp t
          (contMDiffAt_const.prodMk contMDiffAt_id))
  have hroot (q : aZ) :
      ∃! t : ℝ, t ∈ Ioo (-W) W ∧ f (N.cO (q, t)) = c :=
    Poincare.Analysis.p6D hW hm
      (hF q) (hderiv q) (hcenter q)
  have aIm (x : M) (hx : x ∈ U) :
      mvfderiv (𝓡 3) f x
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO (N.dD x) (0, 1)) ≠ 0 := by
    have hx' : x ∈ N.region (-W) W := hx
    have hz := N.aa3 x hx'.1
    have hbound := hderiv (N.dD x).1 (N.dD x).2
      ⟨hx'.2.1.le, hx'.2.2.le⟩
    rw [(N.p6E hf (N.dD x).1 hz.2).deriv] at hbound
    have hpair : ((N.dD x).1, (N.dD x).2) =
        N.dD x := Prod.eta _
    rw [hpair, N.aif hx'.1] at hbound
    intro heq
    exact (not_le_of_gt hm) (hbound.trans_eq ((congrArg abs heq).trans (abs_zero)))
  have hreg (x : M) (hx : x ∈ U) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro heq
    apply aIm x hx
    simp only [mvfderiv, heq, ContinuousLinearMap.comp_zero, zero_apply]
  letI := ahu hf U hreg 2 c
  letI := alx hf U hreg 2 c
  let P : akZ f U c → aZ :=
    fun z => (N.dD (aai f U c z)).1
  have dzi : Qk (𝓡 2) (𝓡 2) ∞ P :=
    N.yIu hf U (fun _ hx => hx.1) hreg c
  have cQ9 : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) P z) :=
    N.yIv hf U
      (fun _ hx => hx.1) hreg c aIm
  have j0r : Bijective P := by
    constructor
    · intro x y hxy
      have hx : aai f U c x ∈ N.region (-W) W := x.1.2
      have hy : aai f U c y ∈ N.region (-W) W := y.1.2
      have cKq : (N.dD (aai f U c x)).2 ∈ Ioo (-W) W ∧
          f (N.cO (P x, (N.dD (aai f U c x)).2)) = c := by
        refine ⟨hx.2, ?_⟩
        rw [show (P x, (N.dD (aai f U c x)).2) =
          N.dD (aai f U c x) from rfl,
          N.aif hx.1]
        exact x.2
      have yIw : (N.dD (aai f U c y)).2 ∈ Ioo (-W) W ∧
          f (N.cO (P x, (N.dD (aai f U c y)).2)) = c := by
        refine ⟨hy.2, ?_⟩
        rw [hxy, show (P y, (N.dD (aai f U c y)).2) =
          N.dD (aai f U c y) from rfl,
          N.aif hy.1]
        exact y.2
      have ht := (hroot (P x)).unique cKq yIw
      have aae : N.dD (aai f U c x) =
          N.dD (aai f U c y) := Prod.ext hxy ht
      apply Subtype.ext
      apply Subtype.ext
      change aai f U c x = aai f U c y
      have wL := congrArg N.cO aae
      simpa only [N.aif hx.1,
        N.aif hy.1] using wL
    · intro q
      obtain ⟨t, ht, _⟩ := hroot q
      have hz := jU q ⟨ht.1.1.le, ht.1.2.le⟩
      have hx : N.cO (q, t) ∈ U := by
        refine ⟨N.acj hz, ?_⟩
        simpa only [N.aib hz, mem_Ioo] using ht.1
      refine ⟨⟨⟨N.cO (q, t), hx⟩, ht.2⟩, ?_⟩
      change (N.dD (N.cO (q, t))).1 = q
      rw [N.aib hz]
  letI : Nonempty (akZ f U c) :=
    ⟨Classical.choose (j0r.2 (N.dD N.center).1)⟩
  let F := invFun P
  have hleft : LeftInverse F P := leftInverse_invFun j0r.1
  have hright : RightInverse F P := rightInverse_invFun j0r.2
  have bbI : Qk (𝓡 2) (𝓡 2) ∞ F := by
    intro q
    obtain ⟨z, rfl⟩ := j0r.2 q
    exact Poincare.cxZ (dzi z)
      (cQ9 z) (Eventually.of_forall hleft)
  let A := aai f U c ∘ F
  have cQa : Qk (𝓡 2) (𝓡 3) ∞ A :=
    (aTb hf U hreg 2 c).comp bbI
  have bso (q : aZ) : A q ∈ N.region (-W) W := (F q).1.2
  let h : aZ → ℝ := fun q => (N.dD (A q)).2
  have hsmooth : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := by
    intro q
    exact contMDiffAt_snd.comp q
      ((N.afX.contMDiffAt
        (N.rO.mem_nhds (bso q).1)).comp q (cQa q))
  have r7 (q : aZ) : N.cO (q, h q) = A q := by
    have hc : (q, h q) = N.dD (A q) :=
      Prod.ext (hright q).symm rfl
    exact (congrArg N.cO hc).trans
      (N.aif (bso q).1)
  have p6F : (fun q => N.cO (q, h q)) = A := funext r7
  refine ⟨h, hsmooth, fun q => (bso q).2, ?_, ?_, ?_⟩
  · intro q
    rw [r7]
    exact (F q).2
  · rwa [p6F]
  · rw [p6F]
    ext x
    constructor
    · intro hx
      let z : akZ f U c := ⟨⟨x, hx.1⟩, hx.2⟩
      refine ⟨P z, ?_⟩
      change aai f U c (F (P z)) = x
      rw [hleft z]
      rfl
    · rintro ⟨q, rfl⟩
      exact ⟨bso q, (F q).2⟩
end PoincareMT.d9
end
end
section
noncomputable section
open Set Function
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem yIl
    (N : d9 g) (D : aO g) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {h : aZ → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hdom : ∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {c m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G)
    (oW : ∀ q, f (N.cO (q, h q)) = c)
    (oR : ∀ q, g.cV (N.cO (q, h q))
      (D.gradient f (N.cO (q, h q))) ≤ G)
    (aIm : ∀ q, m * N.scale ≤
      |mvfderiv (𝓡 3) f (N.cO (q, h q))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO (q, h q) (0, 1))|)
    (q : aZ) (v : TangentSpace (𝓡 2) q) :
    let F := fun p : aZ => N.cO (p, h p)
    g.inner (F q) (mfderiv (𝓡 2) (𝓡 3) F q v) (mfderiv (𝓡 2) (𝓡 3) F q v) ≤
      (2 * N.scale * (1 + 2 * G / m)) ^ 2 * (ady 2).inner q v v := by
  let F := fun p : aZ => N.cO (p, h p)
  let x := F q
  let B := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, h q)
  let b := mvfderiv (𝓡 2) h q v
  let V := (ady 2).inner q v v
  let K := 2 * G / m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hV : 0 ≤ V := by
    by_cases hv : v = 0
    · simp [V, hv]
    · exact ((ady 2).pos q v hv).le
  have yT : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV
  have hmap : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      N.cO (q, h q) := N.acz.contMDiffAt
    (N.aJf.mem_nhds
      (show (q, h q) ∈ N.acG from ⟨mem_univ q, hdom q⟩))
  have bbI : ContMDiff (𝓡 2) (𝓡 3) ∞ F := by
    intro p
    exact (N.acz.contMDiffAt
      (N.aJf.mem_nhds
        (show (p, h p) ∈ N.acG from ⟨mem_univ p, hdom p⟩))).comp p
          (contMDiffAt_id.prodMk (hh p))
  have bxg : mfderiv (𝓡 2) (𝓡 3) F q v = B (v, b) := by
    have hpair := (hasMFDerivAt_id (I := 𝓡 2) q).prodMk
      ((hh q).mdifferentiableAt (by simp)).hasMFDerivAt
    have heq := (hmap.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hpair
    exact congrArg (fun A => A v) heq.mfderiv
  have hker : mvfderiv (𝓡 3) f x (B (v, b)) = 0 := by
    have hd := mvfderiv_comp_apply q ((hf (F q)).mdifferentiableAt (by simp))
      ((bbI q).mdifferentiableAt (by simp)) v
    have heq : f ∘ F = fun _ => c := funext oW
    rw [heq, mvfderiv_const, zero_apply, bxg] at hd
    exact hd.symm
  have aPC : g.inner x (B (v, 0)) (B (v, 0)) ≤
      (1 + N.epsilon) * N.scale ^ 2 * (2 * V) := by
    have hb := (N.bAA (z := (q, h q)) (hdom q) (v, 0)).2
    simpa only [oP, ada,
      buU, RiemannianMetric.a8E,
      sub_zero, mul_one, zero_mul, add_zero, V] using hb
  have meb : g.inner x (B (v, 0)) (B (v, 0)) ≤ 4 * N.scale ^ 2 * V := by
    apply aPC.trans
    have hn := mul_nonneg (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
      (mul_nonneg (sq_nonneg N.scale) hV)
    nlinarith only [hn]
  have hnorm : g.cV x (B (v, 0)) ≤ 2 * N.scale * Real.sqrt V := by
    change Real.sqrt _ ≤ _
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) N.iO.le) (Real.sqrt_nonneg _), ?_⟩
    nlinarith only [meb, yT]
  have mec : |mvfderiv (𝓡 3) f x (B (v, 0))| ≤
      G * (2 * N.scale * Real.sqrt V) :=
    (D.b4x f x (B (v, 0))).trans
      (mul_le_mul (oR q) hnorm (Real.sqrt_nonneg _) hG)
  have hsplit : (v, b) = (v, 0) + b • (0, 1) := by
    change (v, b) = (v + b • (0 : TangentSpace (𝓡 2) q), 0 + b * 1)
    simp only [smul_zero, add_zero, mul_one, zero_add]
  rw [hsplit, map_add, map_smul, map_add, map_smul, smul_eq_mul] at hker
  have mee : |b| * |mvfderiv (𝓡 3) f x (B (0, 1))| =
      |mvfderiv (𝓡 3) f x (B (v, 0))| := by
    rw [← abs_mul, show b * mvfderiv (𝓡 3) f x (B (0, 1)) =
      -mvfderiv (𝓡 3) f x (B (v, 0)) by linarith only [hker], abs_neg]
  have hb : |b| ≤ K * Real.sqrt V := by
    apply (mul_le_mul_iff_left₀ (mul_pos hm N.iO)).mp
    calc
      |b| * (m * N.scale) ≤ |b| * |mvfderiv (𝓡 3) f x (B (0, 1))| :=
        mul_le_mul_of_nonneg_left (aIm q) (abs_nonneg b)
      _ = |mvfderiv (𝓡 3) f x (B (v, 0))| := mee
      _ ≤ G * (2 * N.scale * Real.sqrt V) := mec
      _ = K * Real.sqrt V * (m * N.scale) := by dsimp [K]; field_simp
  have exr : b ^ 2 ≤ K ^ 2 * V := by
    have hb' := sq_le_sq₀ (abs_nonneg b) (mul_nonneg hK (Real.sqrt_nonneg V)) |>.mpr hb
    simpa only [sq_abs, mul_pow, yT] using hb'
  have d7 : g.inner x (B (v, b)) (B (v, b)) ≤
      (1 + N.epsilon) * N.scale ^ 2 * (2 * V + b ^ 2) := by
    have hb := (N.bAA (z := (q, h q)) (hdom q) (v, b)).2
    simpa only [oP, ada,
      buU, RiemannianMetric.a8E,
      sub_zero, mul_one, V, pow_two] using hb
  have hs : 0 ≤ N.scale ^ 2 := sq_nonneg _
  have aMg : g.inner x (B (v, b)) (B (v, b)) ≤
      2 * N.scale ^ 2 * (2 * V + K ^ 2 * V) := by
    apply d7.trans
    apply mul_le_mul
    · nlinarith [mul_nonneg (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ]) hs]
    · exact add_le_add le_rfl exr
    · positivity
    · positivity
  change g.inner (F q) (mfderiv (𝓡 2) (𝓡 3) F q v) (mfderiv (𝓡 2) (𝓡 3) F q v) ≤ _
  rw [bxg]
  apply aMg.trans
  change 2 * N.scale ^ 2 * (2 * V + K ^ 2 * V) ≤ (2 * N.scale * (1 + K)) ^ 2 * V
  have hnonneg := mul_nonneg hs (mul_nonneg hV (show 0 ≤ 8 * K + 2 * K ^ 2 by positivity))
  nlinarith only [hnonneg]
theorem yIn
    (N : d9 g) (D : aO g) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {h : aZ → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hdom : ∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {c m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G)
    (oW : ∀ q, f (N.cO (q, h q)) = c)
    (oR : ∀ q, g.cV (N.cO (q, h q))
      (D.gradient f (N.cO (q, h q))) ≤ G)
    (aIm : ∀ q, m * N.scale ≤
      |mvfderiv (𝓡 3) f (N.cO (q, h q))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          N.cO (q, h q) (0, 1))|)
    (q : aZ) (v : TangentSpace (𝓡 2) q) :
    let F := fun p : aZ => N.cO (p, h p)
    g.cV (F q) (mfderiv (𝓡 2) (𝓡 3) F q v) ≤
      (2 * N.scale * (1 + 2 * G / m)) * (ady 2).cV q v := by
  have hC : 0 ≤ 2 * N.scale * (1 + 2 * G / m) :=
    mul_nonneg (mul_nonneg (by norm_num) N.iO.le) (by positivity)
  have hb := Real.sqrt_le_sqrt
    (N.yIl D hf hh hdom hm hG oW oR aIm q v)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC] at hb
  exact hb
end PoincareMT.d9
end
end
section
noncomputable section
open Set Metric
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qh M] [NoncompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yH1
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    (p : M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    letI := g.toMetricSpace
    let f := a7u p
    let U := {x | a / 2 < f x ∧ f x < b + 1 / 2}
    ∃ l : ℝ, 0 < l ∧ IsOpen U ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ u : M → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ u p ≤ ε ∧
        (∀ x ∈ aDP p (b + 1), u x ≤ f x + ε) ∧
        (∀ x ∈ aDP p (b + 1), 0 < f x → |u x - f x| ≤ ε) ∧
        (∀ x ∈ aDP p (b + 1),
          g.cV x (D.gradient u x) ≤ 1 + η) ∧
        (∀ x ∈ aDP p (b + 1), ∀ v : TangentSpace (𝓡 n) x,
          -η * g.inner x v v ≤ D.k8 u x v v) ∧
        (∀ x ∈ U, l ≤ g.cV x (D.gradient u x)) ∧
        IsCompact {x | x ∈ U ∧ u x ∈ Icc a b} := by
  letI := g.toMetricSpace
  let f := a7u p
  let U := {x | a / 2 < f x ∧ f x < b + 1 / 2}
  let C := aDP p (b + 1)
  have hb : 0 < b := ha.trans_le hab
  have hf : Continuous f := (d3c p).continuous
  have hU : IsOpen U := (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
  have hC : IsCompact C :=
    g.fDn D hc hsec hdist p (by linarith)
  have hp : p ∈ C := e9o p (b + 1)
    (by simp only [mem_closedBall, dist_self]; linarith)
  have hconvex : ∀ (γ : ℝ → M) (s t : ℝ), g.og γ (Icc s t) →
      γ s ∈ C → γ t ∈ C → MapsTo γ (Icc s t) C := by
    intro γ s t hγ hs ht
    exact glH
      (fun ray acX _ => g.e9q
        D hc hsec hdist acX hγ) hs ht
  have hUC : U ⊆ C := by
    intro x hx
    apply (ceu (by linarith : 0 ≤ b + 1)).mp
    change a / 2 < f x ∧ f x < b + 1 / 2 at hx
    change f x ≤ b + 1
    linarith [hx.2]
  obtain ⟨R, hR, _, awQ⟩ := D.yHW
    hc hC hconvex hp (show 0 < a / 4 by positivity)
  let l := (a / 4) / (2 * R)
  have hl : 0 < l := by dsimp [l]; positivity
  refine ⟨l, hl, hU, ?_⟩
  intro ε η hε hη
  let e := min ε (min (a / 8) (1 / 8))
  have he : 0 < e := lt_min hε (lt_min (by positivity) (by norm_num))
  have heε : e ≤ ε := min_le_left _ _
  have hea : e ≤ a / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have fg3 : e ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let H := min η ((a / 4) / R ^ 2)
  have hH : 0 < H := lt_min hη (div_pos (by positivity) (sq_pos_of_pos hR))
  have hHη : H ≤ η := min_le_left _ _
  have hHR : H * R ^ 2 ≤ a / 4 :=
    (le_div_iff₀ (sq_pos_of_pos hR)).mp (min_le_right _ _)
  obtain ⟨u, hu, hup, j4, yJ, iuq, agQ⟩ :=
    g.yH3 D hc hsec p hC he hH
  have oR (x : M) (hx : x ∈ U) : l ≤ g.cV x (D.gradient u x) := by
    apply awQ u hu H hH.le hHR agQ x (hUC hx)
    have hpos : 0 < f x := (by positivity : 0 < a / 2).trans hx.1
    have nW := (abs_le.mp (yJ x (hUC hx) hpos)).1
    change -(min ε (min (a / 8) (1 / 8))) ≤ u x - f x at nW
    change u p ≤ e at hup
    change a / 2 < f x ∧ f x < b + 1 / 2 at hx
    dsimp only [e] at hea
    linarith [hx.1]
  have iCQ : {x | x ∈ U ∧ u x ∈ Icc a b} = C ∩ u ⁻¹' Icc a b := by
    ext x
    constructor
    · intro hx
      exact ⟨hUC hx.1, hx.2⟩
    · rintro ⟨hxC, hxu⟩
      have hsup := j4 x hxC
      change u x ≤ f x + e at hsup
      have nW : a / 2 < f x := by linarith [hxu.1]
      have zL := (abs_le.mp (yJ x hxC ((by positivity : 0 < a / 2).trans nW))).1
      change -e ≤ u x - f x at zL
      refine ⟨⟨nW, ?_⟩, hxu⟩
      linarith [hxu.2]
  refine ⟨u, hu, hup.trans heε, ?_, ?_, ?_, ?_, oR, ?_⟩
  · intro x hx
    exact (j4 x hx).trans (add_le_add_right heε _)
  · intro x hx hpos
    exact (yJ x hx hpos).trans heε
  · intro x hx
    exact (iuq x hx).trans (add_le_add_right hHη 1)
  · intro x hx v
    have hi : 0 ≤ g.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos x v hv).le
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hHη) hi).trans (agQ x hx v)
  · rw [iCQ]
    exact hC.inter_right (isClosed_Icc.preimage hu.continuous)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Function
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {M : Type*} [Qb M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem p6N
    (g : RiemannianMetric 3 M) (Φ : e8 → M)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r)
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g Φ z v w))
    {z : e8} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v : aiK z) :
    oP g Φ z v v ≤
      (1 + ε) * r ^ 2 * ada 0 z v v := by
  have he := (abs_le.mp
    (gLh g Φ hε lZ hz v)).2
  have hb : r⁻¹ ^ 2 * oP g Φ z v v ≤
      (1 + ε) * ada 0 z v v := by linarith
  calc
    oP g Φ z v v =
        r ^ 2 * (r⁻¹ ^ 2 * oP g Φ z v v) := by field_simp
    _ ≤ r ^ 2 * ((1 + ε) * ada 0 z v v) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg r)
    _ = (1 + ε) * r ^ 2 * ada 0 z v v := by ring
omit [Qf M] [Qg M] [T2Space M] [T3Space M]
  [Qe (𝓡 3) ∞ M] in
theorem yIM
    (Φ : e8 → M) {s : ℝ}
    (hΦ : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-s) s))
    {f : M → ℝ} (hf : Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (q : aZ) {t : ℝ} (ht : t ∈ Ioo (-s) s) :
    HasDerivAt (fun a : ℝ => f (Φ (q, a)))
      (mvfderiv (𝓡 3) f (Φ (q, t))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (q, t) (0, 1))) t := by
  have hmap := hΦ.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show (q, t) ∈ univ ×ˢ Ioo (-s) s from
      ⟨mem_univ _, ht⟩))
  have hpair := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) q t).prodMk
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t)
  have hcomp := ((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    ((hmap.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hpair)
  exact hcomp.hasFDerivAt.hasDerivAt
theorem yIT
    (g : RiemannianMetric 3 M) (D : aO g) (Φ : e8 → M)
    {ε r : ℝ} (hε : 0 ≤ ε) (a1J : ε ≤ 1) (hr : 0 < r)
    (hΦ : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g Φ z v w))
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {h : aZ → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hdom : ∀ q, h q ∈ Ioo (-ε⁻¹) ε⁻¹)
    {c m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G)
    (oW : ∀ q, f (Φ (q, h q)) = c)
    (oR : ∀ q, g.cV (Φ (q, h q)) (D.gradient f (Φ (q, h q))) ≤ G)
    (aIm : ∀ q, m * r ≤ |mvfderiv (𝓡 3) f (Φ (q, h q))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (q, h q) (0, 1))|)
    (q : aZ) (v : TangentSpace (𝓡 2) q) :
    let F := fun p : aZ => Φ (p, h p)
    g.inner (F q) (mfderiv (𝓡 2) (𝓡 3) F q v) (mfderiv (𝓡 2) (𝓡 3) F q v) ≤
      (2 * r * (1 + 2 * G / m)) ^ 2 * (ady 2).inner q v v := by
  let F := fun p : aZ => Φ (p, h p)
  let x := F q
  let B := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (q, h q)
  let b := mvfderiv (𝓡 2) h q v
  let V := (ady 2).inner q v v
  let K := 2 * G / m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hV : 0 ≤ V := by
    by_cases hv : v = 0
    · simp [V, hv]
    · exact ((ady 2).pos q v hv).le
  have yT : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV
  have hmap : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ (q, h q) :=
    hΦ.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (q, h q) ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ from ⟨mem_univ _, hdom q⟩))
  have bbI : ContMDiff (𝓡 2) (𝓡 3) ∞ F := by
    intro p
    exact (hΦ.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (p, h p) ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ from ⟨mem_univ _, hdom p⟩))).comp p
        (contMDiffAt_id.prodMk (hh p))
  have bxg : mfderiv (𝓡 2) (𝓡 3) F q v = B (v, b) := by
    have hpair := (hasMFDerivAt_id (I := 𝓡 2) q).prodMk
      ((hh q).mdifferentiableAt (by simp)).hasMFDerivAt
    have heq := (hmap.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hpair
    exact congrArg (fun A => A v) heq.mfderiv
  have hker : mvfderiv (𝓡 3) f x (B (v, b)) = 0 := by
    have hd := mvfderiv_comp_apply q ((hf (F q)).mdifferentiableAt (by simp))
      ((bbI q).mdifferentiableAt (by simp)) v
    have heq : f ∘ F = fun _ => c := funext oW
    rw [heq, mvfderiv_const, zero_apply, bxg] at hd
    exact hd.symm
  have aPC : g.inner x (B (v, 0)) (B (v, 0)) ≤
      (1 + ε) * r ^ 2 * (2 * V) := by
    have hb := p6N g Φ hε hr lZ
      (z := (q, h q)) (hdom q) (v, 0)
    simpa only [oP, ada,
      buU, RiemannianMetric.a8E,
      sub_zero, mul_one, zero_mul, add_zero, V] using hb
  have meb : g.inner x (B (v, 0)) (B (v, 0)) ≤ 4 * r ^ 2 * V := by
    apply aPC.trans
    have hn := mul_nonneg (show 0 ≤ 1 - ε by linarith)
      (mul_nonneg (sq_nonneg r) hV)
    nlinarith only [hn]
  have hnorm : g.cV x (B (v, 0)) ≤ 2 * r * Real.sqrt V := by
    change Real.sqrt _ ≤ _
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) hr.le) (Real.sqrt_nonneg _), ?_⟩
    nlinarith only [meb, yT]
  have mec : |mvfderiv (𝓡 3) f x (B (v, 0))| ≤ G * (2 * r * Real.sqrt V) :=
    (D.b4x f x (B (v, 0))).trans
      (mul_le_mul (oR q) hnorm (Real.sqrt_nonneg _) hG)
  have hsplit : (v, b) = (v, 0) + b • (0, 1) := by
    change (v, b) = (v + b • (0 : TangentSpace (𝓡 2) q), 0 + b * 1)
    simp only [smul_zero, add_zero, mul_one, zero_add]
  rw [hsplit, map_add, map_smul, map_add, map_smul, smul_eq_mul] at hker
  have mee : |b| * |mvfderiv (𝓡 3) f x (B (0, 1))| =
      |mvfderiv (𝓡 3) f x (B (v, 0))| := by
    rw [← abs_mul, show b * mvfderiv (𝓡 3) f x (B (0, 1)) =
      -mvfderiv (𝓡 3) f x (B (v, 0)) by linarith only [hker], abs_neg]
  have hb : |b| ≤ K * Real.sqrt V := by
    apply (mul_le_mul_iff_left₀ (mul_pos hm hr)).mp
    calc
      |b| * (m * r) ≤ |b| * |mvfderiv (𝓡 3) f x (B (0, 1))| :=
        mul_le_mul_of_nonneg_left (aIm q) (abs_nonneg b)
      _ = |mvfderiv (𝓡 3) f x (B (v, 0))| := mee
      _ ≤ G * (2 * r * Real.sqrt V) := mec
      _ = K * Real.sqrt V * (m * r) := by dsimp [K]; field_simp
  have exr : b ^ 2 ≤ K ^ 2 * V := by
    have hb' := sq_le_sq₀ (abs_nonneg b) (mul_nonneg hK (Real.sqrt_nonneg V)) |>.mpr hb
    simpa only [sq_abs, mul_pow, yT] using hb'
  have d7 : g.inner x (B (v, b)) (B (v, b)) ≤
      (1 + ε) * r ^ 2 * (2 * V + b ^ 2) := by
    have hb := p6N g Φ hε hr lZ
      (z := (q, h q)) (hdom q) (v, b)
    simpa only [oP, ada,
      buU, RiemannianMetric.a8E,
      sub_zero, mul_one, V, pow_two] using hb
  have hs : 0 ≤ r ^ 2 := sq_nonneg _
  have aMg : g.inner x (B (v, b)) (B (v, b)) ≤
      2 * r ^ 2 * (2 * V + K ^ 2 * V) := by
    apply d7.trans
    apply mul_le_mul
    · nlinarith [mul_nonneg (show 0 ≤ 1 - ε by linarith) hs]
    · exact add_le_add le_rfl exr
    · positivity
    · positivity
  change g.inner (F q) (mfderiv (𝓡 2) (𝓡 3) F q v) (mfderiv (𝓡 2) (𝓡 3) F q v) ≤ _
  rw [bxg]
  apply aMg.trans
  change 2 * r ^ 2 * (2 * V + K ^ 2 * V) ≤ (2 * r * (1 + K)) ^ 2 * V
  have hnonneg := mul_nonneg hs (mul_nonneg hV (show 0 ≤ 8 * K + 2 * K ^ 2 by positivity))
  nlinarith only [hnonneg]
theorem yIQ
    (g : RiemannianMetric 3 M) (D : aO g) (Φ : e8 → M)
    {ε r : ℝ} (hε : 0 ≤ ε) (a1J : ε ≤ 1) (hr : 0 < r)
    (hΦ : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (lZ : acF ε 0
      (fun z v w => r⁻¹ ^ 2 * oP g Φ z v w))
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {h : aZ → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hdom : ∀ q, h q ∈ Ioo (-ε⁻¹) ε⁻¹)
    {c m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G)
    (oW : ∀ q, f (Φ (q, h q)) = c)
    (oR : ∀ q, g.cV (Φ (q, h q)) (D.gradient f (Φ (q, h q))) ≤ G)
    (aIm : ∀ q, m * r ≤ |mvfderiv (𝓡 3) f (Φ (q, h q))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (q, h q) (0, 1))|)
    (q : aZ) (v : TangentSpace (𝓡 2) q) :
    let F := fun p : aZ => Φ (p, h p)
    g.cV (F q) (mfderiv (𝓡 2) (𝓡 3) F q v) ≤
      (2 * r * (1 + 2 * G / m)) * (ady 2).cV q v := by
  have hC : 0 ≤ 2 * r * (1 + 2 * G / m) :=
    mul_nonneg (mul_nonneg (by norm_num) hr.le) (by positivity)
  have hb := Real.sqrt_le_sqrt
    (yIT g D Φ hε a1J hr hΦ lZ
      hf hh hdom hm hG oW oR aIm q v)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC] at hb
  exact hb
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
theorem pQR
    {M : Type*} [Qb M] [T2Space M]
    (f : aZ → M) (hf : Qq f)
    (aiS : ∀ x y, f x = f y ↔ y = x ∨ y = -x) :
    ∃ e : aSh ≃ₜ Set.range f,
      ∀ x : aZ, (e (Quotient.mk cSk x)).val = f x := by
  have eWQ : ∀ x y, cSk x y →
      (⟨f x, mem_range_self x⟩ : Set.range f) = ⟨f y, mem_range_self y⟩ := by
    intro x y hxy
    apply Subtype.ext
    apply (aiS x y).mpr
    rcases hxy with hxy | hxy
    · exact Or.inl hxy.symm
    · right
      rw [hxy]
      simp
  let F : aSh → Set.range f :=
    Quotient.lift (fun x => (⟨f x, mem_range_self x⟩ : Set.range f)) eWQ
  have hF : Qq F := (hf.subtype_mk fun x => mem_range_self x).quotient_lift eWQ
  have hbij : Function.Bijective F := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h x =>
        induction b using Quotient.inductionOn with | h y =>
          apply Quotient.sound
          have hxy : f x = f y := congrArg Subtype.val hab
          rcases (aiS x y).mp hxy with hxy | hxy
          · exact Or.inl hxy.symm
          · right
            rw [hxy]
            simp
    · rintro ⟨y, x, rfl⟩
      exact ⟨Quotient.mk cSk x, rfl⟩
  let e := (Equiv.ofBijective F hbij).toHomeomorphOfContinuousClosed hF hF.isClosedMap
  exact ⟨e, fun x => rfl⟩
namespace al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem yIB
    {C : ℕ → d5.{0} 3} {g : ∀ k, ℝ → (C k).metric}
    {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C g p T)
    (Φ : e8 → G.f9.carrier)
    (hΦ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    (aiS : ∀ z w, Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) :
    ∀ᶠ i in atTop,
      ∃ e : aSh ≃ₜ Set.range (fun x : aZ => G.embedding i (Φ (x, 0))),
        ∀ x : aZ,
          (e (Quotient.mk cSk x)).val = G.embedding i (Φ (x, 0)) := by
  filter_upwards [G.mej Φ hΦ (-1) 1,
    G.p6J Φ hΦ.contMDiff.continuous aiS (-1) 1]
    with i hlocal hfibers
  let f : aZ → (C (G.subsequence i)).carrier :=
    fun x => G.embedding i (Φ (x, 0))
  have hzero (x : aZ) : (x, (0 : ℝ)) ∈ univ ×ˢ Ioo (-1) 1 :=
    ⟨mem_univ _, by norm_num⟩
  have hf : Qk (𝓡 2) (𝓡 3) ∞ f := by
    intro x
    have he : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (G.embedding i ∘ Φ) (x, 0) :=
      (hlocal ⟨(x, 0), hzero x⟩).contMDiffAt
    have hpair : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : aZ => (y, (0 : ℝ))) x :=
      contMDiffAt_id.prodMk contMDiffAt_const
    change ContMDiffAt (𝓡 2) (𝓡 3) ∞
      ((G.embedding i ∘ Φ) ∘ fun y : aZ => (y, (0 : ℝ))) x
    exact he.comp x hpair
  apply pQR f hf.continuous
  intro x y
  have h := hfibers (x, 0) ⟨mem_univ _, by norm_num⟩
    (y, 0) ⟨mem_univ _, by norm_num⟩
  simpa only [Prod.mk.injEq, and_true] using h
end al3
end PoincareMT
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.oz
open bY.Splitting
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M] [Qx M]
theorem wa0
    (K : oz 3 M) (x : M) (v w : Qd (𝓡 3) x)
    (hv : (K.flow.metric 0).inner x v v = 1)
    (hw : (K.flow.metric 0).inner x w w = 1)
    (hvw : (K.flow.metric 0).inner x v w = 0)
    (hzero : (K.flow.connection 0).jW x v w v w = 0) :
    ∃ W : (q : M) → Qd (𝓡 3) q,
      Qk (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% W) ∧
      ∀ t ≤ 0, ∀ q,
        (K.flow.metric t).inner q (W q) (W q) = 1 ∧
        (∀ z, (K.flow.connection t).e4 q (W q) z = 0) ∧
        ∀ z, (K.flow.connection t).connection W q z = 0 := by
  obtain ⟨C, V, hV, ad5⟩ :=
    K.waS x v w hv hw hvw hzero
  let := azN (K.flow.connection 0) C.covering
  let := aEW (K.flow.connection 0) C.covering
  let := cuA (K.flow.connection 0) C.covering
  let : Qr M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) M
  obtain ⟨U, Z, _, hx, _, hZ⟩ :=
    K.waX le_rfl x v w hv hw hvw hzero x
  let p : auR (K.flow.connection 0) :=
    ⟨⟨x, Z x⟩, (hZ 0 le_rfl x hx).1, (hZ 0 le_rfl x hx).2.1⟩
  let S := Poincare.atD (Qa ℝ (Fin 3)) p
  let proj := am7 (K.flow.connection 0)
  let cp : S → M := fun q => proj q.1
  have hcp := fj5
    (K.flow.connection 0) C.covering p
  have hbij : Function.Bijective cp :=
    Poincare.Topology.d2q
      (pcx
        (K.flow.connection 0) C.covering C.fSN p)
  let e : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := hcp.diffeomorphOfBijective hbij
  let s : M → auR (K.flow.connection 0) := fun q => (e.symm q).1
  have hs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ s := by
    intro q
    exact (e.symm.isLocalDiffeomorph q).comp (𝓡 3) _
      (Poincare.auM (𝓡 3) S (e.symm q))
  have hps : proj ∘ s = id := by
    funext q
    exact e.apply_symm_apply q
  have r8 := bAQ
    (K.flow.connection 0) C.covering
  have hderiv (q : M) (a : Qd (𝓡 3) q) :
      mfderiv (𝓡 3) (𝓡 3) proj (s q) (mfderiv (𝓡 3) (𝓡 3) s q a) = a := by
    have h := congrArg (fun L => L a)
      (mfderiv_comp q (r8.mdifferentiable (by simp) (s q))
        (hs.mdifferentiable (by simp) q))
    rw [hps, mfderiv_id] at h
    exact h.symm
  let F := bDb K.flow C.covering
  have d7 (t : ℝ) (q : M) (a b : Qd (𝓡 3) q) :
      (K.flow.metric t).inner q a b =
        (F.metric t).inner (s q) (mfderiv (𝓡 3) (𝓡 3) s q a)
          (mfderiv (𝓡 3) (𝓡 3) s q b) := by
    rw [pcm, hderiv, hderiv]
    exact congrArg (fun y => (K.flow.metric t).inner y a b) (congrFun hps q).symm
  let W := VectorField.mpullback (𝓡 3) (𝓡 3) s V
  have hinv (q : M) : (mfderiv (𝓡 3) (𝓡 3) s q).IsInvertible :=
    ⟨hs.mfderivToContinuousLinearEquiv (by simp) q, rfl⟩
  have hpush (q : M) : mfderiv (𝓡 3) (𝓡 3) s q (W q) = V (s q) :=
    (hinv q).self_apply_inverse _
  refine ⟨W, ?_, fun t ht q => ⟨?_, ?_, ?_⟩⟩
  · intro q
    exact (hV (s q)).mpullback_vectorField_preimage (hs.contMDiff q) (hinv q) (by simp)
  · rw [d7, hpush]
    exact (ad5 t ht (s q)).1
  · intro z
    rw [(K.flow.connection t).bgB (F.connection t)
      isOpen_univ hs.contMDiff.contMDiffOn (fun q _ => d7 t q) (mem_univ q), hpush]
    exact (ad5 t ht (s q)).2.1 _
  · intro z
    rw [(K.flow.connection t).bZP
      (F.connection t) (hs.contMDiff q) (Eventually.of_forall hinv)
      (Eventually.of_forall (d7 t)) ((hV (s q)).mdifferentiableAt (by simp))]
    rw [(ad5 t ht (s q)).2.2]
    exact map_zero _
theorem waZ
    (K : oz 3 M) (x : M) (v w : Qd (𝓡 3) x)
    (hv : (K.flow.metric 0).inner x v v = 1)
    (hw : (K.flow.metric 0).inner x w w = 1)
    (hvw : (K.flow.metric 0).inner x v w = 0)
    (hzero : (K.flow.connection 0).jW x v w v w = 0) :
    ∃ r : M → ℝ, Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ r ∧ r x = 0 ∧
      ∀ t ≤ 0,
        (K.flow.connection t).gradient r = (K.flow.connection 0).gradient r ∧
        RiemannianMetric.aJ6 (K.flow.connection t) r ∧
        RiemannianMetric.aIC (K.flow.connection t) r := by
  obtain ⟨V, hV, ad5⟩ :=
    K.wa0 x v w hv hw hvw hzero
  obtain ⟨r, hr, hrx, hdr, oR⟩ :=
    (K.flow.connection 0).sV6 hV
      (fun q z => (ad5 0 le_rfl q).2.2 z) x 0
  have lDR (t : ℝ) (ht : t ≤ 0) : (K.flow.connection t).gradient r = V := by
    funext q
    have hd : mvfderiv (𝓡 3) r q = (K.flow.metric t).inner q (V q) := by
      rw [hdr]
      ext z
      exact (K.lDN le_rfl x v w hv hw hvw hzero t ht q
        (V q) z ((a9b _ _ _).mpr (ad5 0 le_rfl q).2.1)).symm
    rw [aO.gradient, hd]
    exact ((K.flow.metric t).akx q).inverse_apply_self (V q)
  refine ⟨r, hr, hrx, fun t ht => ⟨(lDR t ht).trans oR.symm, ?_, ?_⟩⟩
  · intro q
    change (K.flow.metric t).inner q ((K.flow.connection t).gradient r q)
      ((K.flow.connection t).gradient r q) = 1
    rw [lDR t ht]
    exact (ad5 t ht q).1
  · intro q a b
    rw [(K.flow.connection t).aHf (hr q),
      lDR t ht, (ad5 t ht q).2.2]
    simp
end PoincareMT.oz
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M} {t epsilon C C' : ℝ}
def dcn.bkZ
    (N : dcn K t epsilon C) (hC : C ≤ C') :
    dcn K t epsilon C' := by
  refine {
    N with
    an2 := N.an2.trans_le hC
    aan := N.aan.trans hC
    jJK := N.jJK.trans_le ?_
    aKj := fun x hx y hy => (N.aKj x hx y hy).trans
      (mul_le_mul_of_nonneg_right hC (N.ahx x hx).le)
    aUB := N.aUB.trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)
    aND := fun x hx => (N.aND x hx).trans
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (N.ahx x hx).le _))
    aUC := fun x hx => (N.aUC x hx).trans
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
    lCe := ?_
  }
  · have hpos := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le N.jJK)
    have jg : 0 ≤ aem (K.flow.metric t) (K.flow.connection t)
        N.cap.carrier ^ (-1 / 2 : ℝ) :=
      (pos_of_mul_pos_right hpos N.an2.le).le
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC jg)
  · intro y hy
    obtain ⟨r, hr, jg, hball, hcompact, z9⟩ := N.lCe y hy
    exact ⟨r, hr, jg, hball, hcompact,
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (inv_anti₀ N.an2 hC) (pow_nonneg hr.le 3))).trans z9⟩
def dcm.bkZ
    (N : dcm K t epsilon C) (hC : C ≤ C') :
    dcm K t epsilon C' := {
  N with
  an2 := N.an2.trans_le hC
  as9 := N.as9.bkZ hC
  azi := N.azi.bkZ hC
}
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem wgk
    (P : aJL.{u})
    {kappa r : ℝ} (aaS : 0 < kappa) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : awl kappa,
      ∀ x ∈ (B.flow.flow.metric 0).ball B.base r,
        (B.flow.flow.connection 0).aF x ≤ C := by
  classical
  by_contra h
  push Not at h
  have hbad (k : ℕ) : ∃ B : awl kappa,
      ∃ x ∈ (B.flow.flow.metric 0).ball B.base r,
        (k : ℝ) + 1 < (B.flow.flow.connection 0).aF x :=
    h ((k : ℝ) + 1) (by positivity)
  choose B x hx hscalar using hbad
  let S : ami kappa := ⟨aaS, B⟩
  obtain ⟨L⟩ := P.cSn ⟨kappa, aaS, S⟩
  obtain ⟨C, _, hC⟩ := L.lEN r hr
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hbound := hC k (x k) (hx k)
  have abo := hscalar k
  dsimp [S] at hbound
  linarith
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
theorem wgl
    (P : aJL.{u})
    {kappa r : ℝ} (aaS : 0 < kappa) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa →
        (K.flow.connection 0).aF p = 1 →
        ∀ x ∈ (K.flow.metric 0).ball p r,
          (K.flow.connection 0).aF x ≤ C := by
  obtain ⟨C, hC, hbound⟩ := wgk P aaS hr
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aUG aiA x hx
  let : T2Space (Shrink.{0} M) :=
    (Poincare.Topology.SecondCountable.bBI M).t2Space
  let : SecondCountableTopology (Shrink.{0} M) :=
    (Poincare.Topology.SecondCountable.bBI M).symm.isEmbedding.secondCountableTopology
  have hconnected : IsConnected (Set.univ : Set (Shrink.{0} M)) := by
    simpa only [Set.image_univ, EquivLike.range_eq_univ] using
      isConnected_univ.image (Poincare.Topology.SecondCountable.bBI M)
        (Poincare.Topology.SecondCountable.bBI M).continuous.continuousOn
  let : Qh (Shrink.{0} M) := connectedSpace_iff_univ.mpr hconnected
  let Ks : oz 3 (Shrink.{0} M) := {
    flow := K.flow.shrink
    kappa := kappa
    aqS := aaS
    complete := fun t ht ↦ (K.flow.e8C t).mpr (K.complete t ht)
    au2 := fun t ht y ↦
      (K.flow.fMl t y).mpr
        (K.au2 t ht ((equivShrink M).symm y))
    a72 := by
      intro t ht
      obtain ⟨D, hD, hbound⟩ := K.a72 t ht
      refine ⟨D, hD, fun y ↦ ?_⟩
      simpa only [bY.cQ5] using
        hbound ((equivShrink M).symm y)
    a6N := by
      intro t ht
      obtain ⟨y, hy⟩ := K.a6N t ht
      exact ⟨equivShrink M y, by simpa only [bY.cQ5,
        Equiv.symm_apply_apply] using hy⟩
    asd := by
      intro r0 hr0 t ht q s hs h6h kq
      rw [auP, bY.eOf,
        ← auP]
      apply aUG r0 hr0 t ht ((equivShrink M).symm q) s hs h6h
      intro a ha y hy
      have hy' : equivShrink M y ∈ (K.flow.shrink.metric t).ball q s := by
        change (K.flow.shrink.metric t).edist q (equivShrink M y) < _
        simpa only [bY.cj6, Equiv.symm_apply_apply,
          RiemannianMetric.ball, Set.mem_ofPred_eq] using hy
      simpa only [bY.cQ5, Equiv.symm_apply_apply] using
        kq a ha (equivShrink M y) hy'
  }
  let Crr : d5 3 := {
    carrier := Shrink.{0} M
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := inferInstance
    chartedSpace := inferInstance
    isManifold := inferInstance
    t2Space := inferInstance
    t3Space := inferInstance
    abd := inferInstance
    connected := hconnected
  }
  let B : awl kappa := {
    carrier := Crr
    connectedSpace := inferInstance
    flow := Ks
    base := equivShrink M p
    dct := rfl
    bC9 := by
      change (K.flow.shrink.connection 0).aF (equivShrink M p) = 1
      rw [bY.dw6, Equiv.symm_apply_apply]
      exact aiA
  }
  have hx' : equivShrink M x ∈ (B.flow.flow.metric 0).ball B.base r := by
    change (K.flow.shrink.metric 0).edist (equivShrink M p) (equivShrink M x) < _
    simpa only [bY.cj6, Equiv.symm_apply_apply,
      RiemannianMetric.ball, Set.mem_ofPred_eq] using hx
  have akj := hbound B (equivShrink M x) hx'
  change (K.flow.shrink.connection 0).aF (equivShrink M x) ≤ C at akj
  simpa only [bY.dw6, Equiv.symm_apply_apply] using akj
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFS
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M} {p : M} {b epsilon : ℝ}
def wcY
    (A : aFS K p b)
    (N : amh A.target 0 epsilon) (hcenter : N.center = p) :
    d9 (K.flow.metric b) := by
  let R := (K.flow.connection b).aF p
  have hR : 0 < R := by simpa only [R, A.baS] using A.iO
  have baI : N.adU.center = p := N.bhz.trans hcenter
  have bSY : N.adU.scale = 1 := by
    rw [N.adU.aye, N.bPO, baI,
      A.bk0, Real.one_rpow]
  have jg : (R ^ (-1 / 2 : ℝ))⁻¹ ^ 2 = R := by
    rw [neg_div, Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    norm_num
  refine {
    N.adU with
    scale := R ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := p
    connection := K.flow.connection b
    aiy := hR
    aye := rfl
    aay := by
      exact (congrArg (fun x : M => x ∈ N.adU.lK) baI).mp
        N.adU.aay
    aj0 := ⟨?_⟩
  }
  have lZ := N.adU.aj0.close
  rw [bSY] at lZ
  simp only [inv_one, one_pow, one_mul] at lZ
  convert lZ using 1
  funext z v w
  rw [jg]
  change R * (K.flow.metric b).inner _ _ _ = (A.target.flow.metric 0).inner _ _ _
  rw [A.ahN, zero_div, add_zero, A.baS]
def gCB
    (A : aFS K p b) (hb : b ≤ 0)
    (N : amh A.target 0 epsilon) (hcenter : N.center = p) :
    amh K b epsilon := by
  refine {
    agF := hb
    center := p
    duration := A.scale⁻¹
    cRJ := inv_pos.mpr A.iO
    d92 := by rw [← A.baS, inv_mul_cancel₀ A.iO.ne']
    adU := A.wcY N hcenter
    bhz := rfl
    aZU := N.aZU
    bPO := rfl
    aj0 := ?_
  }
  have lZ := N.aj0
  rw [hcenter, A.bk0] at lZ
  simp only [div_one, zero_add, one_mul] at lZ
  convert lZ using 1
  funext s z v w
  change (K.flow.connection b).aF p *
    (K.flow.metric (b + s / (K.flow.connection b).aF p)).inner _ _ _ =
      (A.target.flow.metric s).inner _ _ _
  rw [A.ahN, A.baS]
  rfl
end PoincareMT.aFS
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
theorem oz.lCV
    (K : oz 3 M) {t : ℝ} (ht : t ≤ 0) (p : M) (r : ℝ) :
    BddAbove (range (fun x : (K.flow.metric t).ball p r =>
      (K.flow.connection t).aF x)) := by
  have hcompact := (K.flow.metric t).aLd
    (K.complete t ht) p r
  apply (hcompact.image (K.flow.connection t).ayr).bddAbove.mono
  rintro _ ⟨x, rfl⟩
  exact ⟨x, subset_closure x.property, rfl⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT
open pcb
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
theorem ais.v99
    (C : ais K)
    {N : Type v} [Qb N] [T2Space N]
    [Qx N] [Qr N]
    (E : Qw M N)
    (aa9 : ∀ p : aZ × ℝ, |p.2| ≤ 2 → C.cover p ∈ E.source) : False := by
  let j : cBt → aZ × ℝ := fun p => (p.1, p.2.val)
  have hj : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.id.prodMap
      (isOpen_Ioo (a := (-2 : ℝ)) (b := 2)).isOpenEmbedding_subtypeVal
  have pcc (p : cBt) : j (cJd p) = a0N (j p) := rfl
  have hmem (p : cBt) : C.cover (j p) ∈ E.source :=
    aa9 (j p) (abs_le.mpr ⟨p.2.property.1.le, p.2.property.2.le⟩)
  let F : cBt → E.source := fun p => ⟨C.cover (j p), hmem p⟩
  have b0K : IsLocalHomeomorph F :=
    IsLocalHomeomorph.of_comp (g := (Subtype.val : E.source → M))
      (C.aY4.isLocalHomeomorph.comp hj.isLocalHomeomorph)
      E.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      ((C.aY4.isLocalHomeomorph.continuous.comp
        hj.continuous).subtype_mk _)
  let f : cBt → N := E ∘ C.cover ∘ j
  have hf : IsLocalHomeomorph f :=
    E.isOpenEmbedding_restrict.isLocalHomeomorph.comp b0K
  apply waa f hf
  intro x y
  constructor
  · intro he
    have hc : C.cover (j x) = C.cover (j y) := E.injOn (hmem x) (hmem y) he
    rcases (C.bTA (j x) (j y)).mp hc with h | h
    · exact Or.inl (hj.injective h)
    · exact Or.inr (hj.injective (h.trans (pcc x).symm))
  · rintro (rfl | rfl)
    · rfl
    · exact congrArg E ((C.bTA (j x) (j (cJd x))).mpr
        (Or.inr (pcc x)))
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem bdZ.v96
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (T : bdZ G)
    (dTh : ∀ k, Nonempty
      (RiemannianMetric.aHG ((S.term k).flow.flow.metric 0))) :
    ¬ Nonempty (ais G.limit.flow) := by
  rintro ⟨C⟩
  have hcompact : Qi (C.cover '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
    (isCompact_univ.prod isCompact_Icc).image
      C.aY4.isLocalHomeomorph.continuous
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  obtain ⟨e, _, _, _⟩ := T.dTg
  let E := (e j).baT (mem_Iic.mpr le_rfl) (G.ae9 j)
  obtain ⟨P⟩ := dTh (G.subsequence j)
  let : Qx (S.term (G.subsequence j)).carrier.carrier :=
    P.euclidean.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  let : Qr (S.term (G.subsequence j)).carrier.carrier :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) _
  apply C.v99 E
  intro p hp
  exact hj (mem_image_of_mem C.cover ⟨mem_univ p.1, abs_le.mp hp⟩)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T3Space M]
  {g : RiemannianMetric 3 M}
theorem nJ.v6u (cap : nJ g)
    (hcomplete : mC g) (oL : Set.univ ⊆ cap.carrier) :
    Qi (Set.univ : Set M) := by
  obtain ⟨p, _⟩ := cap.aA1
  let R := cap.aan *
    aem g cap.connection cap.carrier ^ (-1 / 2 : ℝ)
  have hball : {q | g.edist p q ≤ ENNReal.ofReal R} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    have hdiam : adk g cap.carrier p q ≤
        aog g cap.carrier :=
      le_sSup ⟨(⟨p, oL (Set.mem_univ p)⟩, ⟨q, oL (Set.mem_univ q)⟩), rfl⟩
    exact ((g.bqQ cap.carrier p q).trans hdiam).trans
      cap.aPT.le
  rw [← hball]
  exact g.aEl hcomplete p R
theorem fjI.o91
    {epsilon C : ℝ} (conclusion : fjI g epsilon C)
    (hcomplete : mC g) (amp : ¬ Qi (Set.univ : Set M)) :
    (∃ iG : auu g Set.univ,
      iG.epsilon = epsilon ∧ iG.carrier = Set.univ) ∨
    (∃ iG : aKh g,
      iG.carrier = Set.univ ∧ iG.cap.epsilon = epsilon ∧
      iG.iG.epsilon = epsilon ∧ iG.cap.aan ≤ C) := by
  cases conclusion with
  | closed Y kind component whole shape =>
      exact (amp (by
        simpa only [Set.eq_univ_of_univ_subset whole] using component.compact)).elim
  | noncompact certificate =>
      rcases certificate.shape with ⟨cap, o7, hepsilon, hconstant, ayi⟩ |
        ⟨iG, o7, hepsilon, ajU, hconstant, ayi⟩
      · exact (amp (cap.v6u hcomplete
          (by simpa only [o7] using certificate.whole))).elim
      · exact Or.inr ⟨iG, o7.trans (Set.eq_univ_of_univ_subset certificate.whole),
          hepsilon, ajU, hconstant⟩
  | iG iG hepsilon o7 =>
      exact Or.inl ⟨iG, hepsilon, o7⟩
  | fibration fibration hepsilon o7 =>
      exact (amp (by simpa only [o7] using fibration.compact)).elim
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
theorem jJ1 (C : ais K)
    {t : ℝ} (ht : t ≤ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : M, (K.flow.connection t).aF x = R := by
  obtain ⟨R, hR, hscalar⟩ :=
    (bXu _).mp (C.sphere.round t ht)
  refine ⟨R, hR, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := C.a5J x
  rw [C.lCx ht p, hscalar]
theorem aMm (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x y : M) :
    (K.flow.connection t).aF x =
      (K.flow.connection t).aF y := by
  obtain ⟨R, _, hR⟩ := C.jJ1 ht
  rw [hR x, hR y]
theorem cbB (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    0 < (K.flow.connection t).aF x := by
  obtain ⟨R, hR, hscalar⟩ := C.jJ1 ht
  rw [hscalar x]
  exact hR
theorem fSu (C : ais K)
    {t : ℝ} (ht : t ≤ 0) {X : Set M} (hX : X.Nonempty) (p : M) :
    aem (K.flow.metric t) (K.flow.connection t) X =
      (K.flow.connection t).aF p := by
  obtain ⟨x, hx⟩ := hX
  let : Nonempty X := ⟨⟨x, hx⟩⟩
  have heq : (fun z : X => (K.flow.connection t).aF z.1) =
      fun _ => (K.flow.connection t).aF p :=
    funext fun z => C.aMm ht z.1 p
  rw [aem, heq]
  simp
theorem jJ2 (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    aje (K.flow.metric t) (K.flow.connection t) x = 0 := by
  obtain ⟨R, _, hR⟩ := C.jJ1 ht
  have heq : (K.flow.connection t).aF = fun _ => R := funext hR
  unfold aje
  rw [heq]
  simp only [mvfderiv_const]
  rcases isEmpty_or_nonempty
      {v : Qd (𝓡 3) x // (K.flow.metric t).inner x v v = 1} with h | h
  · rw [Set.range_eq_empty_iff.mpr h]
    exact Real.sSup_empty
  · simp
theorem pae (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    (K.flow.connection t).laplacian (K.flow.connection t).aF x = 0 := by
  obtain ⟨R, _, hR⟩ := C.jJ1 ht
  have heq : (K.flow.connection t).aF = fun _ => R := funext hR
  rw [heq]
  simp [aO.laplacian, aO.k8,
    aO.axg, mvfderiv_const]
theorem eR9 (C : ais K)
    (P : aJL.{u})
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    |(K.flow.connection t).laplacian (K.flow.connection t).aF x +
      2 * (K.flow.connection t).z6 x| ≤
        2 * (K.flow.connection t).aF x ^ 2 := by
  have hD := P.acO 3 M (K.flow.metric t) (K.flow.connection t)
  have m5 : ∀ v : Qd (𝓡 3) x,
      0 ≤ (K.flow.connection t).e4 x v v := fun v =>
    ((K.flow.connection t).aH9 hD x
      (K.au2 t ht x) v).1
  have hnorm :=
    (K.flow.connection t).dDg hD x m5
  have bz3 : 0 ≤ (K.flow.connection t).z6 x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [C.pae ht x, zero_add,
    abs_of_nonneg (mul_nonneg (by norm_num) bz3)]
  linarith
end PoincareMT.ais
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
noncomputable def cg0 (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (R s : ℝ) (hR : 0 < R) : e8 → M :=
  C.cover ∘ a.prodCongr (eR7 R s hR)
theorem gCF (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (R s : ℝ) (hR : 0 < R) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (C.cg0 a R s hR) := by
  intro z
  exact ((a.prodCongr (eR7 R s hR)).isLocalDiffeomorph z).comp
    (𝓡 3) M (C.aY4 _)
theorem v6y (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {R s epsilon : ℝ} (hR : 0 < R) (hs : epsilon⁻¹ / Real.sqrt R ≤ s) :
    InjOn (C.cg0 a R s hR) (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) := by
  let b := a.prodCongr (eR7 R s hR)
  have hpos (z : e8) (hz : z ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) :
      0 < (b z).2 := by
    change 0 < s + z.2 / Real.sqrt R
    have h := div_lt_div_of_pos_right hz.2.1 (Real.sqrt_pos.mpr hR)
    rw [neg_div] at h
    linarith
  intro z hz w hw heq
  rcases (C.bTA (b z) (b w)).mp heq with h | h
  · exact b.injective h.symm
  · have w8 : (b w).2 = -(b z).2 := congrArg Prod.snd h
    have hzpos := hpos z hz
    have ar3 := hpos w hw
    linarith
noncomputable def eu4 (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {R s epsilon : ℝ} (hR : 0 < R) (hs : epsilon⁻¹ / Real.sqrt R ≤ s) :
    Qw e8 M :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((C.v6y a hR hs).toPartialEquiv _ _)
    (C.gCF a R s hR).contMDiff.continuous.continuousOn
    (C.gCF a R s hR).isOpenMap
    (isOpen_univ.prod isOpen_Ioo)
@[simp] theorem ae4A (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {R s epsilon : ℝ} (hR : 0 < R) (hs : epsilon⁻¹ / Real.sqrt R ≤ s)
    (z : e8) :
    C.eu4 a hR hs z = C.cg0 a R s hR z := rfl
@[simp] theorem ae4B (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {R s epsilon : ℝ} (hR : 0 < R) (hs : epsilon⁻¹ / Real.sqrt R ≤ s) :
    (C.eu4 a hR hs).source = univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := rfl
theorem v6w (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {R s epsilon : ℝ} (hR : 0 < R) (hs : epsilon⁻¹ / Real.sqrt R ≤ s) :
    Ql (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (C.eu4 a hR hs).symm (C.eu4 a hR hs).target := by
  let e := C.eu4 a hR hs
  intro x hx
  let hf := C.gCF a R s hR (e.symm x)
  have he : C.cg0 a R s hR (e.symm x) = x := e.right_inv hx
  have hlocal := hf.localInverse_contMDiffAt
  rw [he] at hlocal
  apply (hlocal.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_target.mem_nhds hx,
    (e.continuousAt_symm hx).preimage_mem_nhds
      (hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target)] with y hy v6z
  have h := hf.localInverse_left_inv v6z
  have hey : C.cg0 a R s hR (e.symm y) = y := e.right_inv hy
  rw [hey] at h
  exact h.symm
theorem lCB (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {R : ℝ} (hR : 0 < R) (s l u : ℝ) :
    C.cg0 a R s hR '' (univ ×ˢ Ioo l u) =
      C.cover '' (univ ×ˢ Ioo (s + l / Real.sqrt R) (s + u / Real.sqrt R)) := by
  have yT := Real.sqrt_pos.mpr hR
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(a z.1, s + z.2 / Real.sqrt R), ⟨mem_univ _, ?_⟩, rfl⟩
    have hl := div_lt_div_of_pos_right hz.2.1 yT
    have hu := div_lt_div_of_pos_right hz.2.2 yT
    constructor <;> dsimp only <;> linarith
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(a.symm z.1, (z.2 - s) * Real.sqrt R), ⟨mem_univ _, ?_⟩, ?_⟩
    · constructor
      · exact (div_lt_iff₀ yT).mp (by linarith [hz.2.1])
      · exact (lt_div_iff₀ yT).mp (by linarith [hz.2.2])
    · change C.cover (a (a.symm z.1), s + (z.2 - s) * Real.sqrt R / Real.sqrt R) =
        C.cover z
      rw [a.apply_symm_apply, mul_div_cancel_right₀ _ yT.ne', add_sub_cancel,
        Prod.mk.eta]
theorem v6A (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {R : ℝ} (hR : 0 < R) (s : ℝ) :
    C.cg0 a R s hR '' (univ ×ˢ ({0} : Set ℝ)) =
      C.cover '' (univ ×ˢ ({s} : Set ℝ)) := by
  ext x
  constructor
  · rintro ⟨⟨q, z⟩, ⟨_, hz⟩, rfl⟩
    obtain rfl : z = 0 := hz
    refine ⟨(a q, s), ⟨mem_univ _, mem_singleton _⟩, ?_⟩
    change C.cover (a q, s) = C.cover (a q, s + 0 / Real.sqrt R)
    rw [zero_div, add_zero]
  · rintro ⟨⟨q, z⟩, ⟨_, hz⟩, rfl⟩
    have hzs : z = s := hz
    subst z
    refine ⟨(a.symm q, 0), ⟨mem_univ _, mem_singleton _⟩, ?_⟩
    change C.cover (a (a.symm q), s + 0 / Real.sqrt R) = C.cover (q, s)
    rw [a.apply_symm_apply, zero_div, add_zero]
theorem v6B (C : ais K)
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {R s epsilon : ℝ} (hR : 0 < R) (hs : epsilon⁻¹ / Real.sqrt R ≤ s) :
    (C.eu4 a hR hs).target =
      C.cover '' (univ ×ˢ Ioo (s - epsilon⁻¹ / Real.sqrt R)
        (s + epsilon⁻¹ / Real.sqrt R)) := by
  rw [← (C.eu4 a hR hs).image_source_eq_target]
  change C.cg0 a R s hR '' (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) = _
  rw [C.lCB, neg_div, ← sub_eq_add_neg]
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure aXn : Prop where
  acO :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g), D.adt
  azp :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J),
      Ql ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M ↦ (F.connection p.1).aF p.2) (J ×ˢ Set.univ)
  ay4 :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J → ∀ x : M,
      HasDerivWithinAt (fun s ↦ (F.connection s).aF x)
        ((F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x) J t
  bSP :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v₁ v₂ v₃ v₄ : Qd (𝓡 3) x),
      HasDerivWithinAt (fun s ↦ (F.connection s).jW x v₁ v₂ v₃ v₄)
        ((F.connection t).agS (F.connection t).wX x
          ![v₁, v₂, v₃, v₄] + (F.connection t).aMV x v₁ v₂ v₃ v₄) J t
  bmQ :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 3 M),
      ∀ t b : ℝ, t ≤ b → b ≤ 0 → ∀ x : M,
        (K.flow.connection t).iQ x ≤
          (K.flow.connection b).aF x
  normalization :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 3 M) (p : M) (b : ℝ), b ≤ 0 →
        Nonempty (aFS K p b)
  cSm :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 2)) M]
      [Qe (𝓡 2) ∞ M] [Qf M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 2 M),
      Nonempty (bC7 K)
  boU :
    ∃ d91 : ℝ, 0 < d91 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        [Qh M]
        (K : oz 3 M),
        ¬ aWx K → aBl K.flow d91
  cSn :
    ∀ N : fSj,
      Nonempty (fjH N)
  lCb :
    ∀ {M₃ : Type u} [Qb M₃]
      [Qc (Qa ℝ (Fin 3)) M₃]
      [Qe (𝓡 3) ∞ M₃] [Qf M₃] [Qg M₃]
      [T2Space M₃] [T3Space M₃] [SecondCountableTopology M₃]
      [Qh M₃]
      {S : akq 3 M₃}
      (G : apL S),
      ∀ input : eR1 G, jJH input
  v5P :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
        [T2Space M] [T3Space M],
        ∀ g : RiemannianMetric 3 M, ∀ H : axp g,
          H.epsilon ≤ l8 →
            (∀ N ∈ H.vP, N.IsSeparating) →
              Nonempty (etJ g H)
  fSk :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (H : avV g),
        H.epsilon ≤ l8 → H.jJI →
          Nonempty (fjI g H.epsilon H.aan)
  v5Q :
    ∃ a9d : ℝ, 0 < a9d ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ a9d →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Qh M],
            ∀ K : oz 3 M,
              ¬ Qi (Set.univ : Set M) →
              aRm K →
              Nonempty (fjJ K epsilon C₀)
  jJJ :
    ∃ btK : ℝ, 0 < btK ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ btK →
        ∃ C₁ : ℝ, 0 < C₁ ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Qh M],
            ∀ K : oz 3 M,
              Qi (Set.univ : Set M) →
              Nonempty (lCd K epsilon C₁)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure dS5 : Prop where
  acO :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g), D.adt
  ay4 :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J → ∀ x : M,
      HasDerivWithinAt (fun s ↦ (F.connection s).aF x)
        ((F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x) J t
  bmQ :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 3 M),
      ∀ t b : ℝ, t ≤ b → b ≤ 0 → ∀ x : M,
        (K.flow.connection t).iQ x ≤
          (K.flow.connection b).aF x
  normalization :
    ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 3 M) (p : M) (b : ℝ), b ≤ 0 →
        Nonempty (aFS K p b)
  boU :
    ∃ d91 : ℝ, 0 < d91 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        [Qh M]
        (K : oz 3 M),
        ¬ aWx K → aBl K.flow d91
  cSn :
    ∀ N : fSj,
      Nonempty (fjH N)
theorem aJL.eR5
    (P : aJL.{u}) : dS5.{u} where
  acO := P.acO
  ay4 := P.ay4
  bmQ := P.bmQ
  normalization := P.normalization
  boU := P.boU
  cSn := P.cSn
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option maxSynthPendingDepth 12
open scoped BigOperators
namespace PoincareMT.d9
open aaI
private theorem jLl (a b c d : ℝ) :
    |a * b - c * d| ≤ |a| * |b - d| + |a - c| * |d| := by
  calc
    _ = |a * (b - d) + (a - c) * d| := by congr 1; ring
    _ ≤ |a * (b - d)| + |(a - c) * d| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul]
private theorem lFA {f : Fin 3 → Fin 3 → ℝ} {C : ℝ}
    (h : ∀ i j, |f i j| ≤ C) : |∑ i, ∑ j, f i j| ≤ 9 * C := by
  calc
    _ ≤ ∑ i, ∑ j, |f i j| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, C :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring
private theorem whe (i : Fin 3) :
    ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa using PiLp.norm_apply_le v i
private theorem lFB
    (I : (Qa ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] Qa ℝ (Fin 3))
    {C : ℝ} (hI : ‖I‖ ≤ C) (i j : Fin 3) :
    |EuclideanSpace.proj j (I (EuclideanSpace.proj i))| ≤ C := by
  have hC := (norm_nonneg _).trans hI
  calc
    _ ≤ ‖I (EuclideanSpace.proj i)‖ := PiLp.norm_apply_le _ j
    _ ≤ ‖I‖ * ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ := I.le_opNorm _
    _ ≤ C * 1 := mul_le_mul hI (whe i) (norm_nonneg _) hC
    _ = C := mul_one _
theorem whb {J J₀ : afh 3} {δ K : ℝ}
    (hδ : 0 ≤ δ) (aBe : δ ≤ 1)
    (hg : ‖J.1‖ ≤ 3) (hi : ‖J.1.inverse‖ ≤ 2)
    (hi₀ : ‖J₀.1.inverse‖ ≤ 1) (hdi : ‖J.1.inverse - J₀.1.inverse‖ ≤ 2 * δ)
    (fO : ‖J.2.1‖ ≤ δ) (cIQ : J₀.2.1 = 0)
    (kJ : ‖J.2.2 - J₀.2.2‖ ≤ δ) (jLk : ‖J₀.2.2‖ ≤ K) :
    |nD.bJf J - nD.bJf J₀| ≤ (20088 + 972 * K) * δ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans jLk
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (i : Fin 3) : ‖b i‖ ≤ 1 := by simp [b]
  let I := fun (J : afh 3) (i j : Fin 3) =>
    EuclideanSpace.proj j (J.1.inverse (EuclideanSpace.proj i))
  have hI (i j : Fin 3) : |I J i j| ≤ 2 := lFB _ hi i j
  have hI₀ (i j : Fin 3) : |I J₀ i j| ≤ 1 := lFB _ hi₀ i j
  have hdI (i j : Fin 3) : |I J i j - I J₀ i j| ≤ 2 * δ := by
    simpa only [I, sub_apply, map_sub] using
      lFB _ hdi i j
  have hR (i j k l : Fin 3) :
      |aY3 J (b i) (b k) (b j) (b l) -
        aY3 J₀ (b i) (b k) (b j) (b l)| ≤ 62 * δ :=
    wg3 hδ aBe hg hi fO cIQ kJ _ _ _ _
      (hb i) (hb k) (hb j) (hb l)
  have hR₀ (i j k l : Fin 3) : |aY3 J₀ (b i) (b k) (b j) (b l)| ≤ 2 * K :=
    wg2 cIQ jLk _ _ _ _ (hb i) (hb k) (hb j) (hb l)
  have m5 (i j : Fin 3) : |byo J (b i) (b j) - byo J₀ (b i) (b j)| ≤
      (1116 + 36 * K) * δ := by
    simp only [byo, ← Finset.sum_sub_distrib]
    apply (lFA (C := (124 + 4 * K) * δ) ?_).trans_eq (by ring)
    intro k l
    calc
        _ ≤ |I J k l| * |aY3 J (b i) (b k) (b j) (b l) -
            aY3 J₀ (b i) (b k) (b j) (b l)| +
            |I J k l - I J₀ k l| * |aY3 J₀ (b i) (b k) (b j) (b l)| :=
          jLl _ _ _ _
        _ ≤ 2 * (62 * δ) + (2 * δ) * (2 * K) := by
          gcongr
          exact hI k l
          exact hR i j k l
          exact hdI k l
          exact hR₀ i j k l
        _ = _ := by ring
  have whf (i j : Fin 3) : |byo J₀ (b i) (b j)| ≤ 18 * K := by
    apply (lFA (C := 2 * K) ?_).trans_eq (by ring)
    intro k l
    rw [abs_mul]
    exact (mul_le_mul (hI₀ k l) (hR₀ i j k l) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp only [nD.bJf, ← Finset.sum_sub_distrib]
  apply (lFA (C := (2232 + 108 * K) * δ) ?_).trans_eq (by ring)
  intro i j
  calc
      _ ≤ |I J i j| * |byo J (b i) (b j) - byo J₀ (b i) (b j)| +
          |I J i j - I J₀ i j| * |byo J₀ (b i) (b j)| := jLl _ _ _ _
      _ ≤ 2 * ((1116 + 36 * K) * δ) + (2 * δ) * (18 * K) := by
        gcongr
        exact hI i j
        exact m5 i j
        exact hdI i j
        exact whf i j
      _ = _ := by ring
end PoincareMT.d9
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
open Poincare.Riemannian.ayY
universe u
namespace PoincareMT.d9
theorem whP :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {M : Type u} [Qu M] [Qh M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qf M] [Qg M] {g : RiemannianMetric 3 M}
        (N : d9 g) (D : aO g),
        mC g →
        (∀ x y : M, dist x y = (g.edist x y).toReal) →
        ∀ {ray : ℝ → M}, a3Q ray → N.epsilon ≤ ε₀ →
        ∀ {A B : Set M}, IsOpen A → frontier A = N.lK →
        Qi (closure A) →
        ((N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B) ∨
          (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A)) →
        ∀ {σ : ℝ},
        ((σ = -1 ∧ N.region (-N.epsilon⁻¹) 0 ⊆ A) ∨
          (σ = 1 ∧ N.region 0 N.epsilon⁻¹ ⊆ A)) →
        ∀ᵐ x ∂(g.e6.restrict N.carrier),
          (N.dD x).2 ∈ Ioo (-1) 1 →
          ∃ a : Qd (𝓡 3) x,
            g.cV x (σ • D.gradient (aiH ray) x - a) ≤ 1 / 4 ∧
            mvfderiv (𝓡 3) (fun y => (N.dD y).2) x a = N.scale⁻¹ := by
  obtain ⟨εa, hεa, aRQ⟩ := pfX.{u}
    (show (0 : ℝ) < 1 / 4 by norm_num)
  let ε₀ := min εa (min (1 / 4) (1 / (4 * a7X * (2 * Real.pi + 2))))
  have hε₀ : 0 < ε₀ := lt_min hεa (lt_min (by norm_num)
    (by have := dnA; positivity))
  refine ⟨ε₀, hε₀, ?_⟩
  intro M _ _ _ _ _ _ g N D hc hdist ray acX hN A B hA cW hAc kF σ ayi
  have hNa : N.epsilon ≤ εa := hN.trans (min_le_left _ _)
  have hNq : N.epsilon ≤ 1 / 4 :=
    hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNs : N.epsilon ≤ 1 / (4 * a7X * (2 * Real.pi + 2)) :=
    hN.trans ((min_le_right _ _).trans (min_le_right _ _))
  have zO (p q : M) : |aiH ray p - aiH ray q| ≤ (g.edist p q).toReal := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hdist] using
      (dxm acX).dist_le_mul p q
  filter_upwards [ae_restrict_of_ae (g.kVu zO),
    ae_restrict_mem N.rO.measurableSet] with x hf hx
  intro gwf
  obtain ⟨L, γ, τ, hL, atN, hτ, hγ0, ow, o7, oM, _, ahG,
      _, oC, j6, mJ, _, aAg⟩ :=
    N.whD D hc hdist acX hNq hNs hA cW hAc
      kF hx (abs_le.mpr ⟨gwf.1.le, gwf.2.le⟩) hf
  subst x
  have hε := N.epsilon_pos
  have pfY : τ = 1 ∨ τ = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hτ
  have jU := (N.aa3 _ (o7 ⟨hL.le, le_rfl⟩)).2
  have hτσ : τ = -σ := by
    rcases ayi with ⟨rfl, hneg⟩ | ⟨rfl, hpos⟩
    · rcases pfY with rfl | rfl
      · norm_num
      · exfalso
        apply j6 (hneg ⟨o7 ⟨hL.le, le_rfl⟩, jU.1, ?_⟩)
        rw [mJ]
        exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    · rcases pfY with rfl | rfl
      · exfalso
        apply j6 (hpos ⟨o7 ⟨hL.le, le_rfl⟩, ?_, jU.2⟩)
        rw [mJ]
        positivity
      · norm_num
  have hax := aRQ N hNa atN ow (fun t ht => o7 ht) oM ahG
    hτ aAg 0 ⟨le_rfl, hL.le⟩
  rw [oC, hτσ] at hax
  simp only [neg_smul, smul_neg, neg_neg] at hax
  let a : Qd (𝓡 3) (γ 0) := N.scale⁻¹ •
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO
      (N.dD (γ 0)) (0, 1)
  refine ⟨a, ?_, ?_⟩
  · exact hax.le
  · have hd := N.jB0 (N.aa3 (γ 0) hx) (0, 1)
    rw [N.aif hx] at hd
    change mvfderiv (𝓡 3) (fun y => (N.dD y).2) (γ 0)
      (N.scale⁻¹ • _) = N.scale⁻¹
    rw [map_smul, smul_eq_mul]
    exact (congrArg (fun t : ℝ => N.scale⁻¹ * t) hd).trans (mul_one _)
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.d9
section Topological
variable {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] {g : RiemannianMetric 3 M}
theorem lF2
    (N : d9 g) (D : aO g) (A : Set M)
    {φ : ℝ → ℝ} (hφ : Qo ℝ ∞ φ) {x : M} (hx : x ∈ N.carrier) :
    D.gradient (N.aLr A φ) x = D.gradient (N.boK φ) x := by
  rw [N.pf4 D A hφ hx, N.fgU D hφ hx]
theorem lF3
    (N : d9 g) (D : aO g) (A : Set M)
    {φ : ℝ → ℝ} (hφ : Qo ℝ ∞ φ) {x : M} (hx : x ∈ N.carrier) :
    D.gradient (N.aLr A (fun s => 1 - φ s)) x =
      -D.gradient (N.boK φ) x := by
  rw [N.pf4 D A (contDiff_const.sub hφ) hx,
    N.fgU D hφ hx,
    deriv_const_sub, neg_smul]
end Topological
variable {M : Type*} [Qu M] [T3Space M] [Qh M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] {g : RiemannianMetric 3 M}
theorem wjr
    (N : d9 g) (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : Poincare.Riemannian.ayY.a3Q ray)
    (A : Set M) {L : ℝ} (hL : 0 < L) (hLe : L ≤ N.epsilon⁻¹)
    {ψ : ℝ → ℝ}
    (hψ : ψ = bd1 L ∨ ψ = fun s => 1 - bd1 L s)
    (hI : IntegrableOn (fun x => mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N.aLr A ψ) x)) N.carrier g.e6) :
    (∫ x in N.carrier, |mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N.aLr A ψ) x)| ∂g.e6) ≤
      (N.scale * Real.sqrt (1 + N.epsilon)) ^ 3 *
        (cbJ.toReal *
          (N.scale * Real.sqrt (1 - N.epsilon))⁻¹) := by
  have heq : (fun x => |mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N.aLr A ψ) x)|) =ᵐ[g.e6.restrict N.carrier]
      fun x => |mvfderiv (𝓡 3) (Poincare.Riemannian.ayY.aiH ray) x
        (D.gradient (N.boK (bd1 L)) x)| := by
    filter_upwards [ae_restrict_mem N.rO.measurableSet] with x hx
    rcases hψ with rfl | rfl
    · rw [N.lF2 D A
        (c19 L) hx]
    · rw [N.lF3 D A
        (c19 L) hx, map_neg, abs_neg]
  have hbase : IntegrableOn (fun x => mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N.boK (bd1 L)) x))
      N.carrier g.e6 := by
    rcases hψ with rfl | rfl
    · apply hI.congr
      filter_upwards [ae_restrict_mem N.rO.measurableSet] with x hx
      rw [N.lF2 D A
        (c19 L) hx]
    · apply hI.neg.congr
      filter_upwards [ae_restrict_mem N.rO.measurableSet] with x hx
      change -mvfderiv (𝓡 3) (Poincare.Riemannian.ayY.aiH ray) x
          (D.gradient (N.aLr A (fun s => 1 - bd1 L s)) x) = _
      rw [N.lF3 D A
        (c19 L) hx, map_neg, neg_neg]
  rw [integral_congr_ae heq]
  exact N.wiE D hc hdist acX hL hLe hbase
theorem wjq
    (N : d9 g) (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : Poincare.Riemannian.ayY.a3Q ray)
    (A : Set M) {L : ℝ} (hL : 0 < L) (hLe : L ≤ N.epsilon⁻¹)
    {ψ : ℝ → ℝ}
    (hψ : ψ = bd1 L ∨ ψ = fun s => 1 - bd1 L s)
    (hI : IntegrableOn (fun x => mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N.aLr A ψ) x)) N.carrier g.e6) :
    |∫ x in N.carrier, mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N.aLr A ψ) x) ∂g.e6| ≤
      (N.scale * Real.sqrt (1 + N.epsilon)) ^ 3 *
        (cbJ.toReal *
          (N.scale * Real.sqrt (1 - N.epsilon))⁻¹) := by
  exact abs_integral_le_integral_abs.trans
    (N.wjr D hc hdist acX A hL hLe hψ hI)
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
open Poincare.Riemannian.ayY
namespace PoincareMT.d9
variable {M : Type*} [Qu M] [T3Space M] [Qh M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] {g : RiemannianMetric 3 M}
private theorem wjs
    (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hm : D.bKS) {ray : ℝ → M} (acX : a3Q ray)
    {T : M → ℝ} (hT : Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ T)
    (hcompact : HasCompactSupport (fun x => 1 - T x)) (ios : ∀ x, T x ≤ 1) :
    Integrable (fun x => mvfderiv (𝓡 3) (aiH ray) x
      (D.gradient T x)) g.e6 := by
  obtain ⟨hI, _⟩ := g.nQr D (by norm_num)
    hc hm hdist acX (fun x => 1 - T x) (contMDiff_const.sub hT) hcompact
    (fun x => sub_nonneg.mpr (ios x))
  have oR (x : M) : D.gradient (fun y => 1 - T y) x = -D.gradient T x := by
    apply (g.akx x).injective
    ext v
    rw [D.aha, mvfderiv_fun_sub mdifferentiableAt_const
      ((hT x).mdifferentiableAt (by simp))]
    simp only [mvfderiv_const, zero_sub, map_neg]
    change -mvfderiv (𝓡 3) T x v = -g.inner x (D.gradient T x) v
    rw [D.aha]
  apply hI.neg.congr
  filter_upwards [] with x
  change -mvfderiv (𝓡 3) (aiH ray) x
      (D.gradient (fun y => 1 - T y) x) = mvfderiv (𝓡 3) (aiH ray) x (D.gradient T x)
  rw [oR]
  simp
theorem pf7
    (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hm : D.bKS) {ray : ℝ → M} (acX : a3Q ray)
    (N : d9 g) {A B : Set M}
    (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint A B)
    (hcover : A ∪ B = N.lKᶜ)
    (kF :
      (N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B) ∨
      (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A))
    (hAc : Qi (closure A))
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hLe : L < N.epsilon⁻¹)
    (hφ : Qo ℝ ∞ φ) (hrange : ∀ s, φ s ∈ Icc 0 1)
    (hzero : ∀ s ≤ -L, φ s = 0) (hone : ∀ s, L ≤ s → φ s = 1) :
    ∃ ψ : ℝ → ℝ,
      ((N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B ∧ ψ = φ) ∨
        (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A ∧
          ψ = fun s => 1 - φ s)) ∧
      Qo ℝ ∞ ψ ∧ (∀ s, ψ s ∈ Icc 0 1) ∧
      Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ (N.aLr A ψ) ∧
      HasCompactSupport (fun x => 1 - N.aLr A ψ x) ∧
      (∀ x ∉ N.carrier, D.gradient (N.aLr A ψ) x = 0) ∧
      Integrable (fun x => mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient (N.aLr A ψ) x)) g.e6 := by
  obtain ⟨ψ, ayi, hψ, pf8, hT, hcompact, hlocal⟩ :=
    N.wjl hA hB hdisj hcover kF hAc hL hLe
      hφ hrange hzero hone
  refine ⟨ψ, ayi, hψ, pf8, hT, hcompact, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, he⟩ := hlocal x hx
    unfold aO.gradient mvfderiv
    rw [he.mfderiv_eq, he.eq_of_nhds]
    simp
  · exact wjs D hc hdist hm acX hT hcompact
      (fun x => (N.jLy pf8 x).2)
theorem whU
    (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (hm : D.bKS) {ray : ℝ → M} (acX : a3Q ray)
    (N₁ N₂ : d9 g) {A₁ B₁ A₂ B₂ : Set M} {φ₁ φ₂ : ℝ → ℝ}
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁)
    (cq4 : Disjoint A₁ B₁) (a8F : A₁ ∪ B₁ = N₁.lKᶜ)
    (bHG :
      (N₁.region (-N₁.epsilon⁻¹) 0 ⊆ A₁ ∧ N₁.region 0 N₁.epsilon⁻¹ ⊆ B₁) ∨
      (N₁.region (-N₁.epsilon⁻¹) 0 ⊆ B₁ ∧ N₁.region 0 N₁.epsilon⁻¹ ⊆ A₁))
    (wjt : Qi (closure A₁))
    {L₁ : ℝ} (hL₁ : 0 < L₁) (wju : L₁ < N₁.epsilon⁻¹)
    (hφ₁ : Qo ℝ ∞ φ₁) (iot : ∀ s, φ₁ s ∈ Icc 0 1)
    (bIb : ∀ s ≤ -L₁, φ₁ s = 0) (wjv : ∀ s, L₁ ≤ s → φ₁ s = 1)
    (hA₂ : IsOpen A₂) (hB₂ : IsOpen B₂)
    (cyp : Disjoint A₂ B₂) (cOr : A₂ ∪ B₂ = N₂.lKᶜ)
    (fDq :
      (N₂.region (-N₂.epsilon⁻¹) 0 ⊆ A₂ ∧ N₂.region 0 N₂.epsilon⁻¹ ⊆ B₂) ∨
      (N₂.region (-N₂.epsilon⁻¹) 0 ⊆ B₂ ∧ N₂.region 0 N₂.epsilon⁻¹ ⊆ A₂))
    (wjw : Qi (closure A₂))
    {L₂ : ℝ} (hL₂ : 0 < L₂) (lF1 : L₂ < N₂.epsilon⁻¹)
    (hφ₂ : Qo ℝ ∞ φ₂) (wjx : ∀ s, φ₂ s ∈ Icc 0 1)
    (dOk : ∀ s ≤ -L₂, φ₂ s = 0) (wjy : ∀ s, L₂ ≤ s → φ₂ s = 1)
    (ach : Disjoint N₁.carrier N₂.carrier)
    (hinner : N₁.carrier ⊆ A₂) (o9 : Disjoint A₁ N₂.carrier) (ake : A₁ ⊆ A₂) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ,
      ((N₁.region (-N₁.epsilon⁻¹) 0 ⊆ A₁ ∧ N₁.region 0 N₁.epsilon⁻¹ ⊆ B₁ ∧ ψ₁ = φ₁) ∨
        (N₁.region (-N₁.epsilon⁻¹) 0 ⊆ B₁ ∧ N₁.region 0 N₁.epsilon⁻¹ ⊆ A₁ ∧
          ψ₁ = fun s => 1 - φ₁ s)) ∧
      ((N₂.region (-N₂.epsilon⁻¹) 0 ⊆ A₂ ∧ N₂.region 0 N₂.epsilon⁻¹ ⊆ B₂ ∧ ψ₂ = φ₂) ∨
        (N₂.region (-N₂.epsilon⁻¹) 0 ⊆ B₂ ∧ N₂.region 0 N₂.epsilon⁻¹ ⊆ A₂ ∧
          ψ₂ = fun s => 1 - φ₂ s)) ∧
      Qo ℝ ∞ ψ₁ ∧ Qo ℝ ∞ ψ₂ ∧
      (∀ s, ψ₁ s ∈ Icc 0 1) ∧ (∀ s, ψ₂ s ∈ Icc 0 1) ∧
      Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ (N₁.aLr A₁ ψ₁) ∧
      Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ (N₂.aLr A₂ ψ₂) ∧
      (∀ x ∉ N₁.carrier, D.gradient (N₁.aLr A₁ ψ₁) x = 0) ∧
      (∀ x ∉ N₂.carrier, D.gradient (N₂.aLr A₂ ψ₂) x = 0) ∧
      Integrable (fun x => mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient (N₁.aLr A₁ ψ₁) x)) g.e6 ∧
      Integrable (fun x => mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient (N₂.aLr A₂ ψ₂) x)) g.e6 ∧
      0 ≤ (∫ x in N₁.carrier, mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient (N₁.aLr A₁ ψ₁) x) ∂g.e6) -
        (∫ x in N₂.carrier, mvfderiv (𝓡 3) (aiH ray) x
          (D.gradient (N₂.aLr A₂ ψ₂) x) ∂g.e6) := by
  obtain ⟨ψ₁, lFM, hψ₁, pf9, hT₁, c7t, kTp, hI₁⟩ :=
    pf7 D hc hdist hm acX N₁ hA₁ hB₁ cq4 a8F
      bHG wjt hL₁ wju hφ₁ iot bIb wjv
  obtain ⟨ψ₂, lFN, hψ₂, pga, hT₂, d3e, kTq, hI₂⟩ :=
    pf7 D hc hdist hm acX N₂ hA₂ hB₂ cyp cOr
      fDq wjw hL₂ lF1 hφ₂ wjx dOk wjy
  refine ⟨ψ₁, ψ₂, lFM, lFN, hψ₁, hψ₂, pf9, pga,
    hT₁, hT₂, kTp, kTq, hI₁, hI₂, ?_⟩
  have hcompact := N₁.wjc N₂ c7t d3e
  have hnonneg : ∀ x, 0 ≤ N₁.aLr A₁ ψ₁ x - N₂.aLr A₂ ψ₂ x :=
    N₁.wjd N₂ pf9 pga ach hinner o9 ake
  have aaj := (g.nQr D (by norm_num) hc hm
    hdist acX (fun x => N₁.aLr A₁ ψ₁ x - N₂.aLr A₂ ψ₂ x)
    (hT₁.sub hT₂) hcompact hnonneg).2
  rw [wiZ D N₁ N₂
    (N₁.aLr A₁ ψ₁) (N₂.aLr A₂ ψ₂)
    hT₁ hT₂ kTp kTq ach hI₁ hI₂] at aaj
  exact aaj
end PoincareMT.d9
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
namespace adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem yJk
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    {t r : ℝ} (ht : t ∈ Ioo T' T) (hr : 0 < r)
    (hcomplete : G.f9.aio (G.m4.w9 t)) :
    Tendsto (fun k => (S.flow (G.subsequence k)).gNa t r)
      atTop (𝓝 (G.m4.gNa t r)) := by
  apply Poincare.jK7 n
  · exact (G.m4.w9 t).jZ4
      hcomplete G.m4.base hr
  · intro C hC
    exact (G.gKX hT ht hcomplete hr hC).mono (fun _ h => h.1)
  · intro C hC
    exact (G.gKX hT ht hcomplete hr hC).mono (fun _ h => h.2)
end adL
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
theorem zmj
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) :
    ∃ R ρ a b : ℝ, 0 < ρ ∧ 2 * ρ < R ∧ 0 < a ∧ 0 < b ∧
      ∃ N : ℕ, ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      ∃ S : Finset C.carrier,
        F.base ∈ S ∧ (↑S : Set C.carrier) ⊆ F.azx A ∧ S.card ≤ N ∧
        ∃ Φ : S → PartialDiffeomorph (𝓡 n) (𝓡 n)
            (EuclideanSpace ℝ (Fin n)) C.carrier ∞,
          (∀ p, (Φ p).source = Metric.ball 0 R ∧
            (Φ p).target = (F.w9 0).ball p R ∧ Φ p 0 = p ∧
            ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
              (∀ a b, (F.w9 0).c7
                (extChartAt (𝓡 n) (p : C.carrier)).symm
                (extChartAt (𝓡 n) (p : C.carrier) p) (L a) (L b) = inner ℝ a b) ∧
              HasFDerivAt (fun w => extChartAt (𝓡 n) (p : C.carrier) (Φ p w))
                L.toContinuousLinearMap 0 ∧
              (∀ w ∈ Metric.ball 0 R,
                (F.w9 0).og (fun t => Φ p (t • w))
                  {t : ℝ | t • w ∈ Metric.ball 0 R}) ∧
              (∀ w ∈ Metric.ball 0 R,
                (F.w9 0).edist p (Φ p w) = ENNReal.ofReal ‖w‖) ∧
              ∀ t ∈ Ioo T' T, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v,
                a * ‖v‖ ^ 2 ≤ (F.w9 t).c7 (Φ p) x v v ∧
                (F.w9 t).c7 (Φ p) x v v ≤ b * ‖v‖ ^ 2) ∧
          (∀ p, ∀ x ∈ Metric.ball 0 (ρ / 2), ∀ y ∈ Metric.ball 0 (ρ / 2),
            Real.sqrt a * dist x y ≤ ((F.w9 0).edist (Φ p x) (Φ p y)).toReal ∧
            ((F.w9 0).edist (Φ p x) (Φ p y)).toReal ≤ Real.sqrt b * dist x y) ∧
          (∀ p, IsCompact ((Φ p) '' Metric.closedBall 0 (ρ / 4))) ∧
          F.azx A ⊆ ⋃ p, (Φ p) '' Metric.closedBall 0 (ρ / 4) := by
  classical
  obtain ⟨R, ρ, a, b, hρ, hρR, ha, hb, abp⟩ :=
    H.zmh hn hA
  obtain ⟨N, hcover⟩ := H.zlO hA
    (by positivity : 0 < ρ / 4)
  refine ⟨R, ρ, a, b, hρ, hρR, ha, hb, N + 1, ?_⟩
  filter_upwards [abp, hcover] with k mns bqR
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : T3Space C.carrier := C.t3Space
  let : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  obtain ⟨S₀, hS₀, hcard, a5N⟩ := bqR
  let S : Finset C.carrier := insert F.base S₀
  have hbase : F.base ∈ F.azx A := by
    change (F.w9 0).edist F.base F.base < ENNReal.ofReal A
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hA
  have hS : (↑S : Set C.carrier) ⊆ F.azx A := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hbase
    · exact hS₀ hp
  choose L Φ hsource htarget hzero hL hderiv ow hdist hbounds using
    fun p : S => mns p (hS p.property)
  dsimp only
  refine ⟨S, Finset.mem_insert_self _ _, hS,
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1), Φ, ?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨hsource p, htarget p, hzero p, L p, hL p, hderiv p, ow p, hdist p, hbounds p⟩
  · intro p x hx y hy
    apply (F.w9 0).toReal_edist_bounds_of_normal_pullback_bounds p (Φ p)
      (by positivity) (by linarith) ha hb.le (hsource p) (htarget p) (hdist p)
      (fun z hz v => hbounds p 0 H.aTF z ?_ v) hx hy
    exact Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz)
  · intro p
    apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (ρ / 4)).image_of_continuousOn
    apply (Φ p).contMDiffOn.continuousOn.mono
    rw [hsource p]
    exact Metric.closedBall_subset_ball (by linarith)
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (a5N hx)
    let q : S := ⟨p, Finset.mem_insert_of_mem hp⟩
    have dA0 : x ∈ (Φ q).target := by
      rw [htarget q]
      exact hxp.trans_le (ENNReal.ofReal_le_ofReal (by linarith : ρ / 4 ≤ R))
    have c0c : (Φ q).symm x ∈ Metric.ball 0 R := by
      rw [← hsource q]
      exact (Φ q).map_target dA0
    have heq : Φ q ((Φ q).symm x) = x := (Φ q).right_inv dA0
    refine mem_iUnion.mpr ⟨q, (Φ q).symm x, ?_, heq⟩
    have hnorm := hdist q ((Φ q).symm x) c0c
    rw [heq] at hnorm
    have cQ : ENNReal.ofReal ‖(Φ q).symm x‖ < ENNReal.ofReal (ρ / 4) := by
      rw [← hnorm]
      exact hxp
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (show ‖(Φ q).symm x‖ < ρ / 4 from
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp cQ).le
end PoincareMT.axa
end
end
section
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
theorem zl8
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (axL : bvE.{0})
    {A ρ R : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hρR : ρ < R) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ p ∈ F.azx A,
        ∀ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n)
            (EuclideanSpace ℝ (Fin n)) C.carrier ∞,
          Φ.source = Metric.ball 0 R → Φ.target = (F.w9 0).ball p R →
          Φ 0 = p →
          (∀ u v, (F.w9 0).c7
            (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p)
            (L u) (L v) = inner ℝ u v) →
          HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w))
            L.toContinuousLinearMap 0 →
          (∀ w ∈ Metric.ball 0 R,
            (F.w9 0).og (fun t => Φ (t • w))
              {t : ℝ | t • w ∈ Metric.ball 0 R}) →
          ∀ x ∈ Metric.closedBall 0 ρ,
            ‖iteratedFDeriv ℝ m ((F.w9 0).c7 Φ) x‖ ≤ B := by
  have hR : 0 < R := hρ.trans hρR
  choose D hD kq using fun l =>
    H.zlJ
      axL (A + R) (by positivity) l
  obtain ⟨B, hB, hbound⟩ := abq.fFi
    n m hρ hρR D (fun l => (hD l).le)
  refine ⟨B, hB, ?_⟩
  filter_upwards [(eventually_all_finite (Set.finite_Iic m)).mpr
    (fun l _ => kq l)] with k hk
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  let g := F.w9 0
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro p hp L Φ hsource htarget hzero hL hderiv ow
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ (Metric.ball 0 R) := by
    simpa only [hsource] using Φ.contMDiffOn
  have hnorm := g.bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)))
    hzero hderiv hL
  apply hbound g (F.flow.connection 0) Φ he
  · intro x hx
    exact ⟨(Φ.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      (hsource.symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  · exact hnorm
  · exact abq.eon g he ow
      (fun v hv t ht =>
        g.esR p L hzero hL hderiv ow hv ht)
  · intro l hl x hx
    apply hk l hl (Φ x)
    have hxp : Φ x ∈ g.ball p R := by
      rw [← htarget]
      exact Φ.map_source (hsource.symm ▸ hx)
    change g.edist F.base (Φ x) < ENNReal.ofReal (A + R)
    rw [ENNReal.ofReal_add hA.le hR.le]
    exact Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add hp hxp)
end PoincareMT.axa
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable
    {g₀ : k5}
    {D : ayb.{u} g₀}
    {W : aFb D.flow}
    {T : ℝ} {P : aMw D.flow T W}
    {K : aO9 D}
    {C : aRf D K}
    {H : aUv D W P K C}
    {B : aGH}
    {A : baw D W P K C H B}
    {ag7 : aVC.{u}}
    {aoN : aLi.{u}}
    {ari : a1z ag7 aoN}
    (aVL : aPQ.{u})
    (X : boD D W P K C H B A aVL.quotient ag7 ari)
    (oT : b5R.{u} aVL.quotient)
    (mK : dBo D.flow (Set.Icc 0 T))
    (lki : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : s.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice s.1).carrier)
      (hd : D.flow.parameters.delta s.1 < bST D.flow.aj5)
      (hh : D.flow.parameters.h s.1 < bSU D.flow.aj5)
      (eta : ℝ) (jh : 0 < eta) (t : Set.Icc (0 : ℝ) T)
      (iJ : s.1 - (X.dQW s hs hpost hd hh eta jh).delta < t.1)
      (aeP : t.1 < s.1)
      (aw7 : (D.flow.event s.1 hs).kQ < t.1)
      (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event s.1 hs).kQ t.1)),
      let E := (X.dQW s hs hpost hd hh eta jh).transport
        t iJ aeP aw7 hJ
      bdN aVL.quotient E.pre.metric (P.component t).basepoint E.pre.alpha =
          X.width t ∧
        bdN aVL.quotient E.post.metric
          (H.aEw s hs hpost).child.basepoint E.post.alpha = X.width s)
include oT mK lki
theorem u3c
    (s : Set.Icc (0 : ℝ) T) (hs : s.1 ∈ (↑P.lG : Set ℝ))
    (eta : ℝ) (jh : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ t : Set.Icc (0 : ℝ) T, s.1 - delta < t.1 → t.1 < s.1 →
        X.width s ≤ (1 + eta) ^ 2 * X.width t := by
  have fNi : s.1 ∈ D.flow.lG := by
    rw [P.esH] at hs
    exact hs.1
  let hpost : Nonempty (D.flow.slice s.1).carrier :=
    ⟨(P.component s).inclusion (P.component s).basepoint⟩
  obtain ⟨hd, hh⟩ := mK s.1 s.2 fNi
  let family := X.dQW s fNi hpost hd hh eta jh
  let before := (D.flow.event s.1 fNi).kQ
  have aeP : before < s.1 := (D.flow.event s.1 fNi).ag9
  let delta := min family.delta (s.1 - before)
  have hdelta : 0 < delta := lt_min family.avI (sub_pos.mpr aeP)
  refine ⟨delta, hdelta, ?_⟩
  intro t iJ hlt
  have bpW : s.1 - family.delta < t.1 := by
    have h := min_le_left family.delta (s.1 - before)
    dsimp only [delta] at iJ
    linarith
  have aw7 : before < t.1 := by
    have h := min_le_right family.delta (s.1 - before)
    dsimp only [delta] at iJ
    linarith
  have hfree := u3d D.flow fNi
  have hJ : Disjoint D.flow.lG (Set.Ioc before t.1) := by
    apply hfree.mono_right
    intro u hu
    exact ⟨hu.1, hu.2.trans_lt hlt⟩
  let E := family.transport t bpW hlt aw7 hJ
  have hbound := u12 B A aVL jh E oT
  obtain ⟨hpre, icS⟩ := lki s fNi hpost hd hh eta jh t bpW hlt aw7 hJ
  change bdN aVL.quotient E.pre.metric (P.component t).basepoint
    E.pre.alpha = X.width t at hpre
  change bdN aVL.quotient E.post.metric
    (H.aEw s fNi hpost).child.basepoint E.post.alpha = X.width s at icS
  rwa [hpre, icS] at hbound
theorem u19 : cAt X :=
  u3e X oT
    (u3c aVL X oT mK lki)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow} {T : ℝ}
  {P : aMw D.flow T W}
  {K : aO9 D} {C : aRf D K}
  {H : aUv D W P K C}
  {B : aGH.{u}}
  {A : baw D W P K C H B}
  {aVL : aPQ.{u}}
  {initial : bWU aVL (P.component (a7T P)) (D.flow.metric 0)}
theorem d7M.jAa
    (X : d7M H B A aVL initial) (s : Set.Icc (0 : ℝ) T) :
    (b06 aVL initial X.datum s).alpha = (X.datum s).alpha :=
  u3b aVL initial X.datum
    (congrArg a5A.alpha X.cGZ) s
theorem u3m
    (X : d7M H B A aVL initial)
    (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice S.1).carrier)
    (hdelta : D.flow.parameters.delta S.1 < bST D.flow.aj5)
    (hh : D.flow.parameters.h S.1 < bSU D.flow.aj5)
    (eta : ℝ) (jh : 0 < eta)
    (post : b05 aVL.quotient (H.aEw S hS hpost).child)
    (gw8 : post.metric = (H.aEw S hS hpost).bSW)
    (u3n : HEq post.alpha (b06 aVL initial X.datum S).alpha) :
    Nonempty {F : gw1 B A aVL.quotient S hS hpost hdelta hh eta jh //
      ∀ s iJ aeP aw7 hJ,
        (F.transport s iJ aeP aw7 hJ).pre = b06 aVL initial X.datum s ∧
        (F.transport s iJ aeP aw7 hJ).post = post} := by
  apply u28 B A aVL S hS hpost hdelta hh eta jh
    (b06 aVL initial X.datum)
    (lj8 aVL initial X.datum) post gw8
  intro s hs _hsS hJ f hsmooth hbase hmap
  have u3o : post.alpha = (icU H B A aVL S hS hpost hdelta hh
      (X.datum (b07 S hS hpost))).alpha :=
    eq_of_heq ((u3n.trans (heq_of_eq (X.jAa S))).trans
      (X.u3i S hS hpost hdelta hh).symm)
  rw [X.jAa s, u3o]
  exact X.u3k S hS hpost hdelta hh s hs hJ f hsmooth hbase hmap
theorem oNb
    (X : d7M H B A aVL initial)
    (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice S.1).carrier)
    (hdelta : D.flow.parameters.delta S.1 < bST D.flow.aj5)
    (hh : D.flow.parameters.h S.1 < bSU D.flow.aj5)
    (eta : ℝ) (jh : 0 < eta) :
    Nonempty {F : gw1 B A aVL.quotient S hS hpost hdelta hh eta jh //
      ∀ s iJ aeP aw7 hJ,
        (F.transport s iJ aeP aw7 hJ).pre = b06 aVL initial X.datum s ∧
        (F.transport s iJ aeP aw7 hJ).post =
          eOF H S hS hpost (b06 aVL initial X.datum S)} :=
  u3m X S hS hpost hdelta hh eta jh
    (eOF H S hS hpost (b06 aVL initial X.datum S))
    (u2S H S hS hpost (b06 aVL initial X.datum S)
      (lj8 aVL initial X.datum S))
    (oMY H S hS hpost (b06 aVL initial X.datum S))
noncomputable def esG
    (X : d7M H B A aVL initial)
    (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice S.1).carrier)
    (hdelta : D.flow.parameters.delta S.1 < bST D.flow.aj5)
    (hh : D.flow.parameters.h S.1 < bSU D.flow.aj5)
    (eta : ℝ) (jh : 0 < eta) :
    gw1 B A aVL.quotient S hS hpost hdelta hh eta jh :=
  (Classical.choice (oNb X S hS hpost hdelta hh eta jh)).val
theorem oMX
    (X : d7M H B A aVL initial)
    (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
    (hpost : Nonempty (D.flow.slice S.1).carrier)
    (hdelta : D.flow.parameters.delta S.1 < bST D.flow.aj5)
    (hh : D.flow.parameters.h S.1 < bSU D.flow.aj5)
    (eta : ℝ) (jh : 0 < eta)
    (s : Set.Icc (0 : ℝ) T)
    (iJ : S.1 - (esG X S hS hpost hdelta hh eta jh).delta < s.1)
    (aeP : s.1 < S.1)
    (aw7 : (D.flow.event S.1 hS).kQ < s.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event S.1 hS).kQ s.1)) :
    let E := (esG X S hS hpost hdelta hh eta jh).transport
      s iJ aeP aw7 hJ
    E.pre = b06 aVL initial X.datum s ∧
      E.post = eOF H S hS hpost (b06 aVL initial X.datum S) :=
  (Classical.choice (oNb X S hS hpost hdelta hh eta jh)).property
    s iJ aeP aw7 hJ
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
variable {X : Type*} [Qu X] {p : X}
def bDd (p : X) (L a b : ℝ) : Set X :=
  {x | a ≤ dist p x / L ∧ dist p x / L ≤ b}
def a4v (mK : ap7 p) (a b : ℝ) :
    Set (AsymptoticCone p mK) :=
  {z | a ≤ (alk mK z : ℝ) ∧
    (alk mK z : ℝ) ≤ b}
theorem lID [ProperSpace X]
    (mK : ap7 p) (a b : ℝ) :
    Qi (a4v mK a b) := by
  have aao : Qq (fun z : AsymptoticCone p mK =>
      (alk mK z : ℝ)) :=
    continuous_subtype_val.comp (fkJ mK).continuous
  apply (pko mK b.toNNReal).of_isClosed_subset
  · change IsClosed ((fun z : AsymptoticCone p mK =>
      (alk mK z : ℝ)) ⁻¹' Icc a b)
    exact isClosed_Icc.preimage aao
  · intro z hz
    exact NNReal.coe_le_coe.mp (hz.2.trans (Real.le_coe_toNNReal b))
def a1S (mK : ap7 p) (L τ : ℝ)
    (x : X) (z : AsymptoticCone p mK) : Prop :=
  ∃ γ : awm p,
    aZY mK ((dist p x / L).toNNReal, γ) = z ∧
    dist x (ai6 γ (dist p x)) / L < τ
theorem jMp (mK : ap7 p)
    {L τ : ℝ} (hL : 0 < L) {x : X} {z : AsymptoticCone p mK}
    (h : a1S mK L τ x z) :
    (alk mK z : ℝ) = dist p x / L := by
  obtain ⟨γ, rfl, _⟩ := h
  change ((dist p x / L).toNNReal : ℝ) = dist p x / L
  exact Real.coe_toNNReal _ (div_nonneg dist_nonneg hL.le)
theorem lIv (mK : ap7 p)
    {L τ a b : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (z : a4v mK a b) :
    ∃ x : bDd p L a b,
      a1S mK L τ (x : X) (z : AsymptoticCone p mK) := by
  obtain ⟨v, hv⟩ := cBB mK z.1
  obtain ⟨γ, hγ⟩ := dTB mK v.2
  have aAx : aZY mK (v.1, γ) = z.1 := by
    unfold aZY
    rw [hγ]
    exact hv
  have aao : alk mK z.1 = v.1 := by
    rw [← hv, fkK]
  have hdist : dist p (ai6 γ ((v.1 : ℝ) * L)) = (v.1 : ℝ) * L := by
    simpa only [b6D, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg v.1.coe_nonneg hL.le)] using
      cm4 γ (le_refl 0) (mul_nonneg v.1.coe_nonneg hL.le)
  have hratio : dist p (ai6 γ ((v.1 : ℝ) * L)) / L = (v.1 : ℝ) := by
    rw [hdist, mul_div_cancel_right₀ _ hL.ne']
  have hx : ai6 γ ((v.1 : ℝ) * L) ∈ bDd p L a b := by
    change a ≤ dist p _ / L ∧ dist p _ / L ≤ b
    rw [hratio]
    simpa only [a4v, mem_ofPred_eq, aao] using z.2
  refine ⟨⟨ai6 γ ((v.1 : ℝ) * L), hx⟩, γ, ?_, ?_⟩
  · rw [hratio, Real.toNNReal_coe]
    exact aAx
  · rw [hdist, dist_self, zero_div]
    exact hτ
private theorem wtT
    (mK : ap7 p) {L τ δ b : ℝ} (hL : 0 < L)
    (abE : ∀ r s : ℝ≥0, r ≤ b.toNNReal → s ≤ b.toNNReal →
      ∀ γ η : awm p,
        |dist (ai6 γ (r * L)) (ai6 η (s * L)) / L -
          dist (aZY mK (r, γ))
            (aZY mK (s, η))| < δ)
    {x y : X} {z w : AsymptoticCone p mK}
    (hxbound : dist p x / L ≤ b) (bgC : dist p y / L ≤ b)
    (hx : a1S mK L τ x z)
    (hy : a1S mK L τ y w) :
    |dist x y / L - dist z w| < 2 * τ + δ := by
  obtain ⟨γ, hγ, hx⟩ := hx
  obtain ⟨η, hη, hy⟩ := hy
  have htime (q : X) : ((dist p q / L).toNNReal : ℝ) * L = dist p q := by
    rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg hL.le), div_mul_cancel₀ _ hL.ne']
  have yJ := abE (dist p x / L).toNNReal (dist p y / L).toNNReal
    (Real.toNNReal_mono hxbound) (Real.toNNReal_mono bgC) γ η
  rw [htime, htime, hγ, hη] at yJ
  have hsource : |dist x y / L - dist (ai6 γ (dist p x)) (ai6 η (dist p y)) / L| ≤
      dist x (ai6 γ (dist p x)) / L + dist y (ai6 η (dist p y)) / L := by
    rw [← sub_div, abs_div, abs_of_pos hL, ← add_div]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.dist_eq] using
        dist_dist_dist_le x y (ai6 γ (dist p x)) (ai6 η (dist p y))) hL.le
  calc
    _ ≤ |dist x y / L - dist (ai6 γ (dist p x)) (ai6 η (dist p y)) / L| +
        |dist (ai6 γ (dist p x)) (ai6 η (dist p y)) / L - dist z w| :=
      abs_sub_le _ _ _
    _ ≤ (dist x (ai6 γ (dist p x)) / L + dist y (ai6 η (dist p y)) / L) +
        |dist (ai6 γ (dist p x)) (ai6 η (dist p y)) / L - dist z w| :=
      add_le_add hsource le_rfl
    _ < _ := by linarith
end Poincare.air.alU
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
theorem pkp
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M)
    {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      Nonempty (bDd p L a b) ∧
      (∀ x : bDd p L a b,
        ∃ z : a4v mK a b,
          a1S mK L (ε / 4) (x : M) z) ∧
      (∀ z : a4v mK a b,
        ∃ x : bDd p L a b,
          a1S mK L (ε / 4) (x : M) z) ∧
      (∀ (x : bDd p L a b)
        (z : a4v mK a b),
        a1S mK L (ε / 4) (x : M) z →
          (alk mK z : ℝ) = (g.edist p (x : M)).toReal / L) ∧
      ∀ (x y : bDd p L a b)
        (z w : a4v mK a b),
        a1S mK L (ε / 4) (x : M) z →
        a1S mK L (ε / 4) (y : M) w →
        |(g.edist (x : M) (y : M)).toReal / L - dist z w| < ε := by
  let := g.toMetricSpace
  let := g.a0j hc
  let mK := g.a4u D hc hsec p
  obtain ⟨R, hR, akM⟩ := g.pj2 D hc hsec p
    ha (ha.trans_le hab) (show 0 < ε / 4 by positivity)
  obtain ⟨S, _, huniform⟩ := pj3 mK b.toNNReal
    (show 0 < ε / 2 by positivity)
  obtain ⟨γ₀⟩ := g.fTN hc p
  let z₀ : a4v mK a b :=
    ⟨aZY mK (a.toNNReal, γ₀), by
      change a ≤ (a.toNNReal : ℝ) ∧ (a.toNNReal : ℝ) ≤ b
      rw [Real.coe_toNNReal _ ha.le]
      exact ⟨le_rfl, hab⟩⟩
  refine ⟨max R S, hR.trans_le (le_max_left _ _), ?_⟩
  intro L hL
  have alq : 0 < L := (hR.trans_le (le_max_left R S)).trans_le hL
  have hsurj := lIv mK alq
    (show 0 < ε / 4 by positivity) (a := a) (b := b)
  obtain ⟨x₀, _⟩ := hsurj z₀
  refine ⟨⟨x₀⟩, ?_, hsurj, ?_, ?_⟩
  · intro x
    obtain ⟨ray, hzero, hmin, iJ⟩ := akM L ((le_max_left R S).trans hL) (x : M)
      ((le_div_iff₀ alq).mp x.2.1) ((div_le_iff₀ alq).mp x.2.2)
    let γ := g.gDT ray hzero hmin
    let z := aZY mK ((dist p (x : M) / L).toNNReal, γ)
    have hz : z ∈ a4v mK a b := by
      change a ≤ ((dist p (x : M) / L).toNNReal : ℝ) ∧
        ((dist p (x : M) / L).toNNReal : ℝ) ≤ b
      rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg alq.le)]
      exact x.2
    refine ⟨⟨z, hz⟩, γ, rfl, ?_⟩
    rw [g.lIw ray hzero hmin dist_nonneg]
    exact iJ
  · intro x z hrel
    exact jMp mK alq hrel
  · intro x y z w hx hy
    have abE (r s : ℝ≥0) (hr : r ≤ b.toNNReal) (hs : s ≤ b.toNNReal)
        (γ η : awm p) :
        |dist (ai6 γ (r * L)) (ai6 η (s * L)) / L -
          dist (aZY mK (r, γ))
            (aZY mK (s, η))| < ε / 2 := by
      have h := huniform L ((le_max_right R S).trans hL) r s hr hs γ η
      rw [abs_of_nonneg h.1]
      exact h.2
    have h := wtT mK alq abE x.2.2 y.2.2 hx hy
    change |dist (x : M) (y : M) / L -
      dist (z : AsymptoticCone p mK) (w : AsymptoticCone p mK)| < ε
    linarith only [h]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qh M] [NoncompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qg M]
theorem wtX
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    (p : M) {L : ℝ} (hL : 0 < L) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    Measure.euclideanHausdorffMeasure n
      {z : AsymptoticCone p mK | alk mK z < 1} ≤
      (ENNReal.ofReal L)⁻¹ ^ n * g.e6 (g.ball p L) := by
  let := g.toMetricSpace
  let := g.fTN hc p
  have h := wtx
    (g.a4u D hc hsec p) n hL
  rw [g.toMetricSpace_ball] at h
  exact h
theorem wtz
    [SecondCountableTopology M]
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    Measure.euclideanHausdorffMeasure n
      {z : AsymptoticCone p mK | alk mK z < 1} ≤
      ENNReal.ofReal (g.aEt p) := by
  let := g.toMetricSpace
  have m5 : ∀ x : M, ∀ v : TangentSpace (𝓡 n) x, 0 ≤ D.e4 x v v := by
    intro x v
    unfold aO.e4
    exact Finset.sum_nonneg fun i _ => hsec x v _
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (g.dlz D hn hc m5 p)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have h := g.wtX D hc hsec p hL
  have hfinite := g.b44 hc p L
  have heq : ENNReal.ofReal ((g.e6 (g.ball p L)).toReal / L ^ n) =
      (ENNReal.ofReal L)⁻¹ ^ n * g.e6 (g.ball p L) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hL n), ENNReal.ofReal_toReal hfinite,
      ENNReal.ofReal_pow hL.le, div_eq_mul_inv, ENNReal.inv_pow, mul_comm]
  simpa only [Function.comp_apply, heq] using h
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
variable {X : Type*} [Qu X] {p : X}
def dTE (mK : ap7 p) (L τ : ℝ)
    (x : Metric.sphere p L) (z : a3f p mK) : Prop :=
  ∃ γ : awm p, byF mK γ = z ∧
    dist (x : X) (ai6 γ L) / L < τ
theorem wtY (mK : ap7 p)
    {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (z : a3f p mK) :
    ∃ x : Metric.sphere p L, dTE mK L τ x z := by
  obtain ⟨γ, rfl⟩ := dTB mK z
  have hx : ai6 γ L ∈ Metric.sphere p L := by
    rw [Metric.mem_sphere]
    simpa only [b6D, sub_zero, abs_of_pos hL] using
      cm4 γ hL.le (le_refl 0)
  refine ⟨⟨ai6 γ L, hx⟩, γ, rfl, ?_⟩
  simpa only [dist_self, zero_div] using hτ
private theorem wtZ
    (mK : ap7 p) {L τ δ : ℝ} (hL : 0 < L)
    (abE : ∀ γ η : awm p,
      |dist (ai6 γ L) (ai6 η L) / L - bMr γ η| < δ)
    {x y : Metric.sphere p L} {z w : a3f p mK}
    (hx : dTE mK L τ x z)
    (hy : dTE mK L τ y w) :
    |dist (x : X) (y : X) / L - dist z w| < 2 * τ + δ := by
  obtain ⟨γ, rfl, hx⟩ := hx
  obtain ⟨η, rfl, hy⟩ := hy
  rw [gDV]
  have hsource :
      |dist (x : X) (y : X) / L - dist (ai6 γ L) (ai6 η L) / L| ≤
        dist (x : X) (ai6 γ L) / L + dist (y : X) (ai6 η L) / L := by
    rw [← sub_div, abs_div, abs_of_pos hL, ← add_div]
    apply div_le_div_of_nonneg_right _ hL.le
    simpa only [Real.dist_eq] using
      dist_dist_dist_le (x : X) (y : X) (ai6 γ L) (ai6 η L)
  calc
    _ ≤ |dist (x : X) (y : X) / L - dist (ai6 γ L) (ai6 η L) / L| +
        |dist (ai6 γ L) (ai6 η L) / L - bMr γ η| :=
      abs_sub_le _ _ _
    _ ≤ (dist (x : X) (ai6 γ L) / L + dist (y : X) (ai6 η L) / L) +
        |dist (ai6 γ L) (ai6 η L) / L - bMr γ η| :=
      add_le_add hsource le_rfl
    _ < _ := by linarith [abE γ η]
theorem wt0 [ProperSpace X]
    (mK : ap7 p)
    (hdensity : ∀ τ : ℝ, 0 < τ → ∃ R : ℝ, 0 < R ∧
      ∀ x : X, R ≤ dist p x → ∃ γ : awm p,
        dist x (ai6 γ (dist p x)) / dist p x < τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (∀ x : Metric.sphere p L, ∃ z : a3f p mK,
        dTE mK L (ε / 4) x z) ∧
      (∀ z : a3f p mK, ∃ x : Metric.sphere p L,
        dTE mK L (ε / 4) x z) ∧
      ∀ (x y : Metric.sphere p L) (z w : a3f p mK),
        dTE mK L (ε / 4) x z →
        dTE mK L (ε / 4) y w →
        |dist (x : X) (y : X) / L - dist z w| < ε := by
  obtain ⟨R, hR, hdense⟩ := hdensity (ε / 4) (by positivity)
  obtain ⟨S, _, huniform⟩ := wtW mK
    (show 0 < ε / 2 by positivity)
  refine ⟨max R S, hR.trans_le (le_max_left _ _), ?_⟩
  intro L hL
  have alq : 0 < L := (hR.trans_le (le_max_left R S)).trans_le hL
  refine ⟨?_, wtY mK alq (by positivity), ?_⟩
  · intro x
    have hpx : dist p (x : X) = L := (dist_comm _ _).trans x.2
    have acH : R ≤ dist p (x : X) := by
      rw [hpx]
      exact (le_max_left R S).trans hL
    obtain ⟨γ, hγ⟩ := hdense (x : X) acH
    refine ⟨byF mK γ, γ, rfl, ?_⟩
    simpa only [hpx] using hγ
  · intro x y z w hx hy
    have abE (γ η : awm p) :
        |dist (ai6 γ L) (ai6 η L) / L - bMr γ η| < ε / 2 := by
      have h := huniform L ((le_max_right R S).trans hL) γ η
      rw [abs_of_nonneg h.1]
      exact h.2
    have h := wtZ mK alq abE hx hy
    linarith
end Poincare.air.alU
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
theorem wt1
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M)
    {ε : ℝ} (hε : 0 < ε) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      Nonempty (Metric.sphere p L) ∧
      (∀ x : Metric.sphere p L, ∃ z : a3f p mK,
        dTE mK L (ε / 4) x z) ∧
      (∀ z : a3f p mK, ∃ x : Metric.sphere p L,
        dTE mK L (ε / 4) x z) ∧
      ∀ (x y : Metric.sphere p L) (z w : a3f p mK),
        dTE mK L (ε / 4) x z →
        dTE mK L (ε / 4) y w →
        |(g.edist (x : M) (y : M)).toReal / L - dist z w| < ε := by
  let := g.toMetricSpace
  let := g.a0j hc
  let mK := g.a4u D hc hsec p
  have hdensity : ∀ τ : ℝ, 0 < τ → ∃ R : ℝ, 0 < R ∧
      ∀ x : M, R ≤ dist p x → ∃ γ : awm p,
        dist x (ai6 γ (dist p x)) / dist p x < τ := by
    intro τ hτ
    obtain ⟨R, hR, lZ⟩ := g.pku D hc hsec p hτ
    refine ⟨R, hR, ?_⟩
    intro x hx
    obtain ⟨ray, hzero, hmin, iJ⟩ := lZ x hx
    refine ⟨g.gDT ray hzero hmin, ?_⟩
    rw [g.lIw ray hzero hmin dist_nonneg]
    exact iJ
  obtain ⟨L₀, hL₀, hrel⟩ :=
    wt0 mK hdensity hε
  obtain ⟨γ⟩ := g.fTN hc p
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL
  obtain ⟨hsource, ace, hdist⟩ := hrel L hL
  obtain ⟨x, _⟩ := ace (byF mK γ)
  exact ⟨⟨x⟩, hsource, ace, hdist⟩
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem plG
    {n : ℕ} {M : Type*} [Qb M]
    [Qf M] [Qg M] [T3Space M] [SecondCountableTopology M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qd (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M) {v : ℝ} (hv : 0 ≤ v)
    (z9 : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (v * r ^ n) ≤ g.e6 (g.ball p r)) :
    v ≤ g.aEt p := by
  apply ge_of_tendsto (g.dlz D hn hc m5 p)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  apply (le_div_iff₀ (pow_pos hr n)).mpr
  have h := ENNReal.toReal_mono (g.b44 hc p r)
    (z9 r hr)
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hv (pow_nonneg hr.le n))] using h
end PoincareMT.RiemannianMetric
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
theorem wx8
    {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hn : 1 ≤ n) (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (m5 : ∀ x : G.f9.carrier, ∀ w : Qd (𝓡 n) x,
      0 ≤ (G.m4.connection 0).e4 x w w)
    {v : ℝ} (hv : 0 < v)
    (z9 : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ENNReal.ofReal (v * r ^ n) ≤
        ((F k).metric 0).e6 (((F k).metric 0).ball (p k) r)) :
    0 < (G.m4.metric 0).aEt G.base :=
  hv.trans_le ((G.m4.metric 0).plG
    (G.m4.connection 0) hn hcomplete m5 G.base hv.le
    (G.wya F hT htime hcomplete v z9))
end PoincareMT.al3
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf M] [Qg M] [T3Space M] [SecondCountableTopology M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem woX
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qd (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M) {r : ℝ} (hr : 0 < r) :
    g.aEt p ≤ (g.e6 (g.ball p r)).toReal / r ^ n := by
  apply le_of_tendsto (g.dlz D hn hc m5 p)
  filter_upwards [eventually_ge_atTop r] with s hs
  exact g.fHe D hn hc m5 p hr (hr.trans_le hs) hs
theorem jLV
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qd (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p y : M) (hy : g.edist p y ≠ ⊤) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (z9 : κ ≤ g.aEt p) :
    ENNReal.ofReal ((κ / 2 ^ n) * r ^ n) ≤ g.e6 (g.ball y r) := by
  let R := max r (2 * (g.edist p y).toReal + 1)
  have hrR : r ≤ R := le_max_left _ _
  have hR : 0 < R := hr.trans_le hrR
  have hyR : y ∈ g.ball p (R / 2) := by
    change g.edist p y < ENNReal.ofReal (R / 2)
    rw [← ENNReal.ofReal_toReal hy]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < R / 2)).mpr
    have := le_max_right r (2 * (g.edist p y).toReal + 1)
    linarith
  have hbase : ENNReal.ofReal (κ * R ^ n) ≤ g.e6 (g.ball p R) := by
    have hratio := z9.trans
      (g.woX D hn hc m5 p hR)
    have hreal := (le_div_iff₀ (pow_pos hR n)).mp hratio
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq
      (ENNReal.ofReal_toReal (g.b44 hc p R))
  exact g.piu D hn hc m5 p y hR hr hrR
    hκ hyR hbase
end PoincareMT.RiemannianMetric
end
end
section
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
private lemma wnE
    {N S E Q L : ℝ} (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hQ : 0 < Q) (hL : 1 ≤ L) (abo : 4 * E * (N + 2 * S) ≤ L) :
    E * (N * Real.sqrt Q / (L / (2 * Real.sqrt Q)) +
      S / (L / (2 * Real.sqrt Q)) ^ 2) ≤ Q / 2 := by
  have alq : 0 < L := zero_lt_one.trans_le hL
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have heq : N * Real.sqrt Q / (L / (2 * Real.sqrt Q)) +
      S / (L / (2 * Real.sqrt Q)) ^ 2 =
      (2 * N / L + 4 * S / L ^ 2) * Q := by
    field_simp
    rw [Real.sq_sqrt hQ.le]
    ring
  have hLs : L ≤ L ^ 2 := by nlinarith
  have hdiv : S / L ^ 2 ≤ S / L :=
    div_le_div_of_nonneg_left hS alq hLs
  have hsum : 2 * N / L + 4 * S / L ^ 2 ≤ (2 * N + 4 * S) / L := by
    rw [add_div]
    exact add_le_add_right (by simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4)) _
  have hcoeff : E * ((2 * N + 4 * S) / L) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ alq).mpr
    nlinarith
  rw [heq, ← mul_assoc]
  calc
    _ ≤ (E * ((2 * N + 4 * S) / L)) * Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hE) hQ.le
    _ ≤ (1 / 2) * Q := mul_le_mul_of_nonneg_right hcoeff hQ.le
    _ = Q / 2 := by ring
private lemma wnF {D K : ℝ} (hD : 1 ≤ D) (hK : 1 ≤ K) :
    4 * (D * Real.exp (8 * K)) ^ 2 ≤ Real.exp ((16 + Real.log (4 * D ^ 2)) * K) := by
  have d22 : 1 ≤ 4 * D ^ 2 := by nlinarith
  have hlog : 0 ≤ Real.log (4 * D ^ 2) := Real.log_nonneg d22
  have hcoeff : 4 * D ^ 2 ≤ Real.exp (Real.log (4 * D ^ 2) * K) := by
    calc
      _ = Real.exp (Real.log (4 * D ^ 2)) :=
        (Real.exp_log (zero_lt_one.trans_le d22)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right hlog hK)
  calc
    _ = (4 * D ^ 2) * (Real.exp (8 * K) * Real.exp (8 * K)) := by ring
    _ = (4 * D ^ 2) * Real.exp (16 * K) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (Real.log (4 * D ^ 2) * K) * Real.exp (16 * K) :=
      mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring
theorem wnG
    (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [Qc (Qa ℝ (Fin (m + 1))) M]
        [Qe (𝓡 (m + 1)) ∞ M]
        (c2d : kD.{u})
        (J : Set ℝ) (F : bY (m + 1) M J)
        (a b r K : ℝ),
        Icc a b ⊆ interior J → 0 < r → 1 ≤ K →
        (∀ t ∈ Icc a b, mC (F.metric t)) →
        (∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qd (𝓡 (m + 1)) x,
          0 ≤ (F.connection t).e4 x v v) →
        ∀ p : M,
        (∀ x ∈ (F.metric a).ball p r,
          (F.connection a).aF x ≤ 1 / r ^ 2) →
        (∀ t ∈ Ioc a b, ∀ x ∈ (F.metric t).ball p r,
          (F.connection t).aF x ≤ K / (t - a)) →
        ∀ t ∈ Icc a b, ∀ x ∈ (F.metric t).ball p r,
          (F.connection t).aF x ≤
            Real.exp (C * K) / (r - ((F.metric t).edist p x).toReal) ^ 2 := by
  obtain ⟨χ, A, B, C₀, agt, am1, hCpos, hχ, hanti, hrange, hflat, hzero,
    hA, hB, hC⟩ := Poincare.Analysis.kSS
  let N : ℝ := C₀ * (4 * ((m + 1 : ℕ) : ℝ) + 32)
  let S : ℝ := B + 2 * A + 2 * (m : ℝ) * C₀
  let D : ℝ := 4 * (N + 2 * S) + 1
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  have hlog : 0 ≤ Real.log (4 * D ^ 2) := Real.log_nonneg (by nlinarith)
  refine ⟨16 + Real.log (4 * D ^ 2), by positivity, ?_⟩
  intro M _ _ _ _ c2d J F a b r K hJ hr hK hcomplete m5 p oC htime t ht x hx
  let L := D * Real.exp (8 * K)
  have hE : 1 ≤ Real.exp (8 * K) := Real.one_le_exp_iff.mpr (by linarith)
  have hL : 1 ≤ L := by
    dsimp only [L]
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hE)]
  have alq : 0 < L := zero_lt_one.trans_le hL
  have abo : 4 * Real.exp (8 * K) * (N + 2 * S) ≤ L := by
    dsimp only [L, D]
    nlinarith only [Real.exp_nonneg (8 * K)]
  let ε := r - ((F.metric t).edist p x).toReal
  have hdist : ((F.metric t).edist p x).toReal < r := by
    change (F.metric t).edist p x < ENNReal.ofReal r at hx
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hx)] at hx
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hx
  have hε : 0 < ε := sub_pos.mpr hdist
  have hεr : ε ≤ r := sub_le_self _ ENNReal.toReal_nonneg
  have hbound : (F.connection t).aF x ≤ 4 * L ^ 2 / ε ^ 2 := by
    by_contra! hbad
    have aja : 0 < (F.connection t).aF x :=
      lt_of_le_of_lt (by positivity) hbad
    have ae6S : 1 / r ^ 2 < (F.connection t).aF x := by
      calc
        _ ≤ 1 / ε ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hε)
          ((sq_le_sq₀ hε.le hr.le).mpr hεr)
        _ ≤ 4 * L ^ 2 / ε ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg ε)
        _ < _ := hbad
    have wnH : 0 < Real.sqrt ((F.connection t).aF x) := Real.sqrt_pos.mpr aja
    have aed : 2 * L / Real.sqrt ((F.connection t).aF x) < ε := by
      apply (div_lt_iff₀ wnH).mpr
      have ctZ := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hbad
      have hsq := Real.sq_sqrt aja.le
      have hprod : (2 * L) ^ 2 <
          (ε * Real.sqrt ((F.connection t).aF x)) ^ 2 := by
        rw [mul_pow ε, hsq]
        nlinarith only [ctZ]
      exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hprod
    obtain ⟨τ, hτ, y, hy, hRy, hrad, hlocal⟩ :=
      F.wnv c2d hJ
        (hcomplete b ⟨ht.1.trans ht.2, le_rfl⟩) m5 p r alq.le ht hx aja
    let Q := (F.connection τ).aF y
    let d := ((F.metric τ).edist p y).toReal
    have hQ : 0 < Q := aja.trans_le hRy
    have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
    have hτb : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans ht.2⟩
    have aby : d + 2 * L / Real.sqrt Q < r := by
      change d + 2 * L / Real.sqrt Q ≤ _ at hrad
      dsimp only [ε] at aed
      linarith
    have hτa : a < τ := by
      by_contra! hh
      have heq : τ = a := le_antisymm hh hτ.1
      have z5 := oC y (by simpa only [heq] using hy)
      rw [← heq] at z5
      linarith
    have hQt : Q * (τ - a) ≤ K :=
      (le_div_iff₀ (sub_pos.mpr hτa)).mp (htime τ ⟨hτa, hτb.2⟩ y hy)
    let δ := L / (2 * Real.sqrt Q)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have c0C : 2 * δ = L / Real.sqrt Q := by dsimp only [δ]; ring
    have aao : d + 2 * δ < r := by
      rw [c0C]
      have hh : 0 < L / Real.sqrt Q := div_pos alq yT
      rw [mul_div_assoc] at aby
      linarith
    have hsub (s : ℝ) : (F.metric s).ball p (d + 2 * δ) ⊆ (F.metric s).ball p r := by
      intro z hz
      exact lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal aao.le)
    have gpJ (s : ℝ) (hs : s ∈ Icc a τ) (z : M)
        (hz : z ∈ (F.metric s).ball p (d + 2 * δ)) :
        (F.connection s).aF z ≤ 4 * Q := by
      apply hlocal s hs z (hsub s hz)
      change (F.metric s).edist p z < ENNReal.ofReal (d + 2 * δ) at hz
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt hz)] at hz
      have wnI : 0 < d + 2 * δ := by dsimp only [d]; positivity
      have hh := (ENNReal.ofReal_lt_ofReal_iff wnI).mp hz
      rw [c0C] at hh
      exact hh.le
    have hJ' : Icc a τ ⊆ interior J := fun s hs => hJ ⟨hs.1, hs.2.trans hτb.2⟩
    have hcomp := F.wnJ c2d hJ' hm
      (fun s hs => hcomplete s ⟨hs.1, hs.2.trans hτb.2⟩)
      (fun s hs => m5 s ⟨hs.1, hs.2.trans hτb.2⟩) p hδ
      ENNReal.toReal_nonneg (show 0 < 4 * Q by positivity)
      (show 0 ≤ 1 / r ^ 2 by positivity) yT hχ hanti hrange hflat hzero
      agt.le am1.le hCpos.le hA hB hC gpJ
      (fun z hz => oC z (hsub a hz)) τ ⟨hτ.1, le_rfl⟩ y
      (ne_top_of_lt hy)
    let H := C₀ * (4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt Q + 8 * (4 * Q) / Real.sqrt Q) / δ +
      S / δ ^ 2
    have hH : 0 ≤ H := by dsimp only [H]; positivity
    have aix : χ ((d - d) / δ) = 1 := hflat _ (by simp)
    change χ ((d - d) / δ) * Q ≤
      Real.exp (2 * (4 * Q) * (τ - a)) * (1 / r ^ 2 + H / 2) - H / 2 at hcomp
    rw [aix, one_mul] at hcomp
    have aYL : H = N * Real.sqrt Q / δ + S / δ ^ 2 := by
      dsimp only [H, N]
      congr 2
      field_simp
      rw [Real.sq_sqrt hQ.le]
      ring
    have yJ : Real.exp (8 * K) * H ≤ Q / 2 := by
      rw [aYL]
      exact wnE hS (Real.exp_nonneg _) hQ hL abo
    have hexp : Real.exp (2 * (4 * Q) * (τ - a)) ≤ Real.exp (8 * K) :=
      Real.exp_le_exp.mpr (by nlinarith only [hQt])
    have hcomp' := hcomp.trans (sub_le_sub_right
      (mul_le_mul_of_nonneg_right hexp (by positivity)) (H / 2))
    have oU6 : Q ≤ 2 * Real.exp (8 * K) / r ^ 2 := by
      rw [mul_add, ← mul_div_assoc, mul_one, ← mul_div_assoc] at hcomp'
      rw [mul_div_assoc]
      have hterm : Real.exp (8 * K) * H / 2 - H / 2 ≤ Q / 4 := by
        have er7 : Real.exp (8 * K) * H / 2 - H / 2 ≤
            Real.exp (8 * K) * H / 2 := by nlinarith [hH]
        nlinarith [yJ, er7]
      linarith [hcomp', hterm]
    have fkC : 4 * L ^ 2 / r ^ 2 < Q := by
      calc
        _ ≤ 4 * L ^ 2 / ε ^ 2 := div_le_div_of_nonneg_left (by positivity)
          (sq_pos_of_pos hε) ((sq_le_sq₀ hε.le hr.le).mpr hεr)
        _ < (F.connection t).aF x := hbad
        _ ≤ Q := hRy
    have bOR : 2 * Real.exp (8 * K) ≤ 4 * L ^ 2 := by
      have hEL : Real.exp (8 * K) ≤ L := by dsimp only [L]; nlinarith
      nlinarith
    have hcontra := div_le_div_of_nonneg_right bOR (sq_nonneg r)
    linarith
  exact hbound.trans (div_le_div_of_nonneg_right
    (wnF hD hK) (sq_nonneg ε))
end PoincareMT.bY
end
section
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lAi
open aw8 byw cgR anS
  bI6 c1I fRv
  gBo lAh
  kZg grQ
  jH7 lAj amv cfq
  aUD
universe u
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qf M] [Qg M]
  {g0 : RiemannianMetric n M} (d : Data g0)
local notation "StateD" => State d.awV
theorem o53 (k : ℕ)
    (h1 h2 : alv (n := n) (M := M))
    (hs1 : ∀ (x : M) (v w : Qd (𝓡 n) x), h1 x v w = h1 x w v)
    (hs2 : ∀ (x : M) (v w : Qd (𝓡 n) x), h2 x v w = h2 x w v)
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x),
      (h1 + h2) x v w = (h1 + h2) x w v) :
    d.aqv k (h1 + h2) hs =
      d.aqv k h1 hs1 + d.aqv k h2 hs2 := by
  have az2 : d.aZS (h1 + h2) hs =
      d.aZS h1 hs1 + d.aZS h2 hs2 := by
    apply Subtype.ext
    exact map_add (a9c d.fields d.charts.measure) h1 h2
  apply lp.ext
  funext i
  change bqk d.ale k i *
      d.bfT.repr (d.aZS (h1 + h2) hs) i =
    bqk d.ale k i * d.bfT.repr (d.aZS h1 hs1) i +
      bqk d.ale k i * d.bfT.repr (d.aZS h2 hs2) i
  rw [az2, map_add]
  exact mul_add _ _ _
theorem vVy (k : ℕ)
    (h1 h2 : alv (n := n) (M := M))
    (hs1 : ∀ (x : M) (v w : Qd (𝓡 n) x), h1 x v w = h1 x w v)
    (hs2 : ∀ (x : M) (v w : Qd (𝓡 n) x), h2 x v w = h2 x w v)
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x),
      (h1 - h2) x v w = (h1 - h2) x w v) :
    d.aqv k (h1 - h2) hs =
      d.aqv k h1 hs1 - d.aqv k h2 hs2 := by
  have az2 : d.aZS (h1 - h2) hs =
      d.aZS h1 hs1 - d.aZS h2 hs2 := by
    apply Subtype.ext
    exact map_sub (a9c d.fields d.charts.measure) h1 h2
  apply lp.ext
  funext i
  change bqk d.ale k i *
      d.bfT.repr (d.aZS (h1 - h2) hs) i =
    bqk d.ale k i * d.bfT.repr (d.aZS h1 hs1) i -
      bqk d.ale k i * d.bfT.repr (d.aZS h2 hs2) i
  rw [az2, map_sub]
  exact mul_sub _ _ _
variable {r : ℕ} (K : fi9 d r)
def d9J (z : StateD) : StateD :=
  K.coefficient (aea d.ale z) z +
    K.lower (aea d.ale z)
def gBx
    (QB : aMF (M := M) (iota := Fin d.ai1) (2 * r + 2))
    (kappa z : StateD) : StateD :=
  d9J d K (kappa + z) +
    K.correction (QB, aea d.ale (kappa + z)) -
    bqo d.ale kappa
theorem o54 : Qq (d9J d K) :=
  ((K.eRy.continuous.comp
    (aea d.ale).continuous).clm_apply continuous_id).add
      (K.a9X.continuous.comp (aea d.ale).continuous)
theorem vVz
    (QB : aMF (M := M) (iota := Fin d.ai1) (2 * r + 2))
    (kappa : StateD) : Qq (gBx d K QB kappa) :=
  (((o54 d K).comp (continuous_const.add continuous_id)).add
    (K.jH8.continuous.comp
      (continuous_const.prodMk ((aea d.ale).continuous.comp
        (continuous_const.add continuous_id))))).sub continuous_const
theorem lAk
    (g : RiemannianMetric n M) (D : aO g) (B0 : aO g0)
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x), h x v w = h x w v)
    (d7 : ∀ (x : M) (v w : Qd (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    (cQ : ‖d.aqv (2 * r + 1) h hs‖ ≤ K.radius) :
    d9J d K (d.aqv (2 * r + 2) h hs) =
      bqo d.ale (d.aqv (2 * r + 2) h hs) +
        d.aqv (2 * r) (baQ D B0)
          (dC1 D B0) := by
  rw [d9J, K.jH9 g D B0 h hs d7 cQ,
    vVA d (2 * r) h hs]
  exact o53 d (2 * r)
    (bdV d.fields d.charts g0 h) (baQ D B0)
    (doS d.fields d.charts g0 h hs)
    (dC1 D B0) _
theorem vVB
    (QB : aMF (M := M) (iota := Fin d.ai1) (2 * r + 2))
    (cR9 : ‖QB‖ < K.eRz)
    (background g : RiemannianMetric n M) (D : aO g)
    (B : aO background) (B0 : aO g0)
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x), h x v w = h x w v)
    (hQB : ∀ ab w (hw : w.length ≤ 2 * r + 2) x,
      QB ab (aui w hw) x = aiC d.fields w
        (a1O d.fields background g0 ab) x)
    (d7 : ∀ (x : M) (v w : Qd (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    (cQ : ‖d.aqv (2 * r + 1) h hs‖ ≤ K.radius) :
    d9J d K (d.aqv (2 * r + 2) h hs) +
      K.correction (QB, aea d.ale
        (d.aqv (2 * r + 2) h hs)) =
    bqo d.ale (d.aqv (2 * r + 2) h hs) +
      d.aqv (2 * r) (baQ D B)
        (dC1 D B) := by
  have hJ : aea d.ale
      (d.aqv (2 * r + 2) h hs) =
      d.aqv (2 * r + 1) h hs := by
    simpa only [Nat.add_assoc] using ili d (2 * r + 1) h hs
  rw [lAk d K g D B0 h hs d7 cQ, hJ,
    K.o55 QB cR9 background g D B B0 h hs hQB d7 cQ,
    vVy d (2 * r) _ _ (dC1 D B)
      (dC1 D B0)]
  abel
section Pullback
variable (L : aXl d.charts)
  (dQ : Qv (𝓡 n) (𝓡 n) M M ∞) {C : ENNReal}
  (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
def fRw (g : RiemannianMetric n M)
    (dQ : Qv (𝓡 n) (𝓡 n) M M ∞) : alv (n := n) (M := M) :=
  cIX (bAL g dQ) - cIX g
theorem lAl (x : M) (v w : Qd (𝓡 n) x) :
    fRw g0 dQ x v w = fRw g0 dQ x w v := by
  change (bAL g0 dQ).inner x v w - g0.inner x v w =
    (bAL g0 dQ).inner x w v - g0.inner x w v
  rw [(bAL g0 dQ).symm x v w, g0.symm x v w]
theorem vVC
    (g : RiemannianMetric n M) (D : aO g) (B0 : aO g0)
    (P : aO (bAL g dQ))
    (Q : aO (bAL g0 dQ)) :
    d.aqv (2 * r) (baQ P Q)
        (dC1 P Q) =
      aTA d dQ hC hdom L r
        (d.aqv (2 * r) (baQ D B0)
          (dC1 D B0)) := by
  rw [gBr]
  have heq : baQ P Q =
      cBi d dQ (baQ D B0) := by
    ext x v w
    rw [fRm]
    exact vVw g g0 dQ D B0 P Q x v w
  simp only [heq]
def doT (r : ℕ) : StateD :=
  d.aqv (2 * r + 2) (fRw g0 dQ) (lAl dQ)
def fja (h : alv (n := n) (M := M)) :
    alv (n := n) (M := M) :=
  fRw g0 dQ + cBi d dQ h
theorem ilj (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x), h x v w = h x w v)
    (x : M) (v w : Qd (𝓡 n) x) :
    fja d dQ h x v w = fja d dQ h x w v := by
  change fRw g0 dQ x v w + cBi d dQ h x v w =
    fRw g0 dQ x w v + cBi d dQ h x w v
  rw [lAl dQ x v w, lz1 d dQ h hs x v w]
theorem o56
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x), h x v w = h x w v) :
    d.aqv (2 * r + 2) (fja d dQ h)
        (ilj d dQ h hs) =
      doT d dQ r + aTA d dQ hC hdom L (r + 1)
        (d.aqv (2 * r + 2) h hs) := by
  have oW : 2 * (r + 1) = 2 * r + 2 := by omega
  have hpull := gBr d dQ hC hdom L (r + 1) h hs
  rw [oW] at hpull
  change d.aqv (2 * r + 2)
    (fRw g0 dQ + cBi d dQ h) _ = _
  rw [o53 d _ _ _ (lAl dQ)
    (lz1 d dQ h hs), ← hpull]
  rfl
theorem vVD (g : RiemannianMetric n M)
    (h : alv (n := n) (M := M))
    (d7 : ∀ (x : M) (v w : Qd (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    (x : M) (v w : Qd (𝓡 n) x) :
    (bAL g dQ).inner x v w =
      g0.inner x v w + fja d dQ h x v w := by
  change (bAL g dQ).inner x v w =
    g0.inner x v w + ((bAL g0 dQ).inner x v w -
      g0.inner x v w + cBi d dQ h x v w)
  rw [gBw, gBw, fRm, d7]
  ring
theorem vVE
    (QB : aMF (M := M) (iota := Fin d.ai1) (2 * r + 2))
    (cR9 : ‖QB‖ < K.eRz)
    (hQB : ∀ ab w (hw : w.length ≤ 2 * r + 2) x,
      QB ab (aui w hw) x = aiC d.fields w
        (a1O d.fields (bAL g0 dQ) g0 ab) x)
    (g : RiemannianMetric n M) (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x), h x v w = h x w v)
    (d7 : ∀ (x : M) (v w : Qd (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    (cQ : ‖d.aqv (2 * r + 1) h hs‖ ≤ K.radius)
    (gBy : ‖d.aqv (2 * r + 1) (fja d dQ h)
      (ilj d dQ h hs)‖ ≤ K.radius) :
    gBx d K QB (doT d dQ r)
        (aTA d dQ hC hdom L (r + 1)
          (d.aqv (2 * r + 2) h hs)) =
      aTA d dQ hC hdom L r
          (d9J d K (d.aqv (2 * r + 2) h hs)) +
        dOU d.ale (aTA d dQ hC hdom L r)
          (aTA d dQ hC hdom L (r + 1))
          (d.aqv (2 * r + 2) h hs) := by
  let D : aO g := Classical.choice (ctC g)
  let B0 : aO g0 := Classical.choice (ctC g0)
  let P : aO (bAL g dQ) :=
    Classical.choice (ctC (bAL g dQ))
  let Q : aO (bAL g0 dQ) :=
    Classical.choice (ctC (bAL g0 dQ))
  have aae := o56 d L dQ hC hdom (r := r) h hs
  have hsource := vVC d L dQ hC hdom (r := r) g D B0 P Q
  have hnew := vVB d K QB cR9
    (bAL g0 dQ) (bAL g dQ) P Q B0
    (fja d dQ h) (ilj d dQ h hs) hQB
    (vVD d dQ g h d7) gBy
  have hold := lAk d K g D B0 h hs d7 cQ
  unfold gBx
  rw [← aae, hnew, aae, hsource, hold]
  simp only [dOU, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, map_add]
  abel
theorem vVF
    (p : ℕ) (hpr : 2 * p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (mo : K.radius ≤ cIZ d L r p hpr hp)
    (QB : aMF (M := M) (iota := Fin d.ai1) (2 * r + 2))
    (cR9 : ‖QB‖ < K.eRz)
    (hQB : ∀ ab w (hw : w.length ≤ 2 * r + 2) x,
      QB ab (aui w hw) x = aiC d.fields w
        (a1O d.fields (bAL g0 dQ) g0 ab) x)
    (z : StateD) (hz : ‖aea d.ale z‖ < K.radius)
    (gBy : ‖aea d.ale
      (doT d dQ r + aTA d dQ hC hdom L (r + 1) z)‖ < K.radius) :
    gBx d K QB (doT d dQ r)
        (aTA d dQ hC hdom L (r + 1) z) =
      aTA d dQ hC hdom L r (d9J d K z) +
        dOU d.ale (aTA d dQ hC hdom L r)
          (aTA d dQ hC hdom L (r + 1)) z := by
  obtain ⟨h, hs, g, hlim, cQ, d7, _⟩ :=
    vVG d L r p hpr hp K.radius_pos mo z hz
  let Z (j : ℕ) := d.aqv (2 * r + 2) (h j) (hs j)
  let PB := aTA d dQ hC hdom L r
  let PH := aTA d dQ hC hdom L (r + 1)
  let kappa := doT d dQ r
  have hnew : Tendsto
      (fun j => aea d.ale (kappa + PH (Z j))) atTop
      (𝓝 (aea d.ale (kappa + PH z))) :=
    ((aea d.ale).continuous.tendsto _).comp
      (tendsto_const_nhds.add ((PH.continuous.tendsto z).comp hlim))
  have hbound : ∀ᶠ j in atTop,
      ‖aea d.ale (kappa + PH (Z j))‖ < K.radius :=
    hnew.norm (Iio_mem_nhds gBy)
  have heq : (fun j => gBx d K QB kappa (PH (Z j))) =ᶠ[atTop]
      (fun j => PB (d9J d K (Z j)) +
        dOU d.ale PB PH (Z j)) := by
    filter_upwards [hbound] with j hj
    have htrace : aea d.ale (kappa + PH (Z j)) =
        d.aqv (2 * r + 1) (fja d dQ (h j))
          (ilj d dQ (h j) (hs j)) := by
      change aea d.ale
        (doT d dQ r +
          aTA d dQ hC hdom L (r + 1)
            (d.aqv (2 * r + 2) (h j) (hs j))) = _
      rw [← o56 d L dQ hC hdom]
      simpa only [Nat.add_assoc] using ili d
        (2 * r + 1) (fja d dQ (h j)) (ilj d dQ (h j) (hs j))
    rw [htrace] at hj
    exact vVE d K L dQ hC hdom QB cR9 hQB
      (g j) (h j) (hs j) (d7 j) (cQ j).le hj.le
  have hleft := ((vVz d K QB kappa).tendsto (PH z)).comp
    ((PH.continuous.tendsto z).comp hlim)
  have hright := ((PB.continuous.tendsto (d9J d K z)).comp
    (((o54 d K).tendsto z).comp hlim)).add
      (((dOU d.ale PB PH).continuous.tendsto z).comp hlim)
  exact tendsto_nhds_unique (hleft.congr' heq) hright
end Pullback
section vVH
theorem vVI {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (F : aiB d.awV T)
    (hfix : K.bvU.a8U hT F = F)
    (cQ : ‖F‖ ≤ K.bvU.boR) :
    F =ᵐ[aeL T] fun t => d9J d K (awD hT d.ale F t) := by
  have hXH : ilk d.ale K.gBz K.gBA hT F = F :=
    (o57 d.ale K.gBz K.gBA
      hT hT1 K.radius_pos K.aI9 K.aOp K.mixed F cQ).trans hfix
  have hrep := o58 d.ale K.gBz K.gBA hT F
  rw [hXH] at hrep
  exact hrep
theorem vVJ {T : ℝ} (hT : 0 ≤ T)
    (QB : aMF (M := M) (iota := Fin d.ai1) (2 * r + 2))
    (kappa : StateD) (F : aiB d.awV T) :
    K.forcing hT ((QB, kappa), F) =ᵐ[aeL T]
      fun t => gBx d K QB kappa (awD hT d.ale F t) :=
  vVK d.ale K.gBz K.gBA K.lAm
    hT QB kappa F
theorem vVL
    (L : aXl d.charts)
    (dQ : Qv (𝓡 n) (𝓡 n) M M ∞) {C : ENNReal}
    (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
    (p : ℕ) (hpr : 2 * p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (mo : K.radius ≤ cIZ d L r p hpr hp)
    (QB : aMF (M := M) (iota := Fin d.ai1) (2 * r + 2))
    (cR9 : ‖QB‖ < K.eRz)
    (hQB : ∀ ab w (hw : w.length ≤ 2 * r + 2) x,
      QB ab (aui w hw) x = aiC d.fields w
        (a1O d.fields (bAL g0 dQ) g0 ab) x)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (F : aiB d.awV T)
    (hfix : K.bvU.a8U hT F = F)
    (cQ : ‖F‖ ≤ K.bvU.boR / 3)
    (aqD : ‖aea d.ale (doT d dQ r)‖ <
      K.bvU.boR / 2)
    (aeF : ‖d9I d L dQ hC hdom r hT F‖ <
      K.bvU.boR / 2) :
    K.forcing hT ((QB, doT d dQ r),
        d9I d L dQ hC hdom r hT F) =
      d9I d L dQ hC hdom r hT F := by
  let G := d9I d L dQ hC hdom r hT F
  let PB := aTA d dQ hC hdom L r
  let PH := aTA d dQ hC hdom L (r + 1)
  let kappa := doT d dQ r
  have aao := K.o59
  have aja := K.bvU.ilm
  have bpQ : ‖F‖ ≤ K.bvU.boR := by linarith
  apply Lp.ext
  filter_upwards [vVJ d K hT QB kappa G,
    vVr d L dQ hC hdom r hT F,
    vVI d K hT hT1 F hfix bpQ,
    jH4 d.ale hT PB PH F,
    eLA hT hT1 d.ale F,
    eLA hT hT1 d.ale G]
      with t u7 tW hbase adx hbound lAn
  have aFd : ‖aea d.ale
      (awD hT d.ale F t)‖ < K.radius := by linarith
  have hNew : ‖aea d.ale
      (kappa + PH (awD hT d.ale F t))‖ < K.radius := by
    calc
      _ ≤ ‖aea d.ale kappa‖ +
          ‖aea d.ale
            (PH (awD hT d.ale F t))‖ := by
        rw [map_add]
        exact norm_add_le _ _
      _ ≤ ‖aea d.ale kappa‖ + 2 * ‖G‖ := by
        apply add_le_add le_rfl
        rw [← tW]
        exact lAn
      _ < K.radius := by change _ + 2 * ‖G‖ < _; linarith
  rw [u7, tW]
  rw [vVF d K L dQ hC hdom p hpr hp mo QB cR9 hQB
    (awD hT d.ale F t) aFd hNew, ← hbase]
  change PB (F t) + dOU d.ale PB PH
    (awD hT d.ale F t) = G t
  change G t = _ at adx
  rw [adx]
  change PB (F t) +
    (bqo d.ale (PH (awD hT d.ale F t)) -
      PB (bqo d.ale (awD hT d.ale F t))) = _
  abel
end vVH
section vVM
open lz9 eRw fRl
variable (L : aXl d.charts)
theorem vVN
    (dQ : Qv (𝓡 n) (𝓡 n) M M ∞) {C : ENNReal}
    (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
    {T : ℝ} (hT : 0 ≤ T) (F : aiB d.awV T) :
    d9I d L dQ hC hdom r hT F =
      (aTA d dQ hC hdom L r).compLpL 2 (aeL T) F +
        (bqo d.ale).compLpL 2 (aeL T)
          ((aTA d dQ hC hdom L (r + 1)).compLpL 2 (aeL T)
            (awD hT d.ale F)) -
        (aTA d dQ hC hdom L r).compLpL 2 (aeL T)
          ((bqo d.ale).compLpL 2 (aeL T)
            (awD hT d.ale F)) := by
  let PB := aTA d dQ hC hdom L r
  let PH := aTA d dQ hC hdom L (r + 1)
  let A2 := bqo d.ale
  let H := awD hT d.ale F
  let X := PB.compLpL 2 (aeL T) F
  let Y := A2.compLpL 2 (aeL T) (PH.compLpL 2 (aeL T) H)
  let Z := PB.compLpL 2 (aeL T) (A2.compLpL 2 (aeL T) H)
  apply Lp.ext
  filter_upwards [jH4 d.ale hT PB PH F,
    PB.coeFn_compLpL F, A2.coeFn_compLpL (PH.compLpL 2 (aeL T) H),
    PB.coeFn_compLpL (A2.compLpL 2 (aeL T) H),
    PH.coeFn_compLpL H, A2.coeFn_compLpL H, Lp.coeFn_add X Y, Lp.coeFn_sub (X + Y) Z]
      with t hG hX hY hZ hPH hA hadd hsub
  change _ = (X + Y - Z) t
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hX, hY, hZ, hPH, hA]
  exact hG
theorem vVO {C : ENNReal} (hC : C ≠ ⊤)
    (hdom : d.charts.measure.map (Diffeomorph.refl (𝓡 n) M ∞) ≤ C • d.charts.measure)
    {T : ℝ} (hT : 0 ≤ T) (F : aiB d.awV T) :
    d9I d L (Diffeomorph.refl (𝓡 n) M ∞) hC hdom r hT F = F := by
  apply Lp.ext
  filter_upwards [jH4 d.ale hT
    (aTA d (Diffeomorph.refl (𝓡 n) M ∞) hC hdom L r)
    (aTA d (Diffeomorph.refl (𝓡 n) M ∞) hC hdom L (r + 1)) F] with t ht
  simpa only [d9I, vUy, add_sub_cancel_right] using ht
variable {P : Type} [Qt P] [NormedSpace ℝ P]
theorem vVP
    {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (dQ : P → Qv (𝓡 n) (𝓡 n) M M ∞)
    (aro : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (aaV : Ql (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Ql (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    {T : ℝ} (hT : 0 ≤ T) (F : aiB d.awV T) :
    ∃ C : ENNReal, ∃ hC : C ≠ ⊤, ∃ V : Set P,
      IsOpen V ∧ (0 : P) ∈ V ∧ V ⊆ U ∧
      ∃ hdom : ∀ p ∈ V, d.charts.measure.map (dQ p) ≤ C • d.charts.measure,
        Qq (fun p : V => d9I d L (dQ p) hC
          (hdom p p.property) r hT F) := by
  obtain ⟨C, hC, Vh, hVh, h0h, vVS, vVT, _, Bh, hBh, vVU⟩ :=
    vU9 d L hU hzero dQ aro aaV hInv (r + 1)
  obtain ⟨B, hB, aeP⟩ :=
    o5W d hU hzero dQ aaV hInv (2 * r)
  have ae3 : {p | p ∈ Vh ∧
      ∀ (ab : d.agP) (w : aTB (Fin d.ai1) (2 * r)),
        ‖cIY d (dQ p) (2 * r) ab (List.ofFn w.2)
          (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)‖ ≤ B} ∈ 𝓝 0 :=
    Filter.inter_mem (hVh.mem_nhds h0h) aeP
  obtain ⟨V, asj, hV, h0V⟩ := mem_nhds_iff.mp ae3
  have hVU : V ⊆ U := fun p hp => vVS (asj hp).1
  have hdom : ∀ p ∈ V, d.charts.measure.map (dQ p) ≤ C • d.charts.measure :=
    fun p hp => vVT p (asj hp).1
  let Bb : ℝ := ‖b6m d r‖ * ((C.toReal ^ (1 / (2 : ENNReal)).toReal * B) *
    ‖d9E d L (2 * r) (2 * r) le_rfl‖)
  have hBb : 0 ≤ Bb := mul_nonneg (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hB) (norm_nonneg _))
  have vVV : ∀ p : V, ‖aTA d (dQ p) hC (hdom p p.property) L r‖ ≤ Bb :=
    fun p => o5V d L (dQ p) hC (hdom p p.property) r hB (asj p.property).2
  have vVW : ∀ p : V,
      ‖aTA d (dQ p) hC (hdom p p.property) L (r + 1)‖ ≤ Bh :=
    fun p => vVU ⟨p, (asj p.property).1⟩
  have o6a := o5X d L dQ hC hdom r
    (lAf d hU hVU dQ aaV hInv hC hdom L r)
    hBb vVV (aeL T)
  have vVX := o5X d L dQ hC hdom (r + 1)
    (lAf d hU hVU dQ aaV hInv hC hdom L (r + 1))
    hBh vVW (aeL T)
  let H := awD hT d.ale F
  let A2 := (bqo d.ale).compLpL 2 (aeL T)
  have hc1 := o6a.comp (continuous_id.prodMk (continuous_const (y := F)))
  have hc2 := A2.continuous.comp
    (vVX.comp (continuous_id.prodMk (continuous_const (y := H))))
  have hc3 := o6a.comp (continuous_id.prodMk (continuous_const (y := A2 H)))
  refine ⟨C, hC, V, hV, h0V, hVU, hdom, ?_⟩
  apply ((hc1.add hc2).sub hc3).congr
  intro p
  exact (vVN d L (dQ p) hC (hdom p p.property) hT F).symm
end vVM
section vVY
open h1G
variable (L : aXl d.charts)
  {P : Type} [Qt P] [NormedSpace ℝ P]
theorem o6b
    (dQ : P → Qv (𝓡 n) (𝓡 n) M M ∞) (p : P) :
    gBB dQ d (r + 1) p = doT d (dQ p) r := by
  rw [vVZ]
  simp only [Nat.mul_add, Nat.mul_one]
  rfl
theorem vV0
    (s : ℕ) (hsr : 2 * s ≤ r) (hs : (n : ℝ) < 2 * (2 * (s : ℝ)))
    (mo : K.radius ≤ cIZ d L r s hsr hs)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (F : aiB d.awV T)
    (hfix : K.bvU.a8U hT.le F = F)
    (cQ : ‖F‖ ≤ K.bvU.boR / 3)
    (u : (aMF (M := M) (iota := Fin d.ai1) (2 * r + 2) × StateD) →
      aiB d.awV T)
    (hu0 : u 0 = F) (hu : Qn ℝ ∞ u 0)
    (hunique : ∀ᶠ q in 𝓝 (0, F), K.forcing hT.le q = q.2 ↔ u q.1 = q.2)
    {U : Set P} (hU : IsOpen U) (hzero : (0 : P) ∈ U)
    (dQ : P → Qv (𝓡 n) (𝓡 n) M M ∞)
    (aro : dQ 0 = Diffeomorph.refl (𝓡 n) M ∞)
    (aaV : Ql (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Ql (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ)) :
    ∃ orbit : P → bLr d.awV T,
      Qn ℝ ∞ orbit 0 ∧ orbit 0 = bMg hT.le d.ale F ∧
      ∃ C : ENNReal, ∃ hC : C ≠ ⊤, ∃ V : Set P,
        IsOpen V ∧ (0 : P) ∈ V ∧ V ⊆ U ∧
        ∃ hdom : ∀ p ∈ V, d.charts.measure.map (dQ p) ≤ C • d.charts.measure,
          ∀ p (hp : p ∈ V) (t : Icc (0 : ℝ) T),
            orbit p t = aTA d (dQ p) hC (hdom p hp) L r
              (aD0 d.ale F t) := by
  let QB := fRx dQ d (2 * r + 2)
  let kappa := gBB dQ d (r + 1)
  let q (p : P) := (QB p, kappa p)
  have hq : Qn ℝ ∞ q 0 :=
    ((o6c dQ d hU aaV (2 * r + 2)).contDiffAt
      (hU.mem_nhds hzero)).prodMk
      ((vV1 dQ d hU aaV (r + 1)).contDiffAt (hU.mem_nhds hzero))
  have hq0 : q 0 = 0 :=
    Prod.ext (o6d dQ d aro (2 * r + 2))
      (vV2 dQ d aro (r + 1))
  have huq : Qn ℝ ∞ (fun p => u (q p)) 0 := by
    have hu' : ContDiffAt ℝ ∞ u (q 0) := by rw [hq0]; exact hu
    exact hu'.comp 0 hq
  let orbit (p : P) : bLr d.awV T :=
    jIa hT.le d.ale (u (q p))
  have amZ : Qn ℝ ∞ orbit 0 :=
    (jIa hT.le d.ale).contDiff.contDiffAt.comp 0 huq
  have vV3 : orbit 0 = bMg hT.le d.ale F := by
    dsimp only [orbit]
    rw [hq0, hu0]
    rfl
  obtain ⟨C, hC, V0, hV0, o6e, vV4, eRA, hcont⟩ :=
    vVP d L (r := r) hU hzero
      dQ aro aaV hInv hT.le F
  let p0 : V0 := ⟨0, o6e⟩
  let Fp (p : V0) := d9I d L (dQ p) hC (eRA p p.property) r hT.le F
  have vV5 : Fp p0 = F := by
    dsimp only [Fp, p0]
    simp only [aro, vVO]
  have d9K : Tendsto (fun p : V0 => q p) (𝓝 p0) (𝓝 0) := by
    simpa only [Function.comp_def, p0, hq0] using hq.continuousAt.tendsto.comp
      (continuous_subtype_val.tendsto p0)
  have o6f : Tendsto Fp (𝓝 p0) (𝓝 F) := by
    have h : Tendsto Fp (𝓝 p0) (𝓝 (Fp p0)) := hcont.tendsto p0
    simpa only [vV5] using h
  have hpair : Tendsto (fun p : V0 => (q p, Fp p)) (𝓝 p0) (𝓝 (0, F)) :=
    d9K.prodMk_nhds o6f
  have hqb : Tendsto (fun p : V0 => QB p) (𝓝 p0) (𝓝 0) :=
    (continuous_fst.tendsto (0 :
      aMF (M := M) (iota := Fin d.ai1) (2 * r + 2) × StateD)).comp d9K
  have aqD : Tendsto (fun p : V0 =>
      aea d.ale (doT d (dQ p) r))
      (𝓝 p0) (𝓝 0) := by
    have hk := (continuous_snd.tendsto (0 :
      aMF (M := M) (iota := Fin d.ai1) (2 * r + 2) × StateD)).comp d9K
    have hj := ((aea d.ale).continuous.tendsto 0).comp hk
    simpa only [Function.comp_def, map_zero, q, kappa, o6b] using hj
  have aja := K.bvU.ilm
  have d5r : ‖F‖ < K.bvU.boR / 2 := by linarith
  have cR9 : ∀ᶠ p : V0 in 𝓝 p0, ‖QB p‖ < K.eRz := by
    have hn : Tendsto (fun p : V0 => ‖QB p‖) (𝓝 p0) (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using hqb.norm
    exact hn (Iio_mem_nhds K.o6g)
  have lAo : ∀ᶠ p : V0 in 𝓝 p0,
      ‖aea d.ale (doT d (dQ p) r)‖ <
        K.bvU.boR / 2 := by
    have hn : Tendsto (fun p : V0 =>
        ‖aea d.ale (doT d (dQ p) r)‖)
        (𝓝 p0) (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using aqD.norm
    exact hn (Iio_mem_nhds (half_pos aja))
  have vV6 : ∀ᶠ p : V0 in 𝓝 p0, ‖Fp p‖ < K.bvU.boR / 2 :=
    o6f.norm (Iio_mem_nhds d5r)
  have ae3 : ∀ᶠ p : V0 in 𝓝 p0,
      ‖QB p‖ < K.eRz ∧
      ‖aea d.ale (doT d (dQ p) r)‖ <
        K.bvU.boR / 2 ∧
      ‖Fp p‖ < K.bvU.boR / 2 ∧
      (K.forcing hT.le (q p, Fp p) = Fp p ↔ u (q p) = Fp p) :=
    cR9.and (lAo.and (vV6.and (hpair hunique)))
  obtain ⟨eps, oQ, hball⟩ := Metric.mem_nhds_iff.mp ae3
  let V := V0 ∩ Metric.ball (0 : P) eps
  have hV : IsOpen V := hV0.inter Metric.isOpen_ball
  have h0V : (0 : P) ∈ V := ⟨o6e, Metric.mem_ball_self oQ⟩
  have hVU : V ⊆ U := fun p hp => vV4 hp.1
  have hdom : ∀ p ∈ V, d.charts.measure.map (dQ p) ≤ C • d.charts.measure :=
    fun p hp => eRA p hp.1
  refine ⟨orbit, amZ, vV3, C, hC, V, hV, h0V, hVU, hdom, ?_⟩
  intro p hp t
  let a : V0 := ⟨p, hp.1⟩
  have eRB : a ∈ Metric.ball p0 eps := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, a, p0] using hp.2
  obtain ⟨vV7, vV8, vV9, vWa⟩ := hball eRB
  have adD := vVL d K L (dQ p) hC (eRA p hp.1)
    s hsr hs mo (QB p) vV7
    (vWb dQ d (2 * r + 2) p) hT.le hT1 F hfix cQ vV8 vV9
  have huf : u (q p) = Fp a := vWa.mp (by
    simpa only [q, kappa, o6b] using adD)
  change aD0 d.ale (u (q p)) t = _
  rw [huf]
  exact vVq d L (dQ p) hC (eRA p hp.1) r hT.le F t.property
theorem vWc
    (s : ℕ) (hsr : 2 * s ≤ r) (hs : (n : ℝ) < 2 * (2 * (s : ℝ)))
    (mo : K.radius ≤ cIZ d L r s hsr hs) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ 1 ∧ ∃ F : aiB d.awV T,
      K.bvU.a8U hT.le F = F ∧
      ‖F‖ ≤ K.bvU.boR / 3 ∧
      ∀ (U : Set P), IsOpen U → (0 : P) ∈ U →
      ∀ (dQ : P → Qv (𝓡 n) (𝓡 n) M M ∞),
        dQ 0 = Diffeomorph.refl (𝓡 n) M ∞ →
        Ql (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
          (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ) →
        Ql (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
          (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ) →
        ∃ orbit : P → bLr d.awV T,
          Qn ℝ ∞ orbit 0 ∧ orbit 0 = bMg hT.le d.ale F ∧
          ∃ C : ENNReal, ∃ hC : C ≠ ⊤, ∃ V : Set P,
            IsOpen V ∧ (0 : P) ∈ V ∧ V ⊆ U ∧
            ∃ hdom : ∀ p ∈ V, d.charts.measure.map (dQ p) ≤ C • d.charts.measure,
              ∀ p (hp : p ∈ V) (t : Icc (0 : ℝ) T),
                orbit p t = aTA d (dQ p) hC (hdom p hp) L r
                  (aD0 d.ale F t) := by
  obtain ⟨T, hT, hT1, F, hfix, cQ, _, u, hu0, hu, _, hunique, _⟩ :=
    K.vWd
  refine ⟨T, hT, hT1, F, hfix, cQ, ?_⟩
  intro U hU hzero dQ aro aaV hInv
  exact vV0 d K L s hsr hs mo hT hT1 F hfix cQ
    u hu0 hu hunique hU hzero dQ aro aaV hInv
end vVY
end PoincareMT.lAi
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem zaw
    {J I : Set ℝ} (F : bY n M J) (time : ℝ → ℝ)
    (hI : IsOpen I) (α : ℝ → M)
    (E : agB I α (acy (n := n) α I))
    {s : ℝ} (hs : s ∈ I) (hconstant : EqOn α (fun _ ↦ α s) I) :
    ajM F time α (acy (n := n) α I) I E s = 0 := by
  let : Qt (Qd (𝓡 n) (α s)) :=
    inferInstanceAs (Qt (Qa ℝ (Fin n)))
  let : NormedSpace ℝ (Qd (𝓡 n) (α s)) :=
    inferInstanceAs (NormedSpace ℝ (Qa ℝ (Fin n)))
  have aev (r : ℝ) (hr : r ∈ I) : acy (n := n) α I r = 0 := by
    have iJ : α =ᶠ[𝓝 r] fun _ ↦ α s := by
      filter_upwards [hI.mem_nhds hr] with u hu
      exact hconstant hu
    unfold acy
    rw [mfderivWithin_of_mem_nhds (hI.mem_nhds hr), iJ.mfderiv_eq]
    simp only [mfderiv_const, zero_apply]
  have hext : (fun r ↦ E.extension r (α s)) =ᶠ[𝓝 s]
      (fun _ ↦ (0 : Qd (𝓡 n) (α s))) := by
    filter_upwards [hI.mem_nhds hs] with r hr
    have hpoint : α r = α s := hconstant hr
    rw [← hpoint, E.agrees r hr, aev r hr]
  unfold ajM
  rw [hext.deriv_eq, deriv_const, aev s hs]
  simp only [map_zero, add_zero]
theorem qgN {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (V : b2D F T a b p) {u : ℝ}
    (hu : u ∈ V.toaqx.afZ) :
    V.wJ (Real.sqrt a) u = p.curve a := by
  rw [V.azL (Real.sqrt a) ⟨le_rfl, Real.sqrt_le_sqrt p.ordered.le⟩ u hu,
    Real.sq_sqrt p.nonnegative]
  exact V.cPC u hu
theorem zax {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (V : b2D F T a b p) (D : aHY V.toaqx)
    (ha : Real.sqrt a ∈ abF a b) :
    cCU V.toaqx D (Real.sqrt a) ha = 0 := by
  have hzero : (0 : ℝ) ∈ V.toaqx.afZ :=
    ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  apply zaw F
    (fun _ ↦ T - (Real.sqrt a) ^ 2) isOpen_Ioo (V.wJ (Real.sqrt a))
    (D.c1o (Real.sqrt a) ha) hzero
  intro u hu
  exact (qgN V hu).trans (qgN V hzero).symm
theorem fQm {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (V : b2D F T a b p) (D : aHY V.toaqx)
    (yP : acy (n := n) V.toaqx.ac1
      (abF a b) (Real.sqrt b) = 0) :
    cKx V.toaqx D = 0 := by
  simp only [cKx, yP,
    zax V D, map_zero, zero_apply, sub_self]
end PoincareMT.aaE.Variation.Geometry
namespace PoincareMT.aaE.Variation
open Geometry
end PoincareMT.aaE.Variation
namespace PoincareMT.oz
open aaE.Variation aaE.Variation.Geometry
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
theorem zat (K : oz 2 M)
    {τ : ℝ} {p : adA K.flow 0 0 τ}
    (hmin : ∀ q : adA K.flow 0 0 τ, q.curve 0 = p.curve 0 →
      ag4 K.flow 0 0 τ p.curve ≤ ag4 K.flow 0 0 τ q.curve)
    (V : b2D K.flow 0 0 τ p) (D : aHY V.toaqx)
    (yP : acy (n := 2) V.toaqx.ac1
      (abF 0 τ) (Real.sqrt τ) = 0)
    (hdd : HasDerivAt (deriv (cC2 V.toaqx))
      (cKx V.toaqx D + by1 V.toaqx D)
      0) :
    0 ≤ by1 V.toaqx D := by
  have h := K.iEk hmin V hdd
  simpa only [fQm V D yP, zero_add] using h
end PoincareMT.oz
end
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.oz
open aaE aaE.aun
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency true in
theorem qgF (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (γ : ℝ → M) (m : ℕ) (t : Fin (m + 1) → ℝ)
      (x : Fin m → M) (Q : Fin m → Set M)
      (w : ∀ i : Fin m, aKq (Qa ℝ (Fin 2)) (t i.castSucc) (t i.succ)),
      Qq γ ∧ γ 0 = p ∧
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = Real.sqrt τ ∧
      (∀ i, Qi (Q i) ∧
        γ '' Icc (t i.castSucc) (t i.succ) ⊆ interior (Q i) ∧
        Q i ⊆ (chartAt (Qa ℝ (Fin 2)) (x i)).source) ∧
      (∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
        extChartAt (𝓡 2) (x i) (γ s) = extChartAt (𝓡 2) (x i) (γ (t i.castSucc)) +
          ∫ r in t i.castSucc..s, w i r) ∧
      (∑ i : Fin m,
        ((∫ s in t i.castSucc..t i.succ,
          a4H K.flow 0 (x i) (s, γ s) (w i s) (w i s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (γ s))) ≤
        2 * Real.sqrt τ * K.aZ9 p τ := by
  classical
  let : Qu M := byY (K.flow.metric 0)
  obtain ⟨paths, γ, m, t, x, Q, v, w, B, hstart, hanti, afT, hγ, hγ0,
    hlim, ht, ht0, htend, hQ, hαQ, hv, anz, aaj⟩ :=
    K.zbC p hτ
  let α : ℕ → ℝ → M := fun k s => (paths k).curve (s ^ 2)
  have acW (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hleft (i : Fin m) : 0 ≤ t i.castSucc := by
    rw [← ht0]
    exact ht (Fin.zero_le _)
  have hright (i : Fin m) : t i.succ ≤ Real.sqrt τ := by
    rw [← htend]
    exact ht (Fin.le_last _)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc 0 (Real.sqrt τ) :=
    Icc_subset_Icc (hleft i) (hright i)
  have eXm (i : Fin m) : Ioo (t i.castSucc) (t i.succ) ⊆ Ioo 0 (Real.sqrt τ) :=
    Ioo_subset_Ioo (hleft i) (hright i)
  have hα (i : Fin m) (k : ℕ) : Qj (α k) (Icc (t i.castSucc) (t i.succ)) := by
    apply (paths k).continuous.comp (continuous_id.pow 2).continuousOn
    intro s hs
    exact ⟨sq_nonneg s, (Real.le_sqrt (hsub i hs).1 hτ.le).mp (hsub i hs).2⟩
  have hreg (i : Fin m) (k : ℕ) :
      Ql (𝓘(ℝ, ℝ)) (𝓡 2) 1 (α k) (Ioo (t i.castSucc) (t i.succ)) := by
    apply (paths k).regular.comp ((contDiff_id.pow 2).contMDiff.contMDiffOn)
    intro s hs
    exact ⟨sq_pos_of_pos (eXm i hs).1,
      (Real.lt_sqrt (eXm i hs).1.le).mp (eXm i hs).2⟩
  have hγQ (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ)) (Q i) :=
    fun s hs => interior_subset ((hQ i).2.1 (mem_image_of_mem γ hs))
  have aoS (i : Fin m) : Qj
      (fun z : ℝ × M =>
        2 * z.1 ^ 2 * (K.flow.connection (0 - z.1 ^ 2)).aF z.2)
      (Icc (t i.castSucc) (t i.succ) ×ˢ Q i) :=
    K.eed (hleft i) (acW i) (Q i)
  have aqP (i : Fin m) (k : ℕ) : Qm
      (axb K.flow 0 (α k)) volume (t i.castSucc) (t i.succ) := by
    apply (fpj (paths k)).1.mono_set
    simpa only [uIcc_of_le (acW i), uIcc_of_le (Real.sqrt_nonneg τ)] using hsub i
  have zQ (k : ℕ) :
      (∑ i : Fin m,
        ((∫ s in t i.castSucc..t i.succ,
          a4H K.flow 0 (x i) (s, α k s) (v i k s) (v i k s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (α k s))) ≤
        ag4 K.flow 0 0 τ (paths k).curve := by
    have heq (i : Fin m) := eWB K.flow 0 (acW i) (x i) (α k)
      (hreg i k) (fun s hs => (hQ i).2.2 (hαQ i k hs))
      ((aoS i).comp (continuousOn_id.prodMk (hα i k))
        (fun s hs => ⟨hs, hαQ i k hs⟩)) (aqP i k) (v i k) (hv i k).2
    simp_rw [heq]
    have hsum := qg7 t ht (axb K.flow 0 (α k))
      (by simpa only [ht0, htend] using (fpj (paths k)).1)
    rw [hsum, ht0, htend]
    exact (fpj (paths k)).2.le
  refine ⟨γ, m, t, x, Q, w, hγ, hγ0, ht, ht0, htend, hQ, anz, ?_⟩
  exact @j2a 2 M (byY (K.flow.metric 0))
    inferInstance inferInstance (Iic 0) K.flow 0 (Fin m) inferInstance
    (fun i => t i.castSucc) (fun i => t i.succ)
    acW x Q (fun i => (hQ i).1) (fun i => (hQ i).2.2)
    (fun _ s _ => show 0 - s ^ 2 ∈ Iic 0 from by
      exact sub_nonpos.mpr (sq_nonneg s))
    aoS α γ hα (fun _ => hγ.continuousOn) hαQ hγQ
    (fun i => hlim.mono (hsub i)) v w B (fun i k => (hv i k).1) aaj
    (fun k => ag4 K.flow 0 0 τ (paths k).curve)
    (2 * Real.sqrt τ * K.aZ9 p τ) afT zQ
end PoincareMT.oz
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type u} [Qu M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem gKV {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {α β : ℝ → M} {s : ℝ} (h : α =ᶠ[𝓝 s] β) :
    axb F T α s = axb F T β s := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  simp only [axb, jV, hd, h.eq_of_nhds]
  congr 2
  exact congrArg (fun x : M ↦ (F.metric (T - s ^ 2)).inner x
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) β s) 1)
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) β s) 1)) h.eq_of_nhds
theorem jZJ {J : Set ℝ} (F : bY n M J)
    (T : ℝ)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (htime : ∀ s ∈ Icc (t 0) (t (Fin.last m)), T - s ^ 2 ∈ J)
    (aoS : Qj
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)
      (Icc (t 0) (t (Fin.last m)) ×ˢ univ))
    (γ : ℝ → M) (β : Fin m → ℝ → M)
    (hβ : ∀ i, Qj (β i) (Icc (t i.castSucc) (t i.succ)))
    (hβa : ∀ i, β i (t i.castSucc) = γ (t i.castSucc))
    (hβb : ∀ i, β i (t i.succ) = γ (t i.succ))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo (β i) (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (w : ∀ i : Fin m, aKq (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 n) (x i) (β i s) = extChartAt (𝓡 n) (x i) (β i (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    ∃ α : ℕ → ℝ → M,
      (∀ k, Qk (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (α k) ∧
        α k (t 0) = γ (t 0) ∧ α k (t (Fin.last m)) = γ (t (Fin.last m)) ∧
        Qm (axb F T (α k)) volume (t 0) (t (Fin.last m))) ∧
      (∀ i, TendstoUniformlyOn α (β i) atTop (Icc (t i.castSucc) (t i.succ))) ∧
      Tendsto (fun k ↦ ∫ s in t 0..t (Fin.last m), axb F T (α k) s)
        atTop (𝓝 (∑ i, ((∫ s in t i.castSucc..t i.succ,
          a4H F T (x i) (s, β i s) (w i s) (w i s)) +
          ∫ s in t i.castSucc..t i.succ,
            2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (β i s)))) := by
  classical
  have acW (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last m)) :=
    Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
  choose f d a6q K hK hKs hγK hf hlim a6o using fun i : Fin m ↦
    f0f (acW i) (x i) (β i) (hβ i) (hsrc i) (w i) (anz i)
  choose α hα aiE hleft hright f0g gKn using fun k : ℕ ↦
    mje m t ht γ (fun i ↦ f i k)
      (fun i ↦ (hf i k).1)
      (fun i s hs ↦ ((hf i k).2.2.2.2.2.1 s hs).trans (hβa i))
      (fun i s hs ↦ ((hf i k).2.2.2.2.2.2.1 s hs).trans (hβb i))
      (fun i ↦ (hf i k).2.2.2.1.trans (Eventually.of_forall (fun _ ↦ hβa i)))
      (fun i ↦ (hf i k).2.2.2.2.1.trans (Eventually.of_forall (fun _ ↦ hβb i)))
  have aI4 (i : Fin m) (s : ℝ) (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      T - s ^ 2 ∈ J := htime s (hsub i hs)
  have fEF (i : Fin m) (S : Set M) : Qj
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)
      (Icc (t i.castSucc) (t i.succ) ×ˢ S) :=
    aoS.mono (fun _ hz => ⟨hsub i hz.1, mem_univ _⟩)
  have hfk (i : Fin m) (k : ℕ) : MapsTo (f i k) (Icc (t i.castSucc) (t i.succ)) (K i) :=
    (hf i k).2.2.2.2.2.2.2.1
  let v : ∀ i : Fin m, ℕ → aKq (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ) :=
    fun i k ↦ (a6q i k).toLp (d i k)
  have hv (i : Fin m) (k : ℕ) :
      (v i k : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc (t i.castSucc) (t i.succ))]
        deriv ((extChartAt (𝓡 n) (x i)) ∘ f i k) := by
    apply (a6q i k).coeFn_toLp.trans
    exact Eventually.of_forall (fun s ↦ ((hf i k).2.2.2.2.2.2.2.2 s).deriv.symm)
  have iEK (i : Fin m) (k : ℕ) :
      Qm (axb F T (f i k)) volume (t i.castSucc) (t i.succ) :=
    gKU F T (acW i) (x i) (f i k)
      (hf i k).1.continuous.continuousOn ((hf i k).1.of_le (by simp)).contMDiffOn
      (fun s hs ↦ hKs i (hfk i k hs)) (aI4 i)
      ((fEF i (K i)).comp
        (continuousOn_id.prodMk (hf i k).1.continuous.continuousOn)
        (fun s hs => ⟨hs, hfk i k hs⟩)) (v i k) (hv i k)
  have hdensity (i : Fin m) (k : ℕ) :
      EqOn (axb F T (α k)) (axb F T (f i k))
        (Ioo (t i.castSucc) (t i.succ)) := by
    intro s hs
    apply gKV
    exact eventually_of_mem (isOpen_Ioo.mem_nhds hs)
      (fun r hr ↦ aiE k i (Ioo_subset_Icc_self hr))
  have iEL (i : Fin m) (k : ℕ) :
      Qm (axb F T (α k)) volume (t i.castSucc) (t i.succ) := by
    apply (iEK i k).congr_uIoo
    intro s hs
    rw [uIoo_of_le (acW i)] at hs
    exact (hdensity i k hs).symm
  have hint (k : ℕ) :
      Qm (axb F T (α k)) volume (t 0) (t (Fin.last m)) :=
    (dd7 t _ (fun i ↦ iEL i k)).1
  have afT (i : Fin m) (k : ℕ) :
      ((∫ s in t i.castSucc..t i.succ,
        a4H F T (x i) (s, f i k s) (v i k s) (v i k s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (f i k s)) =
        ∫ s in t i.castSucc..t i.succ, axb F T (α k) s := by
    rw [eWB F T (acW i) (x i) (f i k)
      ((hf i k).1.of_le (by simp)).contMDiffOn
      (fun s hs ↦ hKs i (hfk i k hs))
      ((fEF i (K i)).comp
        (continuousOn_id.prodMk (hf i k).1.continuous.continuousOn)
        (fun s hs => ⟨hs, hfk i k hs⟩)) (iEK i k) (v i k) (hv i k)]
    exact intervalIntegral.integral_congr_Ioo_of_le (acW i)
      (fun s hs ↦ (hdensity i k hs).symm)
  refine ⟨α, fun k ↦ ⟨hα k, hleft k _ le_rfl, hright k _ le_rfl, hint k⟩, ?_, ?_⟩
  · intro i
    exact (hlim i).congr (Eventually.of_forall (fun k s hs ↦ (aiE k i hs).symm))
  · have hlocal (i : Fin m) := mjd F T (acW i) (x i)
      (hK i) (hKs i) (aI4 i) (fEF i (K i)) (f i) (β i) (fun k ↦ (hf i k).1.continuous.continuousOn)
      (hβ i) (hfk i) (hγK i) (hlim i) (v i) (w i) (a6o i)
    have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hlocal i)
    have mjf (k : ℕ) := (dd7 t _ (fun i ↦ iEL i k)).2
    simpa only [afT, mjf] using hsum
end PoincareMT.aaE.aun
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.aun
variable {E : Type*} [Qt E] [NormedSpace ℝ E] [CompleteSpace E]
theorem f0i {a b : ℝ} (u η : ℝ → E)
    (hu : Qj u (Icc a b)) (hη : Qj η (Icc a b))
    {K : Set E} (huK : u '' Icc a b ⊆ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : ℝ, |ε| < δ →
      MapsTo (fun s ↦ u s + ε • η s) (Icc a b) K := by
  obtain ⟨r, hr, aby⟩ := (isCompact_Icc.image_of_continuousOn hu).exists_cthickening_subset_open
    isOpen_interior huK
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCp : 0 < C + 1 := by positivity
  let δ := min 1 (r / (C + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hr hCp)
  have hδr : δ * (C + 1) ≤ r := (le_div_iff₀ hCp).mp (min_le_right _ _)
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro ε hε s hs
  have cel : ‖η s‖ ≤ C := (hD s hs).trans (le_max_left _ _)
  have hnorm : ‖ε • η s‖ < r := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left cel (abs_nonneg ε)
    have hmul' := mul_le_mul_of_nonneg_right hε.le hC
    nlinarith
  apply interior_subset (aby ?_)
  apply Metric.mem_cthickening_of_dist_le _ (u s) _ _ (mem_image_of_mem u hs)
  simpa only [dist_eq_norm, add_sub_cancel_left] using hnorm.le
theorem zb2 {a b : ℝ} (hab : a ≤ b)
    (u : ℝ → E) (w : aKq E a b)
    (hw : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r)
    (η ν : ℝ → E) (hη : Qj η (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt η (ν s) s)
    (hν : MemLp ν 2 (volume.restrict (Icc a b))) (ε : ℝ) :
    ∃ v : aKq E a b,
      (v : ℝ → E) =ᵐ[volume.restrict (Icc a b)] (fun s ↦ w s + ε • ν s) ∧
      ∀ s ∈ Icc a b, u s + ε • η s = u a + ε • η a + ∫ r in a..s, v r := by
  have hLp : MemLp (fun s ↦ w s + ε • ν s) 2 (volume.restrict (Icc a b)) :=
    (Lp.memLp w).add (hν.const_smul ε)
  let v := hLp.toLp (fun s ↦ w s + ε • ν s)
  refine ⟨v, hLp.coeFn_toLp, ?_⟩
  intro s hs
  have hsub : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hs.2
  have mjl : Qm w volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((Lp.memLp w).integrable (by norm_num))
  have cib := mjl.mono_set hsub
  have iEO : Qm ν volume a s := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    exact IntegrableOn.mono_set (hν.integrable (by norm_num)) (Icc_subset_Icc_right hs.2)
  have heq : (∫ r in a..s, v r) = ∫ r in a..s, w r + ε • ν r := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl) hLp.coeFn_toLp
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hη.mono (Icc_subset_Icc_right hs.2))
    (fun r hr ↦ hd r ⟨hr.1, hr.2.trans_le hs.2⟩) iEO
  have hεν : Qm (fun r ↦ ε • ν r) volume a s := iEO.smul ε
  rw [heq, intervalIntegral.integral_add cib hεν,
    intervalIntegral.integral_smul, avp, hw s hs, smul_sub]
  abel
universe uM
variable {n : ℕ} {M : Type uM} [Qu M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem iBj {a b : ℝ} (x : M)
    (γ : ℝ → M) (hγ : Qj γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (η : ℝ → Qa ℝ (Fin n)) (hη : Qj η (Icc a b)) :
    ∃ K : Set (Qa ℝ (Fin n)), Qi K ∧
      K ⊆ (extChartAt (𝓡 n) x).target ∧
      (extChartAt (𝓡 n) x ∘ γ) '' Icc a b ⊆ interior K ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : ℝ, |ε| < δ →
        MapsTo (fun s ↦ extChartAt (𝓡 n) x (γ s) + ε • η s) (Icc a b) K := by
  let e := extChartAt (𝓡 n) x
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qj (e ∘ γ) (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  have htarget : (e ∘ γ) '' Icc a b ⊆ e.target := by
    rintro _ ⟨s, hs, rfl⟩
    exact e.map_source (aG9 hs)
  obtain ⟨K, hK, huK, hKt⟩ := exists_compact_between
    (isCompact_Icc.image_of_continuousOn hu) (isOpen_extChartAt_target (I := 𝓡 n) x) htarget
  obtain ⟨δ, hδ, hδ1, hδK⟩ := f0i (e ∘ γ) η hu hη huK
  exact ⟨K, hK, hKt, huK, δ, hδ, hδ1, hδK⟩
theorem iBk {a b : ℝ} (hab : a ≤ b)
    (x : M) (γ : ℝ → M) (hγ : Qj γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (w : aKq (Qa ℝ (Fin n)) a b)
    (hw : ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (γ s) =
      extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r)
    (η ν : ℝ → Qa ℝ (Fin n))
    (hη : Qj η (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt η (ν s) s)
    (hν : MemLp ν 2 (volume.restrict (Icc a b)))
    (hηa : η a = 0) (hηb : η b = 0) (ε : ℝ)
    (htarget : MapsTo (fun s ↦ extChartAt (𝓡 n) x (γ s) + ε • η s) (Icc a b)
      (extChartAt (𝓡 n) x).target) :
    ∃ (ξ : ℝ → M) (v : aKq (Qa ℝ (Fin n)) a b),
      Qj ξ (Icc a b) ∧ ξ a = γ a ∧ ξ b = γ b ∧
      MapsTo ξ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source ∧
      (∀ s, ξ s = (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x (γ s) + ε • η s)) ∧
      ((v : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)]
        (fun s ↦ w s + ε • ν s)) ∧
      (∀ s ∈ Icc a b, extChartAt (𝓡 n) x (ξ s) =
        extChartAt (𝓡 n) x (γ s) + ε • η s) ∧
      ∀ s ∈ Icc a b, extChartAt (𝓡 n) x (ξ s) =
        extChartAt (𝓡 n) x (ξ a) + ∫ r in a..s, v r := by
  let e := extChartAt (𝓡 n) x
  let u : ℝ → Qa ℝ (Fin n) := e ∘ γ
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qj u (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  obtain ⟨v, hv, anz⟩ := zb2 hab u w hw η ν hη hd hν ε
  let ξ : ℝ → M := fun s ↦ e.symm (u s + ε • η s)
  have hξ : Qj ξ (Icc a b) :=
    (continuousOn_extChartAt_symm (I := 𝓡 n) x).comp (hu.add (hη.const_smul ε)) htarget
  have hξa : ξ a = γ a := by
    simp only [ξ, hηa, smul_zero, add_zero]
    exact e.left_inv (aG9 ⟨le_rfl, hab⟩)
  have hξb : ξ b = γ b := by
    simp only [ξ, hηb, smul_zero, add_zero]
    exact e.left_inv (aG9 ⟨hab, le_rfl⟩)
  have bQm : MapsTo ξ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source := by
    intro s hs
    simpa only [ξ, u, Function.comp_apply, e, extChartAt_source] using e.map_target (htarget hs)
  have jU (s : ℝ) (hs : s ∈ Icc a b) : e (ξ s) = u s + ε • η s :=
    e.right_inv (htarget hs)
  refine ⟨ξ, v, hξ, hξa, hξb, bQm, fun _ ↦ rfl, hv, jU, ?_⟩
  intro s hs
  change e (ξ s) = e (ξ a) + _
  rw [jU s hs, jU a ⟨le_rfl, hab⟩]
  exact anz s hs
end PoincareMT.aaE.aun
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem x8v {F : kW.{u}} {W : aFb F}
    (T : ℝ) (hT : T ∈ F.vO)
    (paths : (F.slice T).carrier → aMw F T W)
    (cover : ∀ x, x ∈ range ((paths x).component
      ⟨T, F.ao7 hT, le_rfl⟩).inclusion) :
    ∃ n : ℕ, ∃ x8w : Fin n → aMw F T W,
      ∀ x : (F.slice T).carrier, ∃ i : Fin n,
        x ∈ range ((x8w i).component
          ⟨T, F.ao7 hT, le_rfl⟩).inclusion := by
  classical
  let U := fun x => range ((paths x).component
    ⟨T, F.ao7 hT, le_rfl⟩).inclusion
  have hopen (x) : IsOpen (U x) := by
    let C := (paths x).component ⟨T, F.ao7 hT, le_rfl⟩
    exact C.bSV.isOpen_range
  obtain ⟨s, hs⟩ := (F.aLV T hT).elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x, cover x⟩)
  refine ⟨s.card, fun i => paths (s.equivFin.symm i).1, ?_⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  refine ⟨s.equivFin ⟨y, hy⟩, ?_⟩
  change x ∈ U (s.equivFin.symm (s.equivFin ⟨y, hy⟩)).1
  simpa only [Equiv.symm_apply_apply] using hxy
theorem pUC (G54 : dBp.{u})
    {F : kW.{u}} (W : aFb F)
    (hconn : IsConnected (univ : Set (F.slice 0).carrier))
    (hzero : cvj (F.slice 0))
    (hfinite : ∀ H : ℝ, 0 ≤ H → (F.lG ∩ Icc 0 H).Finite) :
    Nonempty (cRb F W) := by
  classical
  let C0 := jW8 (F.aLV 0 F.zero_mem)
    (Classical.choice F.daV)
  have hC0 : range C0.inclusion = univ := by
    let : Qh (F.slice 0).carrier := connectedSpace_iff_univ.mpr hconn
    dsimp only [C0]
    rw [pUE, PreconnectedSpace.connectedComponent_eq_univ]
  let trace := fun T hT x => Classical.choose (pUF F T hT x)
  let paths : ∀ (T : ℝ) (_hT : T ∈ F.vO) (_x : (F.slice T).carrier),
      aMw F T W := fun T hT x =>
    x8o G54 W (trace T hT x) hT C0 hC0 hconn
      (x8x F W hzero)
  have cover (T : ℝ) (hT : T ∈ F.vO) (x : (F.slice T).carrier) :
      x ∈ range ((paths T hT x).component
        ⟨T, F.ao7 hT, le_rfl⟩).inclusion := by
    change x ∈ range (gJx (trace T hT x) C0
      ⟨T, F.ao7 hT, le_rfl⟩).inclusion
    rw [pUB _ _ hC0 hconn]
    exact Classical.choose_spec (pUF F T hT x)
  refine ⟨{
    dBm := C0
    x8e := hC0
    cAs := paths
    jzC := ?_
    pUv := cover
    pUw := fun T hT => x8v T hT (paths T hT) (cover T hT)
    x8f := hfinite }⟩
  intro T hT x
  exact pUG (trace T hT x) C0 (F.ao7 hT)
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qc E M] [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
def eU5 (N : d9 g) (s : ℝ) : Set E :=
  aL0 N s ∩ {p | ‖aDs p‖ < 1}
theorem pLr (N : d9 g) (s : ℝ) :
    IsOpen (eU5 N s) :=
  (bjo N s).inter
    (isOpen_lt aDs.continuous.norm continuous_const)
private theorem xHi (N : d9 g) (q : aZ) (s : ℝ) :
    IsOpen (aku N q s '' eU5 N s) := by
  apply Poincare.ev4 (inverse := cTk N q s)
    (pLr N s)
    (fun p hp => (a9g N q s hp.1).contMDiffWithinAt)
  · rintro y ⟨p, hp, rfl⟩
    exact (fWQ N q s hp.1).contMDiffWithinAt
  · intro p hp
    exact fmM N q s hp.1
noncomputable def fnd (N : d9 g) (q : aZ) (s : ℝ) :
    Qp (𝓡 3) (𝓡 3) E M ∞ where
  toFun := aku N q s
  invFun := cTk N q s
  source := eU5 N s
  target := aku N q s '' eU5 N s
  map_source' p hp := ⟨p, hp, rfl⟩
  map_target' := by
    rintro y ⟨p, hp, rfl⟩
    rwa [fmM N q s hp.1]
  left_inv' p hp := fmM N q s hp.1
  right_inv' := by
    rintro y ⟨p, hp, rfl⟩
    rw [fmM N q s hp.1]
  open_source := pLr N s
  open_target := xHi N q s
  contMDiffOn_toFun p hp := (a9g N q s hp.1).contMDiffWithinAt
  contMDiffOn_invFun := by
    rintro y ⟨p, hp, rfl⟩
    exact (fWQ N q s hp.1).contMDiffWithinAt
theorem xEO (N : d9 g) (q : aZ)
    (s : ℝ) {p : E} (hp : p ∈ (fnd N q s).source) (v : E) :
    ‖v‖ ≤ (2 / N.scale) * g.cV (fnd N q s p)
      (mfderiv (𝓡 3) (𝓡 3) (fnd N q s) p v) := by
  have jg := N.iO
  have hlo := (pI0 N q s hp.1 hp.2.le v).1
  change ‖v‖ ≤ (2 / N.scale) * g.cV (aku N q s p)
    (mfderiv (𝓡 3) (𝓡 3) (aku N q s) p v)
  have h := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 / N.scale)
  have hcancel : (2 / N.scale) * (N.scale / 2 * ‖v‖) = ‖v‖ := by
    field_simp [N.iO.ne']
  rwa [hcancel] at h
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.je
variable {M : Type u} {X : Type v} [Qb M] [Qb X]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qc (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  [Qf M] [Qg M] [T3Space M]
  [Qf X] [Qg X] [T3Space X]
theorem xB5
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
    (N : nJ g) (E : d9 h) (e : Qw M X)
    (hsource : N.carrier ⊆ e.source)
    (o7 : E.carrier = e '' N.j9.carrier)
    (yQ : E.dD = N.j9.dD ∘ e.symm)
    {b : ℝ} (fXq : 16 ≤ b) (hb : b < N.epsilon⁻¹)
    {gamma : ℝ → X} {s t : ℝ} (hst : s ≤ t)
    (kN : Ql 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc s t))
    (hmem : MapsTo gamma (Icc s t) (e '' N.carrier))
    (hstart : gamma s ∈ e '' N.vQ)
    (ax8 : gamma t ∈ frontier (e '' N.awn b)) :
    ∃ a ∈ Ico s t, gamma a ∈ E.lK ∧
      ENNReal.ofReal (8 * E.scale) ≤ h.pathELength gamma a t ∧
      h.edist (gamma a) E.center ≤ h.pathELength gamma a t := by
  let : T25Space X := T3Space.t25Space
  let : T2Space X := T25Space.t2Space
  let c := -N.epsilon⁻¹ / 2
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hc : -N.epsilon⁻¹ < c := by dsimp only [c]; linarith
  have hc0 : c < 0 := by dsimp only [c]; linarith
  have hb0 : 0 < b := by linarith
  have fX6 : N.vQ ⊆ e.source := by
    intro x hx
    rw [N.al8] at hx
    exact hsource hx.1
  have htarget : MapsTo gamma (Icc s t) e.target := by
    intro a ha
    obtain ⟨x, hx, heq⟩ := hmem ha
    rw [← heq]
    exact e.map_source (hsource hx)
  have xHC : MapsTo (e.symm ∘ gamma) (Icc s t) N.carrier := by
    intro a ha
    obtain ⟨x, hx, heq⟩ := hmem ha
    change e.symm (gamma a) ∈ N.carrier
    rw [← heq, e.left_inv (hsource hx)]
    exact hx
  have xHD : e.symm (gamma s) ∈ N.vQ := by
    obtain ⟨x, hx, heq⟩ := hstart
    rw [← heq, e.left_inv (fX6 hx)]
    exact hx
  have w7 := N.ewe (b := b) (by linarith) hb
  have pLA : closure (N.awn b) ⊆ e.source :=
    w7.2.trans hsource
  have cW := e.lOu w7.1 pLA
  have xHE : e.symm (gamma t) ∈ frontier (N.awn b) := by
    rw [← cW] at ax8
    obtain ⟨x, hx, heq⟩ := ax8
    rw [← heq, e.left_inv (pLA (frontier_subset_closure hx))]
    exact hx
  have hcont : Qj (N.a9h c ∘ (e.symm ∘ gamma)) (Icc s t) :=
    (N.jPL hc (hc0.trans (hb0.trans hb))).comp
      (e.symm.continuousOn.comp kN.continuousOn htarget) xHC
  have fVF : N.a9h c (e.symm (gamma s)) = c :=
    N.ir6 (Or.inl xHD)
  have dcZ : N.a9h c (e.symm (gamma t)) = b :=
    N.jPM (by linarith) hb (hc0.trans hb0).le xHE
  obtain ⟨a, ha, eVf, aw7⟩ := hcont.jPN hst
    (by simpa only [Function.comp_apply, fVF] using hc0.le)
    (by simpa only [Function.comp_apply, dcZ] using hb0)
  change N.a9h c (e.symm (gamma a)) = 0 at eVf
  have htail : MapsTo gamma (Icc a t) E.carrier := by
    intro z hz
    have j8 : c < N.a9h c (e.symm (gamma z)) := by
      rcases hz.1.eq_or_lt with heq | hlt
      · subst z
        exact eVf.symm ▸ hc0
      · exact hc0.trans (aw7 z ⟨hlt, hz.2⟩)
    rw [o7]
    exact ⟨e.symm (gamma z), (N.dUe j8).1,
      e.right_inv (htarget ⟨ha.1.trans hz.1, hz.2⟩)⟩
  have haH : (E.dD (gamma a)).2 = 0 := by
    rw [yQ, Function.comp_apply]
    exact (N.dUe (eVf.symm ▸ hc0)).2.symm.trans eVf
  have htH : (E.dD (gamma t)).2 = b := by
    rw [yQ, Function.comp_apply]
    exact (N.dUe
      (dcZ.symm ▸ hc0.trans hb0)).2.symm.trans dcZ
  have agO : gamma a ∈ E.lK :=
    (M36.b2a E).mpr ⟨htail ⟨le_rfl, ha.2.le⟩, haH⟩
  have hA : 0 < 2 / E.scale := div_pos (by norm_num) E.iO
  have avZ := E.jPK hA.le
    (fun _ hx w => E.ir5 hx w) ha.2.le
    (kN.mono (Icc_subset_Icc_left ha.1)) htail
  rw [htH, haH, sub_zero, abs_of_pos hb0] at avZ
  have uj : ENNReal.ofReal (8 * E.scale) ≤ h.pathELength gamma a t := by
    apply (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top).mp
    apply le_trans _ avZ
    rw [← ENNReal.ofReal_mul hA.le,
      show (2 / E.scale) * (8 * E.scale) = 16 by field_simp [E.iO.ne']; ring]
    exact ENNReal.ofReal_le_ofReal fXq
  refine ⟨a, ha, agO, uj, ?_⟩
  apply (E.bR1 agO E.aay).trans
  apply le_trans _ uj
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) E.iO.le)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem xuD {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    N.carrier ∩ frontier (N.j9.region b N.epsilon⁻¹) =
      N.j9.cO '' (univ ×ˢ ({b} : Set ℝ)) := by
  ext x
  constructor
  · rintro ⟨hx, ag8⟩
    have hnot : x ∉ N.j9.region b N.epsilon⁻¹ := by
      simpa only [(N.j9.cuS _ _).interior_eq] using ag8.2
    have hxK : x ∈ closure (N.awn b) :=
      (ivJ N hb hb').symm ▸ ⟨hx, hnot⟩
    rw [closure_eq_self_union_frontier,
      N.iry hb hb'] at hxK
    rcases hxK with hxV | hxS
    · obtain ⟨y, hyV, lZ2⟩ := mem_closure_iff.mp ag8.1 _
        (N.cuR hb hb') hxV
      have hyK : y ∈ closure (N.awn b) := subset_closure hyV
      rw [ivJ N hb hb'] at hyK
      exact (hyK.2 lZ2).elim
    · exact hxS
  · intro hxS
    have an3 := pIB N hb hb' hxS
    obtain ⟨z, hz, rfl⟩ := hxS
    have hzB : z.2 = b := hz.2
    have hzN : z.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
      simpa only [hzB, N.afa, mem_Ioo] using And.intro hb hb'
    refine ⟨N.aoh (N.j9.a4z hzN), an3, ?_⟩
    rw [(N.j9.cuS _ _).interior_eq]
    intro bL9
    have hlt := bL9.2.1
    rw [N.j9.cnq hzN, hzB] at hlt
    exact (lt_irrefl b) hlt
theorem xHk {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹)
    {x : M} (hx : x ∈ N.j9.carrier) :
    x ∈ closure (N.awn b) ↔ (N.j9.dD x).2 ≤ b := by
  rw [ivJ N hb hb']
  have hz := (N.j9.aa3 x hx).2
  rw [N.afa] at hz
  constructor
  · intro h
    exact le_of_not_gt (fun hlt => h.2 ⟨hx, hlt, hz.2⟩)
  · intro hle
    exact ⟨N.aoh hx, fun htail => (not_lt_of_ge hle) htail.2.1⟩
theorem xuE {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹)
    {x : M} (hx : x ∈ frontier (closure (N.awn b))) :
    ∃ U : Set M, ∃ f : M → ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ N.carrier ∧
      (∀ y ∈ U, y ∈ closure (N.awn b) ↔ f y ≤ 0) ∧ f x = 0 ∧
      Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
      ∃ d : Qd (𝓡 3) x, d ≠ 0 ∧ mvfderiv (𝓡 3) f x d ≠ 0 := by
  rw [lXd N hb hb'] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hzB : z.2 = b := hz.2
  have hzN : z.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    simpa only [hzB, N.afa, mem_Ioo] using And.intro hb hb'
  have hxN := N.j9.a4z hzN
  obtain ⟨d, hd⟩ := M45.pLv N.j9 hxN
  have b5n : d ≠ 0 := by
    intro h
    simp only [h, map_zero, zero_ne_one] at hd
  let f : M → ℝ := fun y => (N.j9.dD y).2 - b
  refine ⟨N.j9.carrier, f, N.j9.rO, hxN,
    N.aoh, ?_, ?_, ?_, d, b5n, ?_⟩
  · intro y hy
    exact (xHk N hb hb' hy).trans sub_nonpos.symm
  · dsimp [f]
    rw [N.j9.cnq hzN, hzB, sub_self]
  · intro y hy
    exact (N.j9.afX y hy).snd.sub contMDiffWithinAt_const
  · have hdiff := ((N.j9.afX _ hxN).snd.contMDiffAt
        (N.j9.rO.mem_nhds hxN)).mdifferentiableAt (by simp)
    change (mvfderiv (𝓡 3)
      ((fun y => (N.j9.dD y).2) - fun _ => b) _ ) d ≠ 0
    rw [mvfderiv_sub hdiff mdifferentiableAt_const, mvfderiv_const, sub_zero, hd]
    exact one_ne_zero
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open Proofs.je nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem pK9
    {lambda : ℝ} (aaY : lambda ∈ Icc (0 : ℝ) 1)
    (c w : ℝ) (hw : |w| ≤ 1) (f : V → ℝ) (x : V) (j : ℕ)
    (hf : Qn ℝ ∞ f (aCj lambda c x)) :
    ‖iteratedFDeriv ℝ j (fun y => w * f (aCj lambda c y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (aCj lambda c x)‖ := by
  let f' : V → ℝ := fun y => f (y + (0, c))
  have hpoint : aCj lambda 0 x + (0, c) =
      aCj lambda c x := by
    ext <;> simp [aCj]
  have gv7 : Qn ℝ ∞ f (aCj lambda 0 x + (0, c)) := by
    rw [hpoint]
    exact hf
  have hsmooth : Qn ℝ ∞ f' (aCj lambda 0 x) :=
    gv7.comp (aCj lambda 0 x) (contDiffAt_id.add contDiffAt_const)
  have h := lXJ aaY w hw f' x j hsmooth
  have hfun : (fun y => w * f (aCj lambda c y)) =
      (fun y => w * f' (aCj lambda 0 y)) := by
    funext y
    simp [f', aCj]
  rw [hfun]
  apply h.trans_eq
  dsimp only [f']
  rw [iteratedFDeriv_comp_add_right, hpoint]
theorem xEr
    {epsilon lambda c K : ℝ} (hepsilon : 0 < epsilon)
    (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * epsilon⁻¹)
    (B D : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : akJ epsilon (fun z v w => B z v w))
    (hD : akJ epsilon (fun z v w => D z v w))
    (m : ℕ)
    (yJ : ∀ q : aZ, ∀ z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (fun z v w => B z v w) (chartAt E₂ q) y i l -
          vh (fun z v w => D z v w) (chartAt E₂ q) y i l)
            (0, z)‖ ≤ K) :
    ∀ q : aZ, ∀ z ∈ Icc (-epsilon⁻¹) epsilon⁻¹,
      ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh
            (awJ lambda c (fun z v w => B z v w))
            (chartAt E₂ q) y i l -
          vh
            (awJ lambda c (fun z v w => D z v w))
            (chartAt E₂ q) y i l) (0, z)‖ ≤ K := by
  intro q z hz j hj i l
  have mJ := dE2 hepsilon aaY hc hz
  let f : V → ℝ := fun y =>
    vh (fun z v w => B z v w) (chartAt E₂ q) y i l -
      vh (fun z v w => D z v w) (chartAt E₂ q) y i l
  have hpoint : aCj lambda c (0, z) = (0, lambda * z + c) := rfl
  have hmem : (0, lambda * z + c) ∈
      (chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, mJ⟩
    rw [bfL]
    trivial
  have hf : Qn ℝ ∞ f (aCj lambda c (0, z)) := by
    rw [hpoint]
    exact ((hB q i l).contDiffAt (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hmem)).sub
      ((hD q i l).contDiffAt (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hmem))
  have aiL (a : Fin 3) : |aNf lambda a| ≤ 1 := by
    unfold aNf
    split_ifs
    · simpa only [abs_of_pos aaY.1] using aaY.2.le
    · norm_num
  have hw : |aNf lambda i * aNf lambda l| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using
      mul_le_mul (aiL i) (aiL l) (abs_nonneg _) zero_le_one
  have hfun : (fun y =>
      vh
        (awJ lambda c (fun z v w => B z v w))
        (chartAt E₂ q) y i l -
      vh
        (awJ lambda c (fun z v w => D z v w))
        (chartAt E₂ q) y i l) =
      (fun y => (aNf lambda i * aNf lambda l) *
        f (aCj lambda c y)) := by
    funext y
    rw [ew6,
      ew6, ← mul_sub]
  rw [hfun]
  exact (pK9 ⟨aaY.1.le, aaY.2.le⟩ c _ hw
    f (0, z) j hf).trans (yJ q _ mJ j hj i l)
theorem xGd
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (D : ℝ → abl)
    (hD : aiP epsilon (Icc (-1 : ℝ) 0) D) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ B : ℝ → abl,
      (∀ u ∈ Icc (-1 : ℝ) 0, akJ epsilon (B u)) →
      (∀ u ∈ Icc (-1 : ℝ) 0, ∀ q : aZ,
        ∀ z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
          ∀ j ≤ Nat.floor epsilon⁻¹, ∀ i l : Fin 3,
            ‖iteratedFDeriv ℝ j (fun y =>
              vh (B u) (chartAt E₂ q) y i l -
              vh (D u) (chartAt E₂ q) y i l)
                (0, z)‖ ≤ kappa) →
      aiP epsilon (Icc (-1 : ℝ) 0) B := by
  obtain ⟨eta, jh, cmi⟩ := lXF
    hepsilon (fun _ hu => hu.2) D hD
  let K0 : Set V := ({0} : Set E₂) ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹
  obtain ⟨A, hA, hbound⟩ := flJ
    (isCompact_Icc : Qi (Icc (-1 : ℝ) 0))
    (fun _ hu => hu.2.trans_lt zero_lt_one)
    (isCompact_singleton.prod isCompact_Icc : Qi K0) (Nat.floor epsilon⁻¹)
  let kappa := eta / (A + 1)
  have aaS : 0 < kappa := div_pos jh (by positivity)
  have cQ : A * kappa ≤ eta := by
    have hmul : (A + 1) * kappa = eta := by dsimp only [kappa]; field_simp
    nlinarith only [hmul, aaS]
  refine ⟨kappa, aaS, ?_⟩
  intro B hs yJ
  apply cmi B hs
  intro u hu z hz k hk v
  have hcenter : (0, z.2) ∈ (chartAt E₂ z.1).target ×ˢ
      Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using
      (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have h := hbound u hu z.1 (B u) (D u) epsilon (hs u hu) (hD.1 u hu)
    (0, z.2) ⟨mem_singleton 0, hz.1.le, hz.2.le⟩ hcenter kappa aaS.le
    (yJ u hu z.1 z.2 hz) k hk v
  simpa only [aVm] using h.trans cQ
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem fXT
    {M : Type u} [Qb M] [Qc E M]
    [Qe (𝓡 3) ∞ M] [T2Space M]
    {tau K R rho a b : ℝ} (kB : 0 < tau) (hK : 0 ≤ K) (atx : 2 * rho < R)
    (F : bY 3 M (Icc (-tau) 0))
    (dQ : Qp (𝓡 3) (𝓡 3) E M ∞)
    (kq : ∀ s ∈ Icc (-tau) 0, ∀ y ∈ dQ '' Metric.ball 0 R,
      (F.connection s).iQ y ≤ K)
    (yP : ∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
      a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 dQ x v v ∧
        (F.metric 0).c7 dQ x v v ≤ b * ‖v‖ ^ 2)
    {s : ℝ} (hs : s ∈ Icc (-tau) 0) {x : E}
    (hx : x ∈ Metric.closedBall 0 (2 * rho)) (v : E) :
    (a * Real.exp (-54 * K * tau)) * ‖v‖ ^ 2 ≤
        (F.metric s).c7 dQ x v v ∧
      (F.metric s).c7 dQ x v v ≤
        (b * Real.exp (54 * K * tau)) * ‖v‖ ^ 2 := by
  have hzero : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨by linarith only [kB], le_rfl⟩
  let w := mfderiv (𝓡 3) (𝓡 3) dQ x v
  have hnonneg (t : ℝ) : 0 ≤ (F.metric t).inner (dQ x) w w := by
    by_cases hw : w = 0
    · simp only [hw, map_zero, le_refl]
    · exact ((F.metric t).pos (dQ x) w hw).le
  have m5 : ∀ t ∈ Icc (-tau) 0,
      |(F.connection t).e4 (dQ x) w w| ≤
        (27 * K) * (F.metric t).inner (dQ x) w w := by
    intro t ht
    have h := (F.connection t).bxt (dQ x) w
    have hdim : Module.finrank ℝ (Qd (𝓡 3) (dQ x)) = 3 :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kq t ht _
        ⟨x, Metric.closedBall_subset_ball atx hx, rfl⟩) (by norm_num)) (hnonneg t))
  have htime := F.cHo (convex_Icc (-tau) 0) (Subset.refl _)
    (dQ x) w (27 * K) m5 hzero hs
  have hdist : |s - 0| ≤ tau := by
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2]
  have hlo : Real.exp (-54 * K * tau) * (F.metric 0).c7 dQ x v v ≤
      (F.metric s).c7 dQ x v v := by
    apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnonneg 0)) htime.1
    nlinarith only [mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 54 * K)]
  have hhi : (F.metric s).c7 dQ x v v ≤
      Real.exp (54 * K * tau) * (F.metric 0).c7 dQ x v v := by
    apply htime.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnonneg 0))
    nlinarith only [mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 54 * K)]
  have hb := yP x hx v
  constructor
  · calc
      _ = Real.exp (-54 * K * tau) * (a * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-54 * K * tau) * (F.metric 0).c7 dQ x v v :=
        mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos _).le
      _ ≤ _ := hlo
  · apply hhi.trans
    calc
      _ ≤ Real.exp (54 * K * tau) * (b * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos _).le
      _ = _ := by ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff BigOperators Topology
universe u
namespace PoincareMT.je
open Proofs.je nD M36 rH
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
theorem xBe (m : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (u v : ℝ) (q : aZ) (r : ℝ),
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => ab6 u (chartAt E₂ q) y a b -
          ab6 v (chartAt E₂ q) y a b) (0, r)‖ ≤ Z * |u - v| := by
  let f (a b : Fin 3) : V → ℝ := fun p => bv8 p * byM a b
  have hf (a b : Fin 3) : Qo ℝ ∞ (f a b) := iqK.mul contDiff_const
  let Z : ℝ := ∑ j : Fin (m + 1), ∑ a : Fin 3, ∑ b : Fin 3,
    ‖iteratedFDeriv ℝ j (f a b) (0 : V)‖
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨Z, hZ, ?_⟩
  intro u v q r j hj a b
  have heq : (fun y => ab6 u (chartAt E₂ q) y a b -
      ab6 v (chartAt E₂ q) y a b) = fun y => (v - u) • f a b y := by
    funext y
    simp only [jOB, f, smul_eq_mul]
    ring
  have hshift : iteratedFDeriv ℝ j (f a b) (0, r) =
      iteratedFDeriv ℝ j (f a b) (0 : V) := by
    have hfun : (fun p : V => f a b (p + (0, r))) = f a b := by
      funext p
      simp only [f, bv8, Prod.fst_add, add_zero]
    have h := congrArg (fun g : V → ℝ => iteratedFDeriv ℝ j g (0 : V)) hfun
    simpa only [iteratedFDeriv_comp_add_right, zero_add] using h
  have hbound : ‖iteratedFDeriv ℝ j (f a b) (0 : V)‖ ≤ Z := by
    let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hb := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (fun b _ => norm_nonneg (iteratedFDeriv ℝ j (f a b) (0 : V))) (Finset.mem_univ b)
    have ha : (∑ b : Fin 3, ‖iteratedFDeriv ℝ j (f a b) (0 : V)‖) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, ‖iteratedFDeriv ℝ j (f a b) (0 : V)‖ :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
        norm_nonneg (iteratedFDeriv ℝ j (f a b) (0 : V))) (Finset.mem_univ a)
    have hsum : (∑ a : Fin 3, ∑ b : Fin 3, ‖iteratedFDeriv ℝ j (f a b) (0 : V)‖) ≤ Z :=
      Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin (m + 1)))) (a := j')
        (f := fun k : Fin (m + 1) => ∑ a : Fin 3, ∑ b : Fin 3,
          ‖iteratedFDeriv ℝ k (f a b) (0 : V)‖)
        (fun k _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          norm_nonneg (iteratedFDeriv ℝ k (f a b) (0 : V))) (Finset.mem_univ j')
    exact (hb.trans ha).trans hsum
  rw [heq, iteratedFDeriv_const_smul_apply'
    ((hf a b).contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs, abs_sub_comm v u, hshift]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbound (abs_nonneg (u - v))
theorem xBf
    {M : Type u} [Qb M] [Qc E₃ M]
    [Qe (𝓡 3) ∞ M] [T3Space M]
    {T : ℝ} (hT : 0 < T) (F : bY 3 M (Icc 0 T))
    {g : RiemannianMetric 3 M} (N : d9 g)
    {R v H0 : ℝ} (hR : R < N.epsilon⁻¹) (hv : v ∈ Icc 0 T) (hH0 : 0 < H0)
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹) {nu : ℝ} (hnu : 0 < nu) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc 0 T, ∀ H : ℝ,
      |s - v| < delta → |H - H0| < delta →
      0 < H ∧ H ≤ H0 + 1 ∧ ∀ w ∈ Icc (0 : ℝ) 1,
      ∀ q : aZ, ∀ r ∈ Icc (-R) R, ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          H * vh
            (oP (F.metric (s * w)) N.cO) (chartAt E₂ q) y a b -
          H0 * vh
            (oP (F.metric (v * w)) N.cO) (chartAt E₂ q) y a b)
            (0, r)‖ < nu := by
  obtain ⟨B, hB, hbound⟩ := lXL hT F N hR m
  let L := H0 + 1
  have hL : 0 < L := by dsimp only [L]; linarith
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let eta := min 1 (nu / (2 * (L + B + 1)))
  have jh : 0 < eta := lt_min zero_lt_one (div_pos hnu (by positivity))
  have aed : (L + B) * eta < nu := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (L + B + 1))).mp
      (min_le_right (1 : ℝ) (nu / (2 * (L + B + 1))))
    change eta * (2 * (L + B + 1)) ≤ nu at h
    nlinarith only [h, jh, mul_nonneg hL.le jh.le, mul_nonneg hB0 jh.le]
  obtain ⟨eVb, b5b, htime⟩ := pHQ hT F N hR m hm jh
  let delta := min (H0 / 2) (min 1 (min eta eVb))
  have hdelta : 0 < delta := lt_min (half_pos hH0) (lt_min zero_lt_one (lt_min jh b5b))
  have hdH : delta ≤ H0 / 2 := min_le_left _ _
  have hd1 : delta ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have bHO : delta ≤ eta := ((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_left _ _)
  have b5b : delta ≤ eVb := ((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)
  refine ⟨delta, hdelta, ?_⟩
  intro s hs H hsv fnl
  have hH : 0 < H := by have h := (abs_lt.mp (fnl.trans_le hdH)).1; linarith
  have hHL : H ≤ L := by have h := (abs_lt.mp (fnl.trans_le hd1)).2; dsimp only [L]; linarith
  refine ⟨hH, hHL, ?_⟩
  intro w hw q r hr j hj a b
  have hsw : s * w ∈ Icc 0 T := ⟨mul_nonneg hs.1 hw.1,
    (mul_le_mul_of_nonneg_left hw.2 hs.1).trans (by simpa only [mul_one] using hs.2)⟩
  have hvw : v * w ∈ Icc 0 T := ⟨mul_nonneg hv.1 hw.1,
    (mul_le_mul_of_nonneg_left hw.2 hv.1).trans (by simpa only [mul_one] using hv.2)⟩
  have lB : |s * w - v * w| < eVb := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hw.1]
    exact ((mul_le_mul_of_nonneg_left hw.2 (abs_nonneg (s - v))).trans_eq
      (mul_one _)).trans_lt (hsv.trans_le b5b)
  let f : V → ℝ := fun y => vh
    (oP (F.metric (s * w)) N.cO) (chartAt E₂ q) y a b
  let g' : V → ℝ := fun y => vh
    (oP (F.metric (v * w)) N.cO) (chartAt E₂ q) y a b
  have mJ : r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨(neg_lt_neg hR).trans_le hr.1, hr.2.trans_lt hR⟩
  have hmem : (0, r) ∈ (chartAt E₂ q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, mJ⟩
    rw [bfL]
    trivial
  have hnhds := ((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hmem
  have hf : Qn ℝ ∞ f (0, r) :=
    (b2g
      (F.metric (s * w)) N.acz q a b).contDiffAt hnhds
  have hg : Qn ℝ ∞ g' (0, r) :=
    (b2g
      (F.metric (v * w)) N.acz q a b).contDiffAt hnhds
  have hid : (fun y => H * f y - H0 * g' y) =
      fun y => H • (f y - g' y) + (H - H0) • g' y := by funext y; simp only [smul_eq_mul]; ring
  change ‖iteratedFDeriv ℝ j (fun y => H * f y - H0 * g' y) (0, r)‖ < nu
  rw [hid, fun_iteratedFDeriv_add_apply
    (((hf.sub hg).const_smul H).of_le (by exact_mod_cast le_top))
    ((hg.const_smul (H - H0)).of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' ((hf.sub hg).of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (hg.of_le (by exact_mod_cast le_top))]
  calc
    _ ≤ ‖H • iteratedFDeriv ℝ j (fun y => f y - g' y) (0, r)‖ +
        ‖(H - H0) • iteratedFDeriv ℝ j g' (0, r)‖ := norm_add_le _ _
    _ = H * ‖iteratedFDeriv ℝ j (fun y => f y - g' y) (0, r)‖ +
        |H - H0| * ‖iteratedFDeriv ℝ j g' (0, r)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hH]
    _ ≤ L * eta + eta * B := add_le_add
      (mul_le_mul hHL (htime _ hsw _ hvw lB q r hr j hj a b).le (norm_nonneg _) hL.le)
      (mul_le_mul (fnl.trans_le bHO).le (hbound _ hvw q r hr j hj a b)
        (norm_nonneg _) jh.le)
    _ < nu := by nlinarith only [aed]
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T3Space M]
theorem xuS
    {g h : RiemannianMetric 3 M} (N : nJ g) (E : d9 h)
    (D : aO h) (aeS : E.connection = D)
    (o7 : E.carrier = N.j9.carrier)
    (yQ : E.dD = N.j9.dD)
    {y : M} (hy : y ∈ N.vQ) {r : ℝ} (hr : 0 < r)
    (hbounded : BddAbove (D.aF '' h.ball y r))
    (hnormal : aem h D (h.ball y r) = r⁻¹ ^ 2) :
    h.ball y r ⊆ N.awn (N.epsilon⁻¹ / 2) := by
  let b := N.epsilon⁻¹ / 2
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have abo : 200 ≤ N.epsilon⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos N.aBZ
    norm_num at h
    exact h
  have fXq : 16 ≤ b := by dsimp only [b]; linarith
  have hb0 : -N.epsilon⁻¹ < b := by dsimp only [b]; linarith
  have hb : b < N.epsilon⁻¹ := by dsimp only [b]; linarith
  have w7 := N.ewe hb0 hb
  intro z hz
  by_contra byN
  obtain ⟨gamma, axj, aTx, kN, uj, _⟩ :=
    h.cY5 y z hz
  obtain ⟨t, ht, afW, _, aeP⟩ := kN.continuousOn.fll
    zero_le_one (N.cuR hb0 hb)
    (axj.symm ▸ Or.inl hy) (aTx.symm ▸ byN)
  have dk8 := kN.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨u, hu, _, htail, hcenter⟩ := xuT N E o7 yQ
    fXq hb ht.1.le dk8 (fun s hs => w7.2 (aeP hs))
    (axj.symm ▸ hy) afW
  have hprefix : h.edist y (gamma u) ≤ h.pathELength gamma 0 u := by
    rw [← axj]
    exact M36.fmL h hu.1
      (kN.mono (Icc_subset_Icc_right (hu.2.le.trans ht.2)))
  have lXk : E.center ∈ h.ball y r := by
    change h.edist y E.center < ENNReal.ofReal r
    calc
      _ ≤ h.edist y (gamma u) + h.edist (gamma u) E.center :=
        M36.cuN h y (gamma u) E.center
      _ ≤ h.pathELength gamma 0 u + h.pathELength gamma u t :=
        add_le_add hprefix hcenter
      _ = h.pathELength gamma 0 t := M36.iuE h gamma hu.1 hu.2.le
      _ ≤ h.pathELength gamma 0 1 := M36.dpO h gamma le_rfl ht.2
      _ < _ := uj
  have hR : D.aF E.center ≤ r⁻¹ ^ 2 := by
    rw [← hnormal]
    have h := le_csSup hbounded (mem_image_of_mem D.aF lXk)
    simpa only [aem, image_eq_range] using h
  have jg : E.scale⁻¹ ^ 2 = D.aF E.center := by
    rw [← aeS, E.aye, inv_pow,
      ← Real.rpow_mul_natCast E.aiy.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  have bn5 : r ≤ E.scale := by
    have hsq : E.scale⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := jg.trans_le hR
    have yQ := (sq_le_sq₀ (inv_nonneg.mpr E.iO.le) (inv_nonneg.mpr hr.le)).mp hsq
    exact (inv_le_inv₀ E.iO hr).mp yQ
  have hcontradiction : ENNReal.ofReal r ≤ h.pathELength gamma 0 1 := by
    calc
      _ ≤ ENNReal.ofReal E.scale := ENNReal.ofReal_le_ofReal bn5
      _ ≤ ENNReal.ofReal (8 * E.scale) := ENNReal.ofReal_le_ofReal (by linarith [E.iO])
      _ ≤ h.pathELength gamma u t := htail
      _ ≤ h.pathELength gamma 0 1 := M36.dpO h gamma hu.1 ht.2
  exact not_lt_of_ge hcontradiction uj
theorem pHi
    {g h : RiemannianMetric 3 M} (N : nJ g) (E : d9 h)
    (D : aO h) (aeS : E.connection = D)
    (o7 : E.carrier = N.j9.carrier)
    (yQ : E.dD = N.j9.dD)
    {y : M} (hy : y ∈ N.vQ) {r : ℝ} (hr : 0 < r)
    (hbounded : BddAbove (D.aF '' h.ball y r))
    (hnormal : aem h D (h.ball y r) = r⁻¹ ^ 2) :
    Qi (closure (h.ball y r)) ∧ closure (h.ball y r) ⊆ N.carrier := by
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have w7 := N.ewe
    (b := N.epsilon⁻¹ / 2) (by linarith) (by linarith)
  have hball := closure_mono (xuS
    N E D aeS o7 yQ hy hr hbounded hnormal)
  exact ⟨w7.1.of_isClosed_subset isClosed_closure hball, hball.trans w7.2⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem pHZ
    {g : RiemannianMetric 3 M} (N : d9 g) (h : RiemannianMetric 3 M)
    {lambda c : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹)
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    awJ lambda c (oP h N.cO) z v w =
      oP h (N.cO ∘ ayO lambda c) z v w := by
  have hz' : ayO lambda c z ∈
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨mem_univ _, dE2 N.epsilon_pos aaY hc
      ⟨hz.1.le, hz.2.le⟩⟩
  have hNd := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz')).mdifferentiableAt (by simp)
  have hAd := ((eUV lambda c) z).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z hNd hAd
  simp only [awJ, oP, Function.comp_apply,
    hchain, ContinuousLinearMap.comp_apply, ivT]
theorem xvB [T3Space M]
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (G : bY 3 M (Icc a b)) (t0 : Icc a b)
    (N : d9 (G.metric t0.val))
    (aeS : N.connection = G.connection t0.val)
    (acR : a < t0.val - ((G.connection t0.val).aF N.center)⁻¹)
    (htop : t0.val < b)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => (G.connection t0.val).aF N.center *
        oP
          (G.metric (t0.val + u / (G.connection t0.val).aF N.center))
          N.cO z v w)) :
    ∃ lambda : ℝ, lambda ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ p : Icc a b × M in 𝓝 (t0, N.center),
        0 < (G.connection p.1.val).aF p.2 ∧
        (∀ u ∈ Icc (-1 : ℝ) 0,
          p.1.val + u / (G.connection p.1.val).aF p.2 ∈ Icc a b) ∧
        ∃ N' : d9 (G.metric p.1.val),
          N'.epsilon = N.epsilon ∧ N'.center = p.2 ∧
          N'.connection = G.connection p.1.val ∧
          N'.carrier = eUW N lambda (N.dD p.2).2 ∧
          N'.carrier ⊆ N.carrier ∧
          N'.cO = N.cO ∘
            ayO lambda (N.dD p.2).2 ∧
          aiP N.epsilon (Ioc (-1 : ℝ) 0)
            (fun u z v w => (G.connection p.1.val).aF p.2 *
              oP
                (G.metric (p.1.val + u / (G.connection p.1.val).aF p.2))
                N'.cO z v w) := by
  let T : Icc a b × M → ℝ := fun p => p.1.val
  let Q : Icc a b × M → ℝ := fun p => (G.connection p.1.val).aF p.2
  let c : Icc a b × M → ℝ := fun p => (N.dD p.2).2
  have hT : ContinuousAt T (t0, N.center) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have hmap : Qq (fun p : Icc a b × M => (p.1.val, p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hQ : ContinuousAt Q (t0, N.center) :=
    ((hC.azp 3 M (Icc a b) G).continuousOn.comp_continuous hmap
      (fun p => ⟨p.1.property, mem_univ p.2⟩)).continuousAt
  have hcenter : N.center ∈ N.carrier :=
    N.abQ N.aay
  have hc : ContinuousAt c (t0, N.center) := by
    have mJ : ContinuousAt (fun y : M => (N.dD y).2) N.center :=
      (N.afX.continuousOn.continuousAt
        (N.rO.mem_nhds hcenter)).snd
    exact mJ.comp (f := (Prod.snd : Icc a b × M → M))
      (x := (t0, N.center)) continuous_snd.continuousAt
  have hc0 : c (t0, N.center) = 0 := by
    have hmem := N.aay
    rw [N.amF] at hmem
    obtain ⟨⟨q, s⟩, ⟨_hq, hs⟩, hpoint⟩ := hmem
    have hs0 : s = 0 := hs
    subst s
    have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
    have hinv := N.cnq (z := (q, 0)) hzero
    dsimp only [c]
    rw [← hpoint]
    exact congrArg Prod.snd hinv
  have hQ0 : 0 < Q (t0, N.center) := by
    change 0 < (G.connection t0.val).aF N.center
    rw [← aeS]
    exact N.aiy
  obtain ⟨lambda, aaY, iJ⟩ := xwH
    hab G N hT hQ hc hc0 hQ0 acR htop acg
  refine ⟨lambda, aaY, ?_⟩
  have o7 : ∀ᶠ p : Icc a b × M in 𝓝 (t0, N.center), p.2 ∈ N.carrier :=
    (N.rO.preimage continuous_snd).mem_nhds hcenter
  filter_upwards [iJ, o7] with p hp hx
  have aiA : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => Q p * oP (G.metric (T p + u / Q p))
        (N.cO ∘ ayO lambda (c p)) z v w) := by
    apply hp.2.2.2.congr_cylinder
    intro u _hu z hz v w
    exact congrArg (fun q : ℝ => Q p * q)
      (pHZ N _ aaY hp.2.1 hz v w)
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have lZ : acF N.epsilon 0
      (fun z v w => Q p * oP (G.metric (T p))
        (N.cO ∘ ayO lambda (c p)) z v w) := by
    have h : acF N.epsilon 0
        (fun z v w => Q p * oP (G.metric (T p + 0 / Q p))
          (N.cO ∘ ayO lambda (c p)) z v w) :=
      ⟨aiA.1 0 hzero, aiA.2.choose, aiA.2.choose_spec.1,
        aiA.2.choose_spec.2 0 hzero⟩
    simpa only [zero_div, add_zero] using h
  obtain ⟨N', hepsilon, bdS, dTq, apV, _hinverse,
    _hsphere, jTF, _hcoordinateHEq⟩ :=
    pHI N aaY hp.2.1 p.2 hx rfl
      (G.connection p.1.val) hp.1 lZ
  refine ⟨hp.1, hp.2.2.1, N', hepsilon, bdS, jTF, dTq, ?_,
    apV, ?_⟩
  · rw [dTq]
    exact inter_subset_left
  · rw [apV]
    exact aiA
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem pEu
    (E : amG g₀ K P slice metric T) (i : Fin E.w6) :
    range (E.atJ i) ⊆ connectedComponent (E.caps i).tip := by
  let e : (E.ah7 i).output.carrier ≃ₜ cZ :=
    (Classical.choice (E.ah7 i).gGO).trans Homeomorph.ulift
  let : Qh (E.ah7 i).output.carrier :=
    e.connectedSpace_iff.mpr inferInstance
  rw [← E.cSN i]
  exact (isPreconnected_range (E.bJh i).continuous).subset_connectedComponent
    (mem_range_self (E.ah7 i).tip)
theorem pEv
    (E : amG g₀ K P slice metric T) (i : Fin E.w6) :
    (E.caps i).carrier ⊆ connectedComponent (E.caps i).tip := by
  rw [← E.b6F i]
  exact (image_subset_range _ _).trans (pEu E i)
theorem xl6
    (E : amG g₀ K P slice metric T) (i : Fin E.w6) :
    ¬ Qi (univ : Set (E.ah7 i).output.carrier) := by
  intro hcompact
  let e : (E.ah7 i).output.carrier ≃ₜ cZ :=
    (Classical.choice (E.ah7 i).gGO).trans Homeomorph.ulift
  have h := hcompact.image e.continuous
  rw [image_univ, e.surjective.range_eq] at h
  exact noncompact_univ cZ h
theorem xl7
    (E : amG g₀ K P slice metric T) (i : Fin E.w6)
    {r : ℝ} (hr : 0 < r)
    (hcompact : Qi (closure ((E.ah7 i).metric.ball
      (E.ah7 i).tip r))) :
    ¬ connectedComponent (E.caps i).tip ⊆ (metric T).ball (E.caps i).tip r := by
  intro hsub
  let : Nonempty (E.ah7 i).output.carrier := ⟨(E.ah7 i).tip⟩
  have himage := (E.ah7 i).metric.pqn (metric T)
    (E.bJh i) (E.cJq i) (E.chj i)
    (E.ah7 i).tip hr hcompact
  rw [E.cSN i] at himage
  have hall : (E.ah7 i).metric.ball (E.ah7 i).tip r = univ := by
    apply eq_univ_of_forall
    intro y
    have hy := hsub (pEu E i (mem_range_self y))
    rw [← himage] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    exact (E.cJq i hzy) ▸ hz
  rw [hall, closure_univ] at hcompact
  exact xl6 E i hcompact
theorem xl8
    (E : amG g₀ K P slice metric T) (i : Fin E.w6)
    (x : (slice T).carrier) {r : ℝ} (hr : 0 < r)
    (hcompact : Qi (closure ((E.ah7 i).metric.ball
      (E.ah7 i).tip r)))
    (hdiam : aog (metric T) (connectedComponent x) < ENNReal.ofReal r) :
    Disjoint (connectedComponent x) (E.caps i).carrier := by
  apply Set.disjoint_left.2
  intro y hy hcap
  have htip := pEv E i hcap
  have hcc : connectedComponent x = connectedComponent (E.caps i).tip :=
    (connectedComponent_eq hy).trans (connectedComponent_eq htip).symm
  apply xl7 E i hr hcompact
  intro z hz
  rw [← hcc] at hz
  have xl9 : (E.caps i).tip ∈ connectedComponent x := by
    rw [hcc]
    exact mem_connectedComponent
  exact ((bqQ (connectedComponent x) (E.caps i).tip z).trans
    (gFt xl9 hz)).trans_lt hdiam
theorem xma
    (E : amG g₀ K P slice metric T) (i : Fin E.w6)
    (x : (slice T).carrier) {eta rho : ℝ}
    (Q : azy g₀ (E.ah7 i).output (E.ah7 i).metric
      (E.ah7 i).tip (E.vP i).b9.scale eta)
    (jh : eta < 1) (jD : 0 < rho) (adr : rho < eta⁻¹)
    (hdiam : aog (metric T) (connectedComponent x) <
      ENNReal.ofReal (Real.sqrt ((E.vP i).b9.scale ^ 2 * (1 - eta)) * rho)) :
    Disjoint (connectedComponent x) (E.caps i).carrier := by
  apply xl8 E i x
    (mul_pos (Real.sqrt_pos.mpr (mul_pos (sq_pos_of_pos Q.iO)
      (sub_pos.mpr jh))) jD)
    (Q.pqX jh jD adr) hdiam
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {g0 : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem xxG
    (E : amG g0 K P slice metric T) (i : Fin E.w6)
    (x y : (E.ah7 i).output.carrier) :
    (metric T).edist (E.atJ i x) (E.atJ i y) ≤
      (E.ah7 i).metric.edist x y :=
  (E.ah7 i).metric.jOI (metric T)
    (E.bJh i) (fun z v => (E.chj i z v v).le) x y
theorem xxH
    (E : amG g0 K P slice metric T) (i : Fin E.w6)
    {A : Set (E.ah7 i).output.carrier} (hA : Qs A) :
    m7 (metric T) (E.atJ i '' A) =
      m7 (E.ah7 i).metric A := by
  let R := E.ah7 i
  let : Nonempty R.output.carrier := ⟨R.tip⟩
  let e := Poincare.eTJ (E.atJ i) univ isOpen_univ
    (E.bJh i).contMDiffOn (E.cJq i).injOn
    (fun x _ => R.metric.aXJ (metric T) x (E.chj i x))
  have hmap : (e.toOpenPartialHomeomorph : R.output.carrier → (slice T).carrier) =
      E.atJ i := rfl
  have hnorm (x : R.output.carrier) (v : Qd (𝓡 3) x) :
      (metric T).cV (E.atJ i x)
        (mfderiv (𝓡 3) (𝓡 3) (E.atJ i) x v) = R.metric.cV x v :=
    congrArg Real.sqrt (E.chj i x v v)
  have hf := e.contMDiffOn.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have hi := e.contMDiffOn_invFun.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  have j4 := nD.dEt
    R.metric (metric T) e.toOpenPartialHomeomorph hf (C := 1) zero_lt_one
    (fun x _ v => by
      change (metric T).cV (E.atJ i x)
        (mfderiv (𝓡 3) (𝓡 3) (E.atJ i) x v) ≤ 1 * R.metric.cV x v
      simpa only [one_mul] using (hnorm x v).le) hA (subset_univ A)
  have jG := nD.irX
    R.metric (metric T) e.toOpenPartialHomeomorph hf hi (C := 1) zero_lt_one
    (fun x _ v => by
      change R.metric.cV x v ≤ 1 * (metric T).cV (E.atJ i x)
        (mfderiv (𝓡 3) (𝓡 3) (E.atJ i) x v)
      simpa only [one_mul] using (hnorm x v).ge) hA (subset_univ A)
  exact le_antisymm
    (by simpa only [hmap, ENNReal.ofReal_one, one_pow, one_mul] using j4)
    (by simpa only [hmap, ENNReal.ofReal_one, one_pow, one_mul] using jG)
end PoincareMT.Proofs.je
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
private noncomputable def fXn (q : aZ) (a : ℝ) :
    Set e8 := wI.b6X.ball q a ×ˢ Ioo (-a) 0
private theorem pGW (q : aZ) (a : ℝ) :
    IsOpen (fXn q a) := by
  have hball : IsOpen (wI.b6X.ball q a) := by
    change IsOpen {y : aZ |
      wI.b6X.edist q y < ENNReal.ofReal a}
    simp_rw [wI.b6X, beT,
      Poincare.Geometry.Riemannian.akh.cGd
        (by norm_num : 1 ≤ (2 : ℕ))]
    apply isOpen_lt _ continuous_const
    exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (ENNReal.continuous_ofReal.comp (by fun_prop))
  exact hball.prod isOpen_Ioo
private theorem xtU (q : aZ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ENNReal.ofReal (wI.cCp * a ^ 2 * a) ≤
      cBw (fXn q a) := by
  rw [fXn, ior, Measure.prod_prod,
    Real.volume_Ioo, zero_sub, neg_neg]
  rw [ENNReal.ofReal_mul
    (mul_nonneg wI.ivD.le (sq_nonneg a))]
  exact mul_le_mul' (wI.pGX q ha ha1) le_rfl
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {g0 : k5}
  {K : agd} {I : aPV K g}
private theorem pGY (N : d9 g)
    (q : aZ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    fXn q a ⊆ N.acG := by
  apply (wI.lW8 N q ha1).trans'
  intro z hz
  exact ⟨hz.1, hz.2.1, hz.2.2.trans ha⟩
private theorem xtV (N : d9 g)
    (q : aZ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    N.cO '' fXn q a ⊆ N.region (-N.epsilon⁻¹) 0 := by
  rintro _ ⟨z, hz, rfl⟩
  have hdom := pGY N q ha ha1 hz
  refine ⟨M36.b6y N z hdom, ?_, ?_⟩
  · rw [M36.bPV N z hdom]
    exact hdom.2.1
  · rw [M36.bPV N z hdom]
    exact hz.2.2
variable [Qf M] [Qg M] [T3Space M]
private theorem xtW (R : aCQ g0 I)
    (q : aZ) (hq : I.b9.cO (q, 0) = I.b9.center)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    R.collapse '' (I.b9.cO '' fXn q a) ⊆
      R.metric.ball (R.collapse I.b9.center) (4 * I.b9.scale * a) := by
  let N := I.b9
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : R.output.carrier → Type _) :=
    ⟨R.metric.toRiemannianMetric⟩
  have hroot : Real.sqrt (1 + N.epsilon) < 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos]),
      Real.sqrt_nonneg (1 + N.epsilon), N.aiJ]
  let C := N.scale * Real.sqrt (1 + N.epsilon)
  have hC : 0 ≤ C := mul_nonneg N.iO.le (Real.sqrt_nonneg _)
  rintro x ⟨_, ⟨⟨r, z⟩, hz, rfl⟩, rfl⟩
  have aaW := (xtP R q r).trans
    (mul_le_mul' (le_refl (ENNReal.ofReal C)) hz.1.le)
  rw [← ENNReal.ofReal_mul hC] at aaW
  have mJ := xtQ R r
    (show z ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [hz.2.1], hz.2.2.le⟩)
  have habs : |z| ≤ a := by rw [abs_of_neg hz.2.2]; linarith [hz.2.1]
  have aEv := mJ.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left habs hC))
  change R.metric.edist (R.collapse N.center) (R.collapse (N.cO (r, z))) <
    ENNReal.ofReal _
  rw [← hq]
  calc
    _ ≤ R.metric.edist (R.collapse (N.cO (q, 0)))
          (R.collapse (N.cO (r, 0))) +
        R.metric.edist (R.collapse (N.cO (r, 0)))
          (R.collapse (N.cO (r, z))) := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (C * a) + ENNReal.ofReal (C * a) := add_le_add aaW aEv
    _ = ENNReal.ofReal (2 * C * a) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hC ha.le) (mul_nonneg hC ha.le)]
      congr 1
      ring
    _ < ENNReal.ofReal (4 * N.scale * a) := by
      apply (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) N.iO) ha)).mpr
      have h := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hroot N.iO) ha
      dsimp [C]
      nlinarith
variable [SecondCountableTopology M]
private theorem xtX (R : aCQ g0 I)
    (q : aZ) (hq : I.b9.cO (q, 0) = I.b9.center)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ENNReal.ofReal (I.b9.scale ^ 3 * wI.cCp * a ^ 3 / 8) ≤
      m7 R.metric
        (R.metric.ball (R.collapse I.b9.center) (4 * I.b9.scale * a)) := by
  let N := I.b9
  have cmb := N.iO
  have hroot : 1 / 2 ≤ Real.sqrt (1 - N.epsilon) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ]),
      Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have xg : ENNReal.ofReal (N.scale / 2) ^ 3 ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 := by
    gcongr
    nlinarith [N.iO]
  have hdom := pGY N q ha ha1
  have hopen : IsOpen (N.cO '' fXn q a) :=
    N.aMz.isOpen_image_of_subset_source
      (pGW q a) hdom
  have ana := xtO R hopen.measurableSet
    (xtV N q ha ha1)
  have amm := N.ion (pGW q a).measurableSet hdom
  have h := (mul_le_mul' xg (xtU q ha ha1)).trans amm.1
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ N.scale / 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N.scale / 2) ^ 3)] at h
  have heq : N.scale ^ 3 * wI.cCp * a ^ 3 / 8 =
      (N.scale / 2) ^ 3 * (wI.cCp * a ^ 2 * a) := by ring
  rw [heq]
  apply h.trans
  rw [← M15.auP g, ← ana]
  exact measure_mono (xtW R q hq ha ha1)
theorem xtY (R : aCQ g0 I)
    {s : ℝ} (hs : 0 < s) (jg : s ≤ I.b9.scale) :
    ENNReal.ofReal (wI.cCp / 512 * s ^ 3) ≤
      m7 R.metric (R.metric.ball (R.collapse I.b9.center) s) := by
  let N := I.b9
  have cmb := N.iO
  obtain ⟨⟨q, z⟩, ⟨_, hz⟩, hq⟩ := N.amF ▸ N.aay
  have hz0 : z = 0 := hz
  subst z
  let a := s / (4 * N.scale)
  have ha : 0 < a := div_pos hs (mul_pos (by norm_num) N.iO)
  have ha1 : a ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * N.scale)).mpr
    linarith [N.iO]
  have heq : 4 * N.scale * a = s := by dsimp [a]; field_simp [N.iO.ne']
  have h := xtX R q hq ha ha1
  rw [heq] at h
  convert h using 1
  congr 1
  dsimp [a]
  field_simp [N.iO.ne']
  ring
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
noncomputable def fnw (A : ℝ) : ℝ := (Real.cosh A)⁻¹ ^ 2 / 8
theorem pM0 (A : ℝ) :
    0 < fnw A ∧ fnw A ≤ 1 := by
  have jfD : 1 ≤ Real.cosh A := Real.one_le_cosh A
  have hi : 0 < (Real.cosh A)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le jfD)
  have hi1 : (Real.cosh A)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 jfD
  constructor
  · exact div_pos (sq_pos_of_pos hi) (by norm_num)
  · unfold fnw
    have hsq : (Real.cosh A)⁻¹ ^ 2 ≤ 1 := by nlinarith
    linarith
variable {M : Type u} [Qb M] [T3Space M] [SecondCountableTopology M]
  [Qf M] [Qg M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xKG (g : RiemannianMetric 3 M) (D : aO g)
    (x y : M) {A r k : ℝ} (hA : 0 < A) (hr : 0 < r) (hk : 0 < k)
    (hxy : g.edist y x < ENNReal.ofReal r)
    (hcompact : Qi (closure (g.ball y (2 * r))))
    (kq : ∀ z ∈ g.ball y (2 * r), D.iQ z ≤ (A / (2 * r)) ^ 2)
    (z9 : ENNReal.ofReal (k * r ^ 3) ≤ m7 g (g.ball x r)) :
    ENNReal.ofReal (fnw A * k * r ^ 3) ≤
      m7 g (g.ball y r) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsub : g.ball x r ⊆ g.ball y (2 * r) := by
    intro z hz
    change g.edist y z < ENNReal.ofReal (2 * r)
    rw [two_mul, ENNReal.ofReal_add hr.le hr.le]
    exact lt_of_le_of_lt Manifold.riemannianEDist_triangle (ENNReal.add_lt_add hxy hz)
  have o9 : ENNReal.ofReal ((k / 8) * (2 * r) ^ 3) ≤
      m7 g (g.ball y (2 * r)) := by
    rw [show (k / 8) * (2 * r) ^ 3 = k * r ^ 3 by ring]
    exact z9.trans (measure_mono hsub)
  have h := wI.l0L g D y hA (by positivity) hr
    (by linarith : r ≤ 2 * r) (div_pos hk (by norm_num)) hcompact kq o9
  convert h using 1
  unfold fnw
  congr 1
  ring
theorem xIi (g : RiemannianMetric 3 M) (D : aO g)
    (centers : ℕ → M) (N : ℕ) {A r k : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hk : 0 < k)
    (hstep : ∀ n < N, g.edist (centers (n + 1)) (centers n) < ENNReal.ofReal r)
    (hcompact : ∀ n < N, Qi (closure (g.ball (centers (n + 1)) (2 * r))))
    (kq : ∀ n < N, ∀ z ∈ g.ball (centers (n + 1)) (2 * r),
      D.iQ z ≤ (A / (2 * r)) ^ 2)
    (z9 : ENNReal.ofReal (k * r ^ 3) ≤
      m7 g (g.ball (centers 0) r)) :
    ENNReal.ofReal (fnw A ^ N * k * r ^ 3) ≤
      m7 g (g.ball (centers N) r) := by
  induction N with
  | zero => simpa only [pow_zero, one_mul] using z9
  | succ N ih =>
      have aeP := ih (fun n hn => hstep n (Nat.lt_succ_of_lt hn))
        (fun n hn => hcompact n (Nat.lt_succ_of_lt hn))
        (fun n hn => kq n (Nat.lt_succ_of_lt hn))
      have hnext := xKG g D (centers N) (centers (N + 1)) hA hr
        (mul_pos (pow_pos (pM0 A).1 _) hk)
        (hstep N (Nat.lt_succ_self N)) (hcompact N (Nat.lt_succ_self N))
        (kq N (Nat.lt_succ_self N)) aeP
      simpa only [pow_succ', mul_assoc] using hnext
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.Proofs.je
variable {X : Type u} {Y : Type v} [Qb X] [Qb Y]
  [Qc (Qa ℝ (Fin 3)) X]
  [Qc (Qa ℝ (Fin 3)) Y]
  [Qe (𝓡 3) ∞ X] [Qe (𝓡 3) ∞ Y]
private theorem xKb
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (C : Qp (𝓡 3) (𝓡 3) X Y ∞)
    (jG : ∀ x ∈ C.source, ∀ v : Qd (𝓡 3) x,
      g.inner x v v ≤ 4 * h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x v))
    {y : Y} (hy : y ∈ C.target) (v : Qd (𝓡 3) y) :
    g.inner (C.symm y) (mfderiv (𝓡 3) (𝓡 3) C.symm y v)
      (mfderiv (𝓡 3) (𝓡 3) C.symm y v) ≤ 4 * h.inner y v v := by
  have he : C.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨C.mdifferentiableOn (by simp), C.symm.mdifferentiableOn (by simp)⟩
  have hd : (mfderiv (𝓡 3) (𝓡 3) C (C.symm y)).comp
      (mfderiv (𝓡 3) (𝓡 3) C.symm y) =
        ContinuousLinearMap.id ℝ (Qd (𝓡 3) y) := he.comp_symm_deriv hy
  have hv : mfderiv (𝓡 3) (𝓡 3) C (C.symm y)
      (mfderiv (𝓡 3) (𝓡 3) C.symm y v) = v := congrArg (fun A => A v) hd
  have hm := jG (C.symm y) (C.map_target hy)
    (mfderiv (𝓡 3) (𝓡 3) C.symm y v)
  rw [hv] at hm
  have hright : C.toPartialEquiv (C.symm.toPartialEquiv y) = y := C.right_inv hy
  exact hm.trans_eq (congrArg (fun q : Y => 4 * h.inner q v v) hright)
theorem l06 [RegularSpace X] [T2Space Y]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (C : Qp (𝓡 3) (𝓡 3) X Y ∞)
    (jG : ∀ x ∈ C.source, ∀ v : Qd (𝓡 3) x,
      g.inner x v v ≤ 4 * h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x v))
    (p : X) {r : ℝ} (hr : 0 < r)
    (hcompact : Qi (closure (g.ball p r)))
    (hsource : closure (g.ball p r) ⊆ C.source) :
    h.ball (C p) (r / 2) ⊆ C '' g.ball p r := by
  have hopen : IsOpen (g.ball p r) :=
    isOpen_Iio.preimage ((M36.cnk g).comp
      (continuous_const.prodMk continuous_id))
  have hCs := C.toOpenPartialHomeomorph.isOpen_image_of_subset_source hopen
    (subset_closure.trans hsource)
  have hclosure := C.toOpenPartialHomeomorph.eTH hcompact hsource
  have afW := C.toOpenPartialHomeomorph.iqR
    hopen hcompact hsource
  change IsOpen (C '' g.ball p r) at hCs
  change C '' closure (g.ball p r) = closure (C '' g.ball p r) at hclosure
  change C '' frontier (g.ball p r) = frontier (C '' g.ball p r) at afW
  have hp : p ∈ g.ball p r := by
    change g.edist p p < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have htarget : closure (C '' g.ball p r) ⊆ C.target := by
    rw [← hclosure]
    rintro _ ⟨x, hx, rfl⟩
    exact C.map_source (hsource hx)
  let k := aEY g (1 / 4) (by norm_num)
  apply h.fUQ k C.symm hCs (mem_image_of_mem C hp)
  · intro y hy
    exact C.symm.contMDiffOn.contMDiffAt (C.open_target.mem_nhds (htarget hy))
  · intro y hy v
    have hm := xKb g h C jG (htarget hy) v
    change (aEY g (1 / 4) _).inner _ _ _ ≤ _
    rw [dpM]
    linarith
  · intro y hy
    rw [← afW] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have cTv := hsource (subset_closure hp)
    have c2x := hsource hx.1
    have dzY : C.symm.toPartialEquiv (C.toPartialEquiv p) = p := C.left_inv cTv
    have lVp : C.symm.toPartialEquiv (C.toPartialEquiv x) = x := C.left_inv c2x
    rw [dzY, lVp]
    have hnot : x ∉ g.ball p r := by simpa only [hopen.interior_eq] using hx.2
    have hdist : ENNReal.ofReal r ≤ g.edist p x := le_of_not_gt hnot
    change ENNReal.ofReal (r / 2) ≤ (aEY g (1 / 4) _).edist p x
    rw [iqQ]
    have aCV : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have jg : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, aCV]
    rw [jg]
    calc
      ENNReal.ofReal (r / 2) = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_right hdist _
theorem iwG
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (C : Qp (𝓡 3) (𝓡 3) X Y ∞)
    (j4 : ∀ x ∈ C.source, ∀ v : Qd (𝓡 3) x,
      h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x v) ≤ 4 * g.inner x v v)
    (p : X) {r : ℝ} (hsource : g.ball p r ⊆ C.source) :
    C '' g.ball p r ⊆ h.ball (C p) (2 * r) := by
  apply g.ir7 h C C.open_source
    (C.contMDiffOn.of_le (by simp)) (by norm_num : (0 : ℝ) < 2) ?_ hsource le_rfl
  intro x hx v
  unfold RiemannianMetric.cV
  calc
    Real.sqrt _ ≤ Real.sqrt (4 * g.inner x v v) := Real.sqrt_le_sqrt (j4 x hx v)
    _ = 2 * Real.sqrt (g.inner x v v) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have aCV : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [aCV]
end PoincareMT.Proofs.je
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.je
open nD aaI aaI.Bootstrap
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xpB
    {U K : Set E} (hU : IsOpen U) (hK : Qi K) (hKU : K ⊆ U)
    {B0 : E → aaT 3} (hB0 : ContDiffOn ℝ ∞ B0 U)
    (hinv : ∀ x ∈ U, (B0 x).IsInvertible)
    {eta : ℝ} (jh : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (B : E → aaT 3) (x : E), x ∈ K →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j B x - iteratedFDeriv ℝ j B0 x‖ ≤ delta) →
      |bJf (aax B x) - bJf (aax B0 x)| < eta := by
  let J0 : E → Jet E (aaT 3) 2 := fun x =>
    ah6 2 (fun z : ℝ × E => B0 z.2) (0, x)
  have hJ0 : Qj J0 K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hB0.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)
  have hcompact : Qi (J0 '' K) := hK.image_of_continuousOn hJ0
  let F := bJf ∘ aEy 3
  have hF : ∀ J ∈ J0 '' K, ContinuousAt F J := by
    rintro J ⟨x, hx, rfl⟩
    have d7 : (aEy 3 (J0 x)).1.IsInvertible := by
      rw [aRi]
      exact hinv x (hKU hx)
    exact (ira d7).continuousAt.comp
      (aEy 3).continuous.continuousAt
  obtain ⟨delta, hdelta, lZ⟩ := Metric.mem_uniformity_dist.mp
    (hcompact.uniformContinuousAt_of_continuousAt F hF (Metric.dist_mem_uniformity jh))
  refine ⟨delta / 2, half_pos hdelta, ?_⟩
  intro B x hx nQ
  let J : Jet E (aaT 3) 2 :=
    ah6 2 (fun z : ℝ × E => B z.2) (0, x)
  have hdist : dist (J0 x) J < delta := by
    rw [dist_comm, dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hdelta)
    apply (pi_norm_le_iff_of_nonneg (half_pos hdelta).le).mpr
    intro j
    exact nQ j (by omega)
  have hout := lZ hdist (show J0 x ∈ J0 '' K from ⟨x, hx, rfl⟩)
  change dist (F (J0 x)) (F J) < eta at hout
  dsimp only [F, Function.comp_apply, J0, J] at hout
  rw [aRi, aRi, Real.dist_eq] at hout
  simpa only [abs_sub_comm] using hout
theorem lV6
    {U K : Set E} (hU : IsOpen U) (hK : Qi K) (hKU : K ⊆ U)
    {B0 : E → aaT 3} (hB0 : ContDiffOn ℝ ∞ B0 U)
    (hinv : ∀ x ∈ U, (B0 x).IsInvertible)
    {B : ℕ → E → aaT 3}
    (nQ : ∀ j ≤ 2, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (B k))
      (iteratedFDeriv ℝ j B0) atTop K)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      |bJf (aax (B k) x) - bJf (aax B0 x)| < eta := by
  obtain ⟨delta, hdelta, hbound⟩ :=
    xpB hU hK hKU hB0 hinv jh
  have htail : ∀ᶠ k in atTop, ∀ j : Fin 3, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ (j : ℕ) (B k) x - iteratedFDeriv ℝ (j : ℕ) B0 x‖ ≤ delta := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (nQ j (by omega))) delta hdelta]
      with k hk x hx
    have hh := hk x hx
    rw [dist_comm, dist_eq_norm] at hh
    exact hh.le
  filter_upwards [htail] with k hk x hx
  exact hbound (B k) x hx (fun j hj => hk ⟨j, by omega⟩ x hx)
end PoincareMT.je
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.je
theorem pGg
    {n : ℕ} {ι : Type*} {P : ι → Type*} {M : Type*}
    [∀ i, Qb (P i)] [Qb M]
    [∀ i, Qc (Qa ℝ (Fin n)) (P i)]
    [Qc (Qa ℝ (Fin n)) M]
    [∀ i, Qe (𝓡 n) ∞ (P i)] [Qe (𝓡 n) ∞ M]
    (tau : ι → ℝ) (F : ∀ i, bY n (P i) (Icc (-tau i) 0))
    (q : ∀ i, P i → M)
    (hq : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (U : Opens M) (s : Finset ι)
    (hcover : ∀ y ∈ U, ∃ i ∈ s, ∃ x, q i x = y)
    {delta : ℝ} (hdelta : ∀ i ∈ s, delta < tau i)
    (G : bY n U (Icc (-delta) 0))
    (yA : ∀ t ∈ Icc (-delta) 0, ∀ i, t ∈ Icc (-tau i) 0 →
      ∀ (x : P i) (hx : q i x ∈ U) (a b : Qd (𝓡 n) x),
        ((F i).metric t).inner x a b = (G.metric t).inner ⟨q i x, hx⟩
          (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x b))
    (yZ : ∀ i t, t ∈ Icc (-tau i) 0 → ∀ x,
      ((F i).connection t).aaO x) :
    ∀ t ∈ Icc (-delta) 0, ∀ y, (G.connection t).aaO y := by
  intro t ht y
  obtain ⟨i, hi, x, hxy⟩ := hcover y.val y.property
  have hti : t ∈ Icc (-tau i) 0 :=
    ⟨(neg_le_neg (hdelta i hi).le).trans ht.1, ht.2⟩
  have hx : q i x ∈ U := hxy.symm ▸ y.property
  let W := bT3 (q i) (hq i) U
  let H := (F i).cAk W
  let z : W := ⟨x, hx⟩
  have hsource : (H.connection t).aaO z := by
    apply ((H.connection t).bOd
      ((F i).connection t) (f := (Subtype.val : W → P i)) isOpen_univ
      contMDiff_subtype_val.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ z)).mpr
    exact yZ i t hti x
  have d7 : ∀ w ∈ (univ : Set W), ∀ a b : Qd (𝓡 n) w,
      (H.metric t).inner w a b = (G.metric t).inner
        (bm8 (q i) (hq i) U w)
        (mfderiv (𝓡 n) (𝓡 n) (bm8 (q i) (hq i) U) w a)
        (mfderiv (𝓡 n) (𝓡 n) (bm8 (q i) (hq i) U) w b) := by
    intro w _ a b
    change ((F i).metric t).inner w.val
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : W → P i) w a)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : W → P i) w b) = _
    rw [Poincare.Geometry.Manifold.ahV.bVA,
      Poincare.Geometry.Manifold.ahV.bVA,
      lWy]
    exact yA t ht i hti w.val w.property a b
  have htarget := ((H.connection t).bOd
    (G.connection t) (f := bm8 (q i) (hq i) U)
    (U := univ) isOpen_univ
    (fXf (q i) (hq i) U).contMDiff.contMDiffOn
    d7 (x := z) (mem_univ z)).mp hsource
  have hz : bm8 (q i) (hq i) U z = y := Subtype.ext hxy
  exact hz ▸ htarget
theorem pF5
    {n : ℕ} {ι : Type*} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (U : ι → Opens M) (delta : ι → ℝ) (hdelta : ∀ i, 0 < delta i)
    (G : ∀ i, bY n (U i) (Icc (-delta i) 0))
    (d7 : ∀ i (y : U i) (v w : Qd (𝓡 n) y),
      ((G i).metric 0).inner y v w = g.inner y.val v w)
    (yZ : ∀ i t, t ∈ Icc (-delta i) 0 → ∀ y,
      ((G i).connection t).aaO y)
    (hcover : ∀ y, ∃ i, y ∈ U i) :
    ∀ y, D.aaO y := by
  intro y
  obtain ⟨i, hi⟩ := hcover y
  let z : U i := ⟨y, hi⟩
  have hzero : (0 : ℝ) ∈ Icc (-delta i) 0 := ⟨by linarith [hdelta i], le_rfl⟩
  have hm : ∀ z ∈ (univ : Set (U i)), ∀ v w : Qd (𝓡 n) z,
      ((G i).metric 0).inner z v w = g.inner z.val
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U i → M) z v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U i → M) z w) := by
    intro z _ v w
    simpa only [Poincare.Geometry.Manifold.ahV.bVA]
      using d7 i z v w
  exact (((G i).connection 0).bOd
    D (f := (Subtype.val : U i → M)) (U := univ) isOpen_univ
    contMDiff_subtype_val.contMDiffOn hm (x := z) (mem_univ z)).mp
      (yZ i 0 hzero z)
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xso (P : kD.{u})
    {τ R H ρ : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (H * s ^ 2) * Real.exp (max 1 (H * s ^ 2)) ≤ 3) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : Type u} [Qb M] [Qc E M]
      [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∀ (F : bY 3 M (Icc (-τ) 0)) (C : bm7 (F.metric 0) R),
      (∀ t ∈ Icc (-τ) 0, ∀ y ∈ C.chart '' Metric.ball 0 R,
        (F.connection t).iQ y ≤ H) →
      ∀ t ∈ Icc (-(τ / 2)) 0, ∀ x ∈ Metric.ball 0 (3 * ρ / 2),
        (F.connection t).aah j (C.chart x) ≤ D := by
  let a := eci H τ
  let r := fmU a ρ
  have ha : 0 < a := gHv H τ
  have hr : 0 < r := lWK ha hρ
  obtain ⟨D, hD, axL⟩ := P.bfE 3 j H (H * τ) r
    hH (mul_pos hH hτ) hr
  refine ⟨D / (τ / 2) ^ ((j : ℝ) / 2), by positivity, ?_⟩
  intro M _ _ _ _ _ F C kq t ht x hx
  have hcompact := lWL (F.metric (-τ)) C.chart C.source
    hρ hρR ha
    (fun z hz v => (C.gHB hτ hH.le F hρR cQ kq
      ⟨le_rfl, by linarith⟩ hz v).1) hx
  have hmap : (fun s : ℝ => s + -τ) '' Icc 0 τ ⊆ Icc (-τ) 0 := by
    rintro _ ⟨s, hs, rfl⟩
    constructor <;> linarith [hs.1, hs.2]
  have hnontrivial : (Icc (0 : ℝ) τ).Nontrivial :=
    ⟨0, ⟨le_rfl, hτ.le⟩, τ, ⟨hτ.le, le_rfl⟩, hτ.ne⟩
  let G := F.translate (-τ) hmap ordConnected_Icc hnontrivial
  have htime : τ ≤ (H * τ) / H := by rw [mul_div_cancel_left₀ τ hH.ne']
  have hG0 : G.metric 0 = F.metric (-τ) := by
    change F.metric (0 + -τ) = F.metric (-τ)
    rw [zero_add]
  have hGc : Qi (closure ((G.metric 0).ball (C.chart x) r)) := by
    rw [hG0]
    exact hcompact.1
  have epe : ∀ s ∈ Icc 0 τ, ∀ y ∈ (G.metric 0).ball (C.chart x) r,
      (G.connection s).iQ y ≤ H := by
    intro s hs y hy
    rw [hG0] at hy
    exact kq (s + -τ) (hmap ⟨s, hs, rfl⟩) y (hcompact.2 hy)
  have bS1 : C.chart x ∈ (G.metric 0).ball (C.chart x) (r / 2) := by
    change (G.metric 0).edist (C.chart x) (C.chart x) < ENNReal.ofReal (r / 2)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hs : t + τ ∈ Ioc 0 τ := by constructor <;> linarith [ht.1, ht.2]
  have hb := axL M τ hτ htime G (C.chart x) hGc epe (t + τ) hs _ bS1
  change (F.connection (t + τ + -τ)).aah j (C.chart x) ≤ _ at hb
  rw [add_neg_cancel_right] at hb
  apply hb.trans (div_le_div_of_nonneg_left hD.le (by positivity) ?_)
  exact Real.rpow_le_rpow (by positivity) (by linarith [ht.1]) (by positivity)
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
variable {M : Type u} {N : Type v} [Qb M] [Qb N]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qc (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N] [T3Space M]
theorem xs0
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Qp (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    (d7 : ∀ x (v w : Qd (𝓡 3) x),
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (p : M) {R : ℝ} (hR : 0 < R)
    (hcover : h.ball (e p) (6 * R) ⊆ e.target)
    {x y : M} (hx : x ∈ g.ball p (2 * R)) (hy : y ∈ g.ball p (2 * R)) :
    g.edist x y = h.edist (e x) (e y) := by
  have yI := gHC g h e hsource d7
  apply le_antisymm _ (yI x y)
  by_contra hnot
  have hxy : h.edist (e x) (e y) < g.edist x y := lt_of_not_ge hnot
  obtain ⟨r, hr, hxr, hry⟩ := ENNReal.lt_iff_exists_real_btwn.mp hxy
  have hxp : g.edist x p < ENNReal.ofReal (2 * R) := by
    have hx' : g.edist p x < ENNReal.ofReal (2 * R) := hx
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hx'
  have aCV : g.edist x y < ENNReal.ofReal (4 * R) := by
    calc
      _ ≤ g.edist x p + g.edist p y := M36.cuN g x p y
      _ < ENNReal.ofReal (2 * R) + ENNReal.ofReal (2 * R) :=
        ENNReal.add_lt_add hxp hy
      _ = ENNReal.ofReal (4 * R) := by
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * R) (by positivity)]
        congr 1
        ring
  have hr4 : r < 4 * R :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * R)).mp (hry.trans aCV)
  have cQ : h.ball (e x) r ⊆ e.target := by
    intro z hz
    apply hcover
    calc
      h.edist (e p) z ≤ h.edist (e p) (e x) + h.edist (e x) z :=
        M36.cuN h _ _ _
      _ < ENNReal.ofReal (2 * R) + ENNReal.ofReal r :=
        ENNReal.add_lt_add ((yI p x).trans_lt hx) hz
      _ = ENNReal.ofReal (2 * R + r) :=
        (ENNReal.ofReal_add (by positivity) hr).symm
      _ ≤ ENNReal.ofReal (6 * R) := ENNReal.ofReal_le_ofReal (by linarith)
  have himage := lWS g h e hsource d7 x r cQ
  have caD : e y ∈ e '' g.ball x r := himage.symm ▸ hxr
  obtain ⟨z, hz, hzy⟩ := caD
  have he := e.toOpenPartialHomeomorph.isOpenEmbedding hsource
  have eaB : z = y := he.injective hzy
  subst z
  exact (not_lt_of_ge hz.le) hry
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qf M] [Qg M]
  [T3Space M] [SecondCountableTopology M] [Qc E M] [Qe (𝓡 3) ∞ M]
theorem xtj
    (g : RiemannianMetric 3 M) (D : aO g) (p0 : M)
    {A R rho K : ℝ} (hA : 0 < A) (jD : 0 < rho) (atx : rho / 4 < R)
    (hK : 0 ≤ K) (hcompact : IsCompact (closure (g.ball p0 (5 * A))))
    (kq : ∀ x ∈ g.ball p0 (5 * A), D.iQ x ≤ K)
    (abp : ∀ p ∈ g.ball p0 A,
      ∃ C : bm7 g R, C.centre = p) :
    let d := min (A / 2) (rho / 4)
    ∃ S : Finset M, p0 ∈ S ∧ (↑S : Set M) ⊆ g.ball p0 A ∧
      S.card ≤ ⌈RiemannianMetric.akE 3 K (3 * A) /
        RiemannianMetric.akE 3 K (d / 2)⌉₊ + 1 ∧
      ∃ chart : S → bm7 g R,
        (∀ p, (chart p).centre = p.val) ∧
        (∀ p, IsCompact ((chart p).chart '' Metric.closedBall (0 : E) (rho / 4))) ∧
        g.ball p0 A ⊆ ⋃ p : S, (chart p).chart '' Metric.closedBall (0 : E) (rho / 4) := by
  classical
  let d := min (A / 2) (rho / 4)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdA : d ≤ A := (min_le_left _ _).trans (by linarith only [hA])
  have feM : d ≤ rho / 4 := min_le_right _ _
  have m5 : ∀ x ∈ g.ball p0 (5 * A), ∀ v : TangentSpace (𝓡 3) x,
      -(((3 : ℝ) - 1) * K) * g.inner x v v ≤ D.e4 x v v := by
    intro x hx v
    have b1Q (a b : TangentSpace (𝓡 3) x) :
        |D.oH x a b| ≤ K :=
      (D.dMz x a b).trans (kq x hx)
    simpa only [Nat.cast_ofNat, neg_mul] using
      D.eHL x K b1Q v
  obtain ⟨S0, hS0, hcard, _hseparated, hcover⟩ :=
    g.gkV p0 (by norm_num) hA hd hdA hK hcompact D m5
  let S := insert p0 S0
  have hp0 : p0 ∈ g.ball p0 A := by
    change g.edist p0 p0 < ENNReal.ofReal A
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hA
  have hS : (↑S : Set M) ⊆ g.ball p0 A := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hp0
    · exact hS0 hp
  choose chart bS1 using fun p : S => abp p.val (hS p.property)
  refine ⟨S, Finset.mem_insert_self _ _, hS,
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1), chart, bS1, ?_, ?_⟩
  · intro p
    apply (isCompact_closedBall (0 : E) (rho / 4)).image_of_continuousOn
    apply (chart p).chart.contMDiffOn.continuousOn.mono
    rw [(chart p).source]
    exact Metric.closedBall_subset_ball atx
  · intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hcover hy)
    let q : S := ⟨p, Finset.mem_insert_of_mem hp⟩
    have htarget : y ∈ (chart q).chart.target := by
      rw [(chart q).target, bS1 q]
      exact hyp.trans_le (ENNReal.ofReal_le_ofReal (feM.trans atx.le))
    have hsource : (chart q).chart.symm y ∈ Metric.ball (0 : E) R :=
      (chart q).source ▸ (chart q).chart.map_target htarget
    have yQ : (chart q).chart ((chart q).chart.symm y) = y :=
      (chart q).chart.right_inv htarget
    have ads := (chart q).distance ((chart q).chart.symm y) hsource
    rw [yQ, bS1 q] at ads
    have hnorm : ‖(chart q).chart.symm y‖ < d := by
      apply (ENNReal.ofReal_lt_ofReal_iff hd).mp
      rw [← ads]
      exact hyp
    refine mem_iUnion.mpr ⟨q, (chart q).chart.symm y, ?_, yQ⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm.le.trans feM
end PoincareMT.je
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S A : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
  (ach : Pairwise (fun i j => Disjoint (I i).b9.carrier (I j).b9.carrier))
  (hUn : ∀ i, (U : Set S.carrier) ∩ (I i).b9.carrier = (I i).aAn)
  (cW : frontier (U : Set S.carrier) ⊆ ⋃ i, (I i).b9.lK)
  {Ω : Set A.carrier} (L : ak4 A S Ω univ)
def dVm : Set A.carrier := L.inverse '' closure (U : Set S.carrier)
theorem pX5 : dVm U L ⊆ Ω := by
  rintro _ ⟨x, _, rfl⟩
  exact L.symm.mapsTo (mem_univ x)
theorem pX6 (hcompact : Qi (closure (U : Set S.carrier))) :
    Qi (dVm U L) :=
  hcompact.image (continuousOn_univ.mp L.yF.continuousOn)
theorem iAV : L.map '' dVm U L = closure (U : Set S.carrier) :=
  (L.symm.restrict (closure (U : Set S.carrier)) (subset_univ _)).symm.aoi
def foK :
    ak4 A (vY I R U hU hd hc) (dVm U L)
      (aRt I R U hU hd hc '' closure (U : Set S.carrier)) :=
  (L.symm.restrict (closure (U : Set S.carrier)) (subset_univ _)).symm.trans
    (iAO I R U hU hd hc ach hUn cW)
@[simp] theorem ygy (x : A.carrier) :
    (foK I R U hU hd hc ach hUn cW L).map x =
      aRt I R U hU hd hc (L.map x) := rfl
include R hU hd hc ach hUn cW in
theorem pX7 :
    interior (dVm U L) = L.inverse '' (U : Set S.carrier) := by
  have he := (L.symm.restrict (closure (U : Set S.carrier)) (subset_univ _)).image_interior
  change L.inverse '' interior (closure (U : Set S.carrier)) =
    interior (dVm U L) at he
  rw [pXY I R U hU hd hc ach hUn cW] at he
  exact he.symm
include R hU hd hc ach hUn cW in
theorem ygz (hcompact : Qi (closure (U : Set S.carrier))) :
    frontier (dVm U L) = ⋃ i, L.inverse '' (I i).b9.lK := by
  have he := (L.symm.restrict (closure (U : Set S.carrier)) (subset_univ _)).image_frontier
    isClosed_closure (pX6 U L hcompact).isClosed
  change L.inverse '' frontier (closure (U : Set S.carrier)) =
    frontier (dVm U L) at he
  rw [ygf I R U hU hd hc ach hUn cW, image_iUnion] at he
  exact he.symm
theorem ygA (i : ι) :
    (foK I R U hU hd hc ach hUn cW L).map ''
      (L.inverse '' (I i).b9.lK) =
        frontier (bQi I R U hU hd hc i).carrier := by
  rw [← image_comp]
  have he : (foK I R U hU hd hc ach hUn cW L).map ∘ L.inverse =
      aRt I R U hU hd hc := by
    funext x
    change aRt I R U hU hd hc (L.map (L.inverse x)) = _
    rw [L.z7 (mem_univ x)]
  rw [he, yf8 I R U hU hd hc ach hUn]
include hUn in
theorem ygB (i : ι) :
    ((I i).aAn : Set S.carrier) ⊆ L.map '' dVm U L := by
  rw [iAV]
  exact yf6 I U hUn i
include hUn in
theorem ygC (i : ι) :
    Disjoint ((I i).b9.region 0 (I i).b9.epsilon⁻¹)
      (L.map '' dVm U L) := by
  rw [iAV]
  exact yf7 I U hUn i
theorem ygD (i : ι) (x : S.carrier) (hx : x ∈ (I i).aAn) :
    blo I R U hU hd hc i ((R i).collapse x) =
      (foK I R U hU hd hc ach hUn cW L).map (L.inverse x) := by
  rw [ygy, L.z7 (mem_univ x)]
  exact (yf9 I R U hU hd hc ach hUn i x hx).symm
theorem ygE (hΩ : IsOpen Ω) (x : A.carrier)
    (hx : x ∈ dVm U L) (v w : Qd (𝓡 3) x) :
    (bUi I R U hU hd hc).inner
      ((foK I R U hU hd hc ach hUn cW L).map x)
      (mfderiv (𝓡 3) (𝓡 3)
        (foK I R U hU hd hc ach hUn cW L).map x v)
      (mfderiv (𝓡 3) (𝓡 3)
        (foK I R U hU hd hc ach hUn cW L).map x w) =
      g.inner (L.map x) (mfderiv (𝓡 3) (𝓡 3) L.map x v)
        (mfderiv (𝓡 3) (𝓡 3) L.map x w) := by
  have hxΩ := pX5 U L hx
  have hxC : L.map x ∈ closure (U : Set S.carrier) :=
    (iAV U L).subset (mem_image_of_mem _ hx)
  have hdL := ((L.agA x hxΩ).contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt (by simp)
  have hdr := (jYe I R U hU hd hc ach hUn (L.map x)
    (gJ5 I U cW hxC)).mdifferentiableAt (by simp)
  change (bUi I R U hU hd hc).inner (aRt I R U hU hd hc (L.map x))
    (mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc ∘ L.map) x v)
    (mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc ∘ L.map) x w) = _
  rw [mfderiv_comp_apply x hdr hdL v, mfderiv_comp_apply x hdr hdL w]
  exact l8J I R U hU hd hc ach hUn cW (L.map x) hxC _ _
end PoincareMT.alE.Terminal.Gluing
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B
theorem ye8 (hempty : I.bjz = ∅)
    (r : Ico I.akS.start T) (a : ℝ) (ha : a < I.rho⁻¹ ^ 2) :
    ∃ s : ℝ, r.1 ≤ s ∧ s < T ∧ ∀ t ∈ Ico s T, ∀ x : (F.slice r.1).carrier,
      a < ((I.akS.brr r).connection t).aF x := by
  obtain ⟨s, _, hsT, htail⟩ := B.pVZ hempty a ha
  refine ⟨max r.1 s, le_max_left _ _, max_lt r.2.2 hsT, ?_⟩
  intro t ht x
  rw [I.akS.jXY]
  exact htail t ⟨(le_max_right _ _).trans ht.1, ht.2⟩ _
theorem ye9 (hempty : I.bjz = ∅)
    (r : Ico I.akS.start T) (x : (F.slice r.1).carrier) :
    ∃ a : ℝ, I.rho⁻¹ ^ 2 < a ∧ ∃ s ∈ Ico r.1 T, ∀ t ∈ Ico s T,
      a < ((I.akS.brr r).connection t).aF x := by
  obtain ⟨a, ha, s, _, hsT, htail⟩ :=
    B.ybA hempty ((I.akS.identify r).symm x)
  refine ⟨a, ha, max r.1 s, ⟨le_max_left _ _, max_lt r.2.2 hsT⟩, ?_⟩
  intro t ht
  rw [I.akS.jXY]
  exact htail t ⟨(le_max_right _ _).trans ht.1, ht.2⟩
theorem pXy (hempty : I.bjz = ∅)
    (r : Ico I.akS.start T) :
    ∃ s : ℝ, r.1 < s ∧ s < T ∧ ∀ t ∈ Ico s T, ∀ x : (F.slice t).carrier,
      ajR F t x F.parameters.epsilon F.parameters.C := by
  obtain ⟨s, _, hsT, ae8⟩ := B.yex hempty
  obtain ⟨s', hss', l8i⟩ := exists_between (max_lt r.2.2 hsT)
  refine ⟨s', (le_max_left _ _).trans_lt hss', l8i, ?_⟩
  intro t ht x
  exact ae8 t ⟨((le_max_right _ _).trans hss'.le).trans ht.1, ht.2⟩ x
end PoincareMT.aGO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (C : l5.{u}) {B : ℝ≥0∞}
  (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
  (E : amG F.n5 F.aj5 F.parameters
    (ajG.slice F T C R) (ajG.metric F T C R) T)
  [Nonempty C.carrier] (hC : Qi (univ : Set C.carrier))
  (hRP : chd C) (hB : ENNReal.ofReal T < B)
  (aBT : B ≠ ⊤ → ∀ L s : ℝ, s < B.toReal →
    ∃ t ∈ Ioo (max T s) B.toReal, ∃ x : C.carrier,
      L < (R.connection t).iQ x)
  (hE : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ Ico E.kQ T, ∀ ht' : t ∈ Ico E.kQ T, ∀ x,
      (ajG.bAT F T C R I.azJ hab hJ hfree).transport
        ⟨s, hs⟩ ⟨t, ht⟩ (E.abr ⟨s, hs'⟩ x) = E.abr ⟨t, ht'⟩ x)
theorem yhI (t : Ico E.kQ T)
    (ht : (dFI I C R E).aRp ≤ t.1)
    (x : (ajG.slice F T C R E.kQ).carrier) (hx : x ∉ interior E.acu) :
    ajR
      (flow I C R (dFI I C R E) hC hRP hB aBT hE) t.1
      (E.abr t x) F.parameters.epsilon F.parameters.C := by
  let A := extension I C R (dFI I C R E) hC hRP hB aBT hE
  have htF : t.1 ∈ F.vO := I.azJ.symm.subset
    ⟨E.ayz.trans t.2.1, t.2.2⟩
  let e := ajG.bel F T C R t.1 t.2.2
  have hc := A.jXT t.1 htF (e.symm (E.abr t x))
    F.parameters.epsilon F.parameters.C (ygZ I C R E t ht x hx)
  have hid : A.identify t.1 htF (e.symm (E.abr t x)) = E.abr t x :=
    e.apply_symm_apply _
  exact hid ▸ hc
local instance aflT :
    Nonempty ((flow I C R (dFI I C R E) hC hRP hB aBT hE).slice T).carrier :=
  b2v I C R T I.a6V.le
theorem yhB
    (edp : ∀ i, Nonempty (bPS
      (flow I C R (dFI I C R E) hC hRP hB aBT hE) T
      (eV4 I C R (dFI I C R E) hC hRP hB aBT hE) i)) :
    ayj
      (flow I C R (dFI I C R E) hC hRP hB aBT hE) :=
  yhF I C R (dFI I C R E) hC hRP hB aBT hE
    edp (yhI I C R E hC hRP hB aBT hE)
end PoincareMT.alE.bpd
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
structure eWh {F : kW.{u}} {O : adG F}
    (D : bcN F O) (rho : ℝ) where
  cylinder : rJ F (F.slice D.time) D.time 1
    (Icc (-rho ^ 2) 0) ((F.metric D.time).ball D.center (2 * rho))
  based : ∀ h y, y ∈ (F.metric D.time).ball D.center (2 * rho) →
    HEq (cylinder.forward 0 h y) y
  curvature : ∀ s hs y, y ∈ (F.metric D.time).ball D.center (2 * rho) →
    (F.connection (D.time + s / 1)).iQ
      (cylinder.forward s hs y) ≤ rho⁻¹ ^ 2
def eWh.test {F : kW.{u}} {O : adG F}
    {D : bcN F O} {rho : ℝ} (C : eWh D rho)
    (jD : 0 < rho) (eds : rho ≤ F.parameters.epsilon) : bcN F O := by
  have hball : (F.metric D.time).ball D.center rho ⊆
      (F.metric D.time).ball D.center (2 * rho) := by
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  exact {
    time := D.time
    agF := D.agF
    vO := D.vO
    center := D.center
    gKh := D.gKh
    radius := rho
    radius_pos := jD
    euZ := eds
    cylinder := rH.gEO C.cylinder hball
    based := fun h y hy => C.based h y (hball hy)
    curvature := fun s hs y hy => C.curvature s hs y (hball hy)
  }
theorem eWh.l9t
    {F : kW.{u}} {O : adG F}
    {D : bcN F O} {rho : ℝ} (C : eWh D rho)
    {y : (F.slice D.time).carrier}
    (hy : y ∈ (F.metric D.time).ball D.center (2 * rho)) :
    (F.connection D.time).iQ y ≤ rho⁻¹ ^ 2 := by
  have hzero : (0 : ℝ) ∈ Icc (-rho ^ 2) 0 := ⟨by nlinarith [sq_nonneg rho], le_rfl⟩
  have h := C.curvature 0 hzero y hy
  have hp : (⟨D.time + 0 / 1, C.cylinder.forward 0 hzero y⟩ :
      (t : ℝ) × (F.slice t).carrier) = ⟨D.time, y⟩ :=
    Sigma.ext (by simp) (C.based hzero y hy)
  have hnorm := congrArg (fun p : (t : ℝ) × (F.slice t).carrier =>
    (F.connection p.1).iQ p.2) hp
  exact hnorm ▸ h
theorem eWh.ykk (P : aBn.{u})
    {K : agd} (p : afC K)
    {auO l0 V : ℝ} (U : bvJ.{u} 3 auO l0 V)
    {F : kW.{u}} {O : adG F}
    {D : bcN F O} {rho : ℝ} (C : eWh D rho)
    (jD : 0 < rho) (eds : rho ≤ F.parameters.epsilon)
    (cQ : D.radius ≤ rho)
    {H : ccb (C.test jD eds)}
    (source : eyo H auO l0 V) :
    ENNReal.ofReal (ecK * dFK p U * D.radius ^ 3) ≤
      m7 (F.metric D.time) ((F.metric D.time).ball D.center D.radius) := by
  have z9 := source.volume P p U
  have hcompact : Qi (closure ((F.metric D.time).ball D.center (2 * rho))) :=
    (F.aLV D.time D.vO).of_isClosed_subset isClosed_closure
      (subset_univ _)
  exact pNo (F.metric D.time) (F.connection D.time)
    D.center jD D.radius_pos cQ (l9u p U)
    hcompact (fun _ hy => C.l9t hy) z9
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem ylJ
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {C : l5.{u}} {origin scale c d : ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale (Icc c 0) U)
    (hU : IsOpen U) (hc : c ≤ 0) (_hdc : d < c)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (hd : (F.event (origin + c / scale) hT).kQ ≤ origin + d / scale)
    (hret : e.forward c ⟨le_rfl, hc⟩ '' U ⊆
      interior (F.event (origin + c / scale) hT).at5) :
    ∃ E : rJ F C origin scale (Icc d 0) U,
      ∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc d 0) x,
        E.forward s hs' x = e.forward s hs x := by
  classical
  let event := F.event (origin + c / scale) hT
  let abT := rH.dTQ event.abT
  let bridge := (rH.aWD e hU c ⟨le_rfl, hc⟩).trans abT.symm
  have bix : bridge.source = U := by
    change U ∩ (e.forward c ⟨le_rfl, hc⟩) ⁻¹' interior event.at5 = U
    exact inter_eq_left.mpr (fun x hx => hret (mem_image_of_mem _ hx))
  have lVQ (x : C.carrier) (hx : x ∈ U) :
      bridge x ∈ interior event.acu :=
    abT.map_target (hret (mem_image_of_mem _ hx))
  have lVR (x : C.carrier) (hx : x ∈ U) :
      event.abT.map (bridge x) = e.forward c ⟨le_rfl, hc⟩ x :=
    abT.right_inv (hret (mem_image_of_mem _ hx))
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    simpa only [add_comm] using
      add_lt_add_left ((div_lt_div_iff_of_pos_right e.iO).mpr hst) origin
  have b6V (s : ℝ) (hds : d ≤ s) (hsc : s < c) :
      origin + s / scale ∈ Ico event.kQ (origin + c / scale) :=
    ⟨hd.trans (lB.monotone hds), lB hsc⟩
  let chart (s : ℝ) (hs : s ∈ Icc d 0) :
      Qp (𝓡 3) (𝓡 3) C.carrier
        (F.slice (origin + s / scale)).carrier ∞ :=
    if hcs : c ≤ s then rH.aWD e hU s ⟨hcs, hs.2⟩
    else bridge.trans (event.abr
      ⟨origin + s / scale, b6V s hs.1 (lt_of_not_ge hcs)⟩).toPartialDiffeomorph
  have hsource (s : ℝ) (hs : s ∈ Icc d 0) : (chart s hs).source = U := by
    dsimp only [chart]
    split_ifs
    · rfl
    · change bridge.source ∩ bridge ⁻¹' (univ : Set (F.slice event.kQ).carrier) = U
      simp only [preimage_univ, inter_univ, bix]
  have hold (s : ℝ) (hs : s ∈ Icc d 0) (hcs : c ≤ s) (x : C.carrier) :
      chart s hs x = e.forward s ⟨hcs, hs.2⟩ x := by
    dsimp only [chart]
    rw [dif_pos hcs]
    rfl
  have hnew (s : ℝ) (hs : s ∈ Icc d 0) (hsc : s < c) (x : C.carrier) :
      chart s hs x = event.abr
        ⟨origin + s / scale, b6V s hs.1 hsc⟩ (bridge x) := by
    dsimp only [chart]
    rw [dif_neg (not_le_of_gt hsc)]
    rfl
  have fWV (s : ℝ) (hs : s ∈ Icc d 0) (hsc : s < c)
      (hS : origin + s / scale ∈ F.lG) : s = d := by
    apply le_antisymm _ hs.1
    by_contra hsd
    exact Set.disjoint_left.mp (rH.fk9 P F ab5 hT) hS
      ⟨hd.trans_lt (lB (lt_of_not_ge hsd)), lB hsc⟩
  have iuT (s : ℝ) (hcs : c < s)
      (hS : origin + s / scale ∈ F.lG)
      [Nonempty (F.slice (origin + s / scale)).carrier]
      (t : ℝ) (htc : t < c)
      (ht' : origin + t / scale ∈ Ico
        (F.event (origin + s / scale) hS).kQ (origin + s / scale)) : False :=
    Set.disjoint_left.mp (rH.fk9 P F ab5 hS) hT
      ⟨ht'.1.trans_lt (lB htc), lB hcs⟩
  have hprefix : Icc 0 (origin + c / scale) ⊆ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
  let E : rJ F C origin scale (Icc d 0) U := {
    iO := e.iO
    aJd := ordConnected_Icc
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hcs : c ≤ s
      · exact e.afN (mem_image_of_mem _ ⟨hcs, hs.2⟩)
      · have ht := b6V s hs.1 (lt_of_not_ge hcs)
        exact hprefix ⟨event.ayz.trans ht.1, ht.2.le⟩
    forward := fun s hs => chart s hs
    inverse := fun s hs => (chart s hs).symm
    aa6 := by
      intro s hs
      simpa only [hsource] using (chart s hs).contMDiffOn
    yF := by
      intro s hs
      have himage : chart s hs '' U = (chart s hs).target := by
        rw [← hsource s hs]
        exact (chart s hs).toPartialEquiv.image_source_eq_target
      rw [himage]
      exact (chart s hs).contMDiffOn_invFun
    tA := by
      intro s hs x hx
      exact (chart s hs).left_inv (hsource s hs ▸ hx)
    z7 := by
      intro s hs y hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (chart s hs).right_inv ((chart s hs).map_source (hsource s hs ▸ hx))
    aNd := by
      intro a b hab hJ hfree s hs t ht hs' ht' x hx
      by_cases hcs : c ≤ s
      · by_cases hct : c ≤ t
        · rw [hold s hs hcs x, hold t ht hct x]
          exact e.aNd a b hab hJ hfree
            s ⟨hcs, hs.2⟩ t ⟨hct, ht.2⟩ hs' ht' x hx
        · exact (Set.disjoint_left.mp hfree hT
            ⟨ht'.1.trans_lt (lB (lt_of_not_ge hct)),
              (lB.monotone hcs).trans hs'.2⟩).elim
      · by_cases hct : c ≤ t
        · exact (Set.disjoint_left.mp hfree hT
            ⟨hs'.1.trans_lt (lB (lt_of_not_ge hcs)),
              (lB.monotone hct).trans ht'.2⟩).elim
        · rw [hnew s hs (lt_of_not_ge hcs) x, hnew t ht (lt_of_not_ge hct) x]
          exact F.cH5 _ hT a b hab hJ hfree
            _ _ hs' ht' (b6V s hs.1 (lt_of_not_ge hcs))
            (b6V t ht.1 (lt_of_not_ge hct)) (bridge x)
    bcA := by
      intro s hs hS _ aXo
      by_cases hcs : c ≤ s
      · rintro _ ⟨x, hx, rfl⟩
        rw [hold s hs hcs x]
        rcases eq_or_lt_of_le hcs with heq | hlt
        · subst s
          exact hret (mem_image_of_mem _ hx)
        · exact e.bcA s ⟨hcs, hs.2⟩ hS
            ⟨c, ⟨le_rfl, hc⟩, hlt⟩ (mem_image_of_mem _ hx)
      · have hsd := fWV s hs (lt_of_not_ge hcs) hS
        obtain ⟨t, ht, hts⟩ := aXo
        exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
    aVR := by
      intro s hs hS _ t ht ht' x hx
      have hts : t < s := lB.lt_iff_lt.mp ht'.2
      by_cases hcs : c ≤ s
      · rcases eq_or_lt_of_le hcs with heq | hlt
        · subst s
          rw [hnew t ht hts x, Diffeomorph.symm_apply_apply]
          exact lVQ x hx
        · by_cases hct : c ≤ t
          · rw [hold t ht hct x]
            exact e.aVR s ⟨hcs, hs.2⟩ hS
              t ⟨hct, ht.2⟩ ht' x hx
          · exact (iuT s hlt hS t (lt_of_not_ge hct) ht').elim
      · have hsd := fWV s hs (lt_of_not_ge hcs) hS
        exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
    aY5 := by
      intro s hs hS _ t ht ht' x hx
      have hts : t < s := lB.lt_iff_lt.mp ht'.2
      by_cases hcs : c ≤ s
      · rcases eq_or_lt_of_le hcs with heq | hlt
        · subst s
          rw [hnew t ht hts x, Diffeomorph.symm_apply_apply, hold c hs le_rfl x]
          exact lVR x hx
        · by_cases hct : c ≤ t
          · rw [hold t ht hct x, hold s hs hcs x]
            exact e.aY5 s ⟨hcs, hs.2⟩ hS
              t ⟨hct, ht.2⟩ ht' x hx
          · exact (iuT s hlt hS t (lt_of_not_ge hct) ht').elim
      · have hsd := fWV s hs (lt_of_not_ge hcs) hS
        exact (not_lt_of_ge ht.1 (hsd ▸ hts)).elim
  }
  exact ⟨E, fun s hs hs' x => hold s hs' hs.1 x⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff BigOperators Topology
universe u
namespace PoincareMT.M45
theorem yqP {t : ℝ} (ht : t < 1) (i : Fin 3) :
    0 < rH.cnn t i := by
  have h : 0 < (2 * (1 - t))⁻¹ := by positivity
  fin_cases i
  · exact h
  · exact h
  · norm_num [rH.cnn]
theorem mau {t : ℝ} (ht : t < 1)
    {r : ℕ} (q : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP t
      (chartAt (Qa ℝ (Fin 2)) q)
      (chartAt (Qa ℝ (Fin 2)) q q, s) T := by
  rw [rH.dEi ht]
  exact Finset.sum_nonneg fun a _ => mul_nonneg
    (Finset.prod_nonneg fun i _ => (yqP ht (a i)).le)
    (sq_nonneg _)
theorem p0Z {t : ℝ} (ht : t < 1)
    (B : abl) {m n : ℕ} (hmn : m ≤ n)
    (z : e8) :
    ah1 t B m z ≤ ah1 t B n z := by
  unfold ah1
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hmn 1))
  intro k _ _
  exact mau ht z.1 z.2 _
theorem iBy {eta epsilon : ℝ} (jh : 0 < eta) (hle : eta ≤ epsilon) :
    Set.Ioo (-epsilon⁻¹) epsilon⁻¹ ⊆ Set.Ioo (-eta⁻¹) eta⁻¹ := by
  have hi : epsilon⁻¹ ≤ eta⁻¹ := inv_anti₀ jh hle
  intro s hs
  exact ⟨lt_of_le_of_lt (neg_le_neg hi) hs.1, lt_of_lt_of_le hs.2 hi⟩
theorem yqQ {eta epsilon : ℝ} (jh : 0 < eta) (hle : eta ≤ epsilon)
    {J K : Set ℝ} (hKJ : K ⊆ J) (hK : ∀ t ∈ K, t < 1)
    {B : ℝ → abl} (hB : aiP eta J B) :
    aiP epsilon K B := by
  have hdom := iBy jh hle
  have hi : epsilon⁻¹ ≤ eta⁻¹ := inv_anti₀ jh hle
  have horder : ⌊epsilon⁻¹⌋₊ ≤ ⌊eta⁻¹⌋₊ := Nat.floor_mono hi
  refine ⟨?_, ?_⟩
  · intro t ht q a b
    exact (hB.1 t (hKJ ht) q a b).mono fun p hp => ⟨hp.1, hdom hp.2⟩
  · obtain ⟨bound, hbound, nQ⟩ := hB.2
    have aek : eta ^ 2 ≤ epsilon ^ 2 := (sq_le_sq₀ jh.le (jh.trans_le hle).le).mpr hle
    refine ⟨bound, hbound.trans_le aek, ?_⟩
    intro t ht z hz
    exact (p0Z (hK t ht) (B t) horder z).trans
      (nQ t (hKJ ht) z (hdom hz))
theorem yqR {epsilon beta : ℝ}
    (hepsilon : 0 < epsilon) (aam : 0 < beta) (fo3 : beta ≤ 1)
    (I : a1Y.{u} epsilon beta) (a1V : 1 ≤ I.aBI) :
    aiP epsilon (Set.Ioc (-1 : ℝ) 0)
      (I.chO I.aG7.coordinate) := by
  have he : 0 < beta * epsilon := mul_pos aam hepsilon
  have hle : beta * epsilon ≤ epsilon := by nlinarith
  have ht : Set.Ioc (-1 : ℝ) 0 ⊆ Set.Icc (-I.aBI) 0 := by
    intro t h
    exact ⟨by linarith [h.1], h.2⟩
  have hb := yqQ he hle ht (fun t h => h.2.trans_lt (by norm_num))
    I.fXS
  have heq (t : ℝ) (h : t ∈ Set.Ioc (-1 : ℝ) 0) :
      I.chO I.aG7.coordinate t =
        oP (I.aWE.metric t) I.aG7.coordinate := by
    simp only [a1Y.chO, if_pos (ht h).1]
  refine ⟨?_, ?_⟩
  · intro t h
    rw [heq t h]
    exact hb.1 t h
  · obtain ⟨bound, hbound, nQ⟩ := hb.2
    refine ⟨bound, hbound, ?_⟩
    intro t h z hz
    rw [heq t h]
    exact nQ t h z hz
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.adY
namespace PoincareMT.a1Y
open M36 M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem p0W {epsilon beta : ℝ}
    (I : a1Y.{u} epsilon beta)
    (hpos : 0 < beta * epsilon) (cQ : beta * epsilon < 1 / 2)
    (q : aZ) (i j : Fin 3) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × n6 =>
        vh (I.chO I.aG7.coordinate p.1)
          (chartAt (Qa ℝ (Fin 2)) q) p.2 i j)
      (Ioc (-I.cJZ) (0 : ℝ) ×ˢ
        ((chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
          Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹)) := by
  let N := I.c2T hpos cQ
  let A := aku N q 0
  let U := aL0 N 0
  have hU : IsOpen U := bjo N 0
  have hA : Ql (𝓡 3) (𝓡 3) ∞ A U :=
    fun x hx => (a9g N q 0 hx).contMDiffWithinAt
  have hAi (x : E) (hx : x ∈ U) : (mfderiv (𝓡 3) (𝓡 3) A x).IsInvertible :=
    chv N q 0 hx
  have hmem (x : E) (hx : x ∈ U) : A x ∈ I.aG7.carrier :=
    chI N q 0 hx
  have hIA : Ql (𝓡 3) (𝓡 3) ∞ (I.identify ∘ A) U :=
    I.dE6.comp hA (fun x hx => hmem x hx)
  have yqS (x : E) (hx : x ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) (I.identify ∘ A) x).IsInvertible := by
    rw [mfderiv_comp x
      ((I.dE6.contMDiffAt (I.aG7.rO.mem_nhds
        (hmem x hx))).mdifferentiableAt (by simp))
      ((hA.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact (I.maF (A x) (hmem x hx)).comp (hAi x hx)
  have hjoin (x : E) (hx : x ∈ U) :
      (I.cu9.metric (-I.aBI)).c7 (I.identify ∘ A) x =
        (I.aWE.metric (-I.aBI)).c7 A x := by
    ext v w
    change (I.cu9.metric (-I.aBI)).inner (I.identify (A x))
        (mfderiv (𝓡 3) (𝓡 3) (I.identify ∘ A) x v)
        (mfderiv (𝓡 3) (𝓡 3) (I.identify ∘ A) x w) = _
    rw [mfderiv_comp x
      ((I.dE6.contMDiffAt (I.aG7.rO.mem_nhds
        (hmem x hx))).mdifferentiableAt (by simp))
      ((hA.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact I.exb (A x) (hmem x hx) _ _
  have hs := yqT (neg_lt_neg I.lYE)
    (neg_lt_zero.mpr I.dqI) I.cu9 I.aWE
    hU hIA hA yqS hAi hjoin
  have hc : ContDiffOn ℝ ∞
      (fun p : ℝ × n6 => (p.1, aqK.symm p.2))
      (Ioc (-I.cJZ) (0 : ℝ) ×ˢ
        ((chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
          Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹)) :=
    contDiffOn_fst.prodMk
      (aqK.symm.contDiff.comp_contDiffOn contDiffOn_snd)
  have hmap : MapsTo
      (fun p : ℝ × n6 => (p.1, aqK.symm p.2))
      (Ioc (-I.cJZ) (0 : ℝ) ×ˢ
        ((chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
          Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹))
      (Ioc (-I.cJZ) (0 : ℝ) ×ˢ U) := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    change (aqK (aqK.symm p.2)).2 + 0 ∈
      Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹
    simpa only [ContinuousLinearEquiv.apply_symm_apply, add_zero] using hp.2.2
  have hcoef := (((hs.comp hc hmap).clm_apply
    (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ i))).clm_apply
      (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ j)))
  apply hcoef.congr
  intro p hp
  have hdom : aw9 q 0 (aqK.symm p.2) ∈
      univ ×ˢ Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹ := by
    refine ⟨mem_univ _, ?_⟩
    change (aqK (aqK.symm p.2)).2 + 0 ∈
      Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹
    simpa only [ContinuousLinearEquiv.apply_symm_apply, add_zero] using hp.2.2
  have jU := I.aG7.av5.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hdom)
  rw [← yqU]
  by_cases ht : p.1 < -I.aBI
  · have hpoint : I.aG7.coordinate
        (aw9 q 0 (aqK.symm p.2)) ∈
          I.aG7.carrier := by
      rw [← I.aG7.baW]
      exact mem_image_of_mem _ hdom
    have hid := (I.dE6.contMDiffAt
      (I.aG7.rO.mem_nhds hpoint)).comp _ jU
    have heq := iBv (I.cu9.metric p.1)
      (I.identify ∘ I.aG7.coordinate) q 0 (aqK.symm p.2) hid
    simp only [chO, Function.comp_apply, if_neg (not_le.mpr ht), if_pos ht]
    exact (congrArg (fun L => L (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) heq).symm
  · have heq := iBv (I.aWE.metric p.1)
      I.aG7.coordinate q 0 (aqK.symm p.2) jU
    simp only [chO, Function.comp_apply, if_pos (le_of_not_gt ht), if_neg ht]
    exact (congrArg (fun L => L (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) heq).symm
end PoincareMT.a1Y
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem yqb
    {M : Type*} [Qb M] [Qc E M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f : E → M} {a : E → E} {x : E}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (a x)) (ha : Qn ℝ ∞ a x) :
    g.c7 (f ∘ a) x =
      (g.c7 f (a x)).bilinearComp (fderiv ℝ a x) (fderiv ℝ a x) := by
  ext v w
  change g.inner (f (a x)) (mfderiv (𝓡 3) (𝓡 3) (f ∘ a) x v)
    (mfderiv (𝓡 3) (𝓡 3) (f ∘ a) x w) = _
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
    (ha.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl
theorem fof (r : ℝ) (B : abl)
    (q : aZ) (s : ℝ) :
    amj (fun z v w => r * B z v w) q s =
      fun p => r • amj B q s p := by
  funext p
  apply cg4
  intro i j
  change amj (fun z v w => r * B z v w) q s p
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
    r * amj B q s p
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
  simp only [amj, bMn,
    vh]
end M45
namespace a1Y
open M36 M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta)
theorem iBu
    (hpos : 0 < beta * epsilon) (cQ : beta * epsilon < 1 / 2)
    (z : e8) (t : ℝ) {p : E}
    (hp : p ∈ aL0 (I.c2T hpos cQ) z.2) :
    (I.aWE.metric t).c7 (I.dFN z) p =
      amj
        (oP (I.aWE.metric t) I.aG7.coordinate) z.1 z.2 p :=
  iBv _ _ _ _ _
    (I.aG7.av5.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp⟩))
theorem p0H (z : e8) (tau : ℝ) {p : E}
    (hp : p ∈ aL0 I.aNh.b9 (I.c3o z).2) :
    amj
      (fun y v w => I.aNh.b9.scale⁻¹ ^ 2 *
        oP
          (I.cu9.metric (-I.aBI + tau * I.aNh.b9.scale ^ 2))
          I.aNh.b9.cO y v w)
      (I.c3o z).1 (I.c3o z).2 p =
        I.aNh.b9.scale⁻¹ ^ 2 •
          (I.cu9.metric
            (-I.aBI + tau * I.aNh.b9.scale ^ 2)).c7
              (I.gKt z) p := by
  rw [PoincareMT.adY.fof]
  exact congrArg (fun L => I.aNh.b9.scale⁻¹ ^ 2 • L)
    (iBv
      (I.cu9.metric (-I.aBI + tau * I.aNh.b9.scale ^ 2))
      I.aNh.b9.cO (I.c3o z).1
      (I.c3o z).2 p
      (cSZ I.aNh.b9 ⟨mem_univ _, hp⟩)).symm
theorem yqc
    (hpos : 0 < beta * epsilon) (cQ : beta * epsilon < 1 / 2)
    (z : e8) {p : E}
    (hp : p ∈ aL0 (I.c2T hpos cQ) z.2) :
    (I.cu9.metric (-I.aBI)).c7
      (I.identify ∘ I.dFN z) p =
        (I.aWE.metric (-I.aBI)).c7
          (I.dFN z) p := by
  let N := I.c2T hpos cQ
  have hm : I.dFN z p ∈ I.aG7.carrier :=
    chI N z.1 z.2 hp
  exact rH.fUR _ _
    ((I.dE6.contMDiffAt (I.aG7.rO.mem_nhds hm)).mdifferentiableAt
      (by simp))
    ((a9g N z.1 z.2 hp).mdifferentiableAt (by simp))
    (Filter.EventuallyEq.refl _ _) (I.exb _ hm)
end a1Y
end PoincareMT
end
section
open scoped Manifold ContDiff BigOperators
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
def bf3 (z : e8) : e8 :=
  (z.1, -z.2)
noncomputable def cTQ : V ≃L[ℝ] V :=
  (ContinuousLinearEquiv.refl ℝ E₂).prodCongr (ContinuousLinearEquiv.neg ℝ)
def bGr : Fin 3 → ℝ := ![1, 1, -1]
@[simp] theorem jYP (p : V) :
    cTQ p = (p.1, -p.2) := rfl
@[simp] theorem jYQ (a : Fin 3) :
    bGr a ^ 2 = 1 := by
  fin_cases a <;> norm_num [bGr]
theorem yo0 (a : Fin 3) :
    cTQ (oK a) =
      bGr a • oK a := by
  fin_cases a <;> simp [oK, bGr]
noncomputable def fo0 (B : abl) :
    abl :=
  fun z v w => B (bf3 z) (v.1, -v.2) (w.1, -w.2)
theorem p0l (B : abl)
    (hB : ∀ z, IsBilinearMap ℝ (B z))
    (c : Qw aZ E₂) (p : V) (a b : Fin 3) :
    vh (fo0 B) c p a b =
      bGr a * bGr b *
        vh B c (cTQ p) a b := by
  have aFt (i : Fin 3) :
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK i).1,
        -(oK i).2) =
      bGr i •
        (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK i).1,
          (oK i).2) := by
    fin_cases i <;> simp [oK, bGr]
  unfold vh fo0
  dsimp only [bf3, jYP]
  rw [aFt, aFt]
  rw [(hB _).smul_left, (hB _).smul_right]
  simp only [smul_eq_mul]
  ring
theorem yo1 (t : ℝ) (theta : aZ) (p : V)
    (a b : Fin 3) :
    ab6 t (chartAt E₂ theta) p a b =
      bGr a * bGr b *
        ab6 t (chartAt E₂ theta) (cTQ p) a b := by
  simp only [lMh, jYP,
    bv8]
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal, bGr]
theorem yo2 {t : ℝ} (ht : t < 1)
    (theta : aZ) (p : V) (a b c : Fin 3) :
    akc t (chartAt E₂ theta) p a b c =
      bGr a * bGr b * bGr c *
        akc t (chartAt E₂ theta)
          (cTQ p) a b c := by
  simp only [pqD ht, fUM,
    jYP]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [bGr, c2B,
      ebi, byM, oK]
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
open PoincareMT.adY
namespace PoincareMT.bm4
open M45
variable {atlas : a4w} {g₀ : k5}
  {F : anL g₀} {t epsilon C : ℝ} {x : cZ}
theorem jYS (N : bm4 atlas F t epsilon C x) :
    N.vQ ≠ univ := by
  intro h
  have hx : N.j9.center ∈ N.vQ := h.symm ▸ mem_univ _
  rw [N.dD9] at hx
  exact hx.2 (N.j9.tod9.abQ
    N.j9.tod9.aay)
theorem ypG
    (N : bm4 atlas F t epsilon C x) :
    frontier N.vQ ⊆ closure
      (N.j9.tod9.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ∨
    frontier N.vQ ⊆ closure
      (N.j9.tod9.region (epsilon⁻¹ / 2) epsilon⁻¹) := by
  let B := N.tZ.tod9
  let E := N.j9.tod9
  let H := E.cO '' (univ ×ˢ Icc (-epsilon⁻¹ / 2) (epsilon⁻¹ / 2))
  have hK := N.b6I.isClosed
  have hB : frontier N.vQ = B.lK := N.aa4
  have hH : Qi H := ypW E
  have hHE : H ⊆ E.carrier := ypX E
  have hBH : Disjoint B.lK H := by
    apply Set.disjoint_left.mpr
    intro y hyB hyH
    have hyK : y ∈ N.vQ :=
      hK.closure_eq ▸ frontier_subset_closure (hB.symm ▸ hyB)
    rw [N.dD9] at hyK
    exact hyK.2 (hHE hyH)
  obtain ⟨delta, hdelta, dUK, kO⟩ := ypY B hH.isClosed hBH
  have kH := p0y B hK ⟨x, N.eu0⟩ N.jYS hB
  obtain ⟨V, aNL, p0z, hVK, hBV⟩ :
      ∃ V : Set cZ, IsPreconnected V ∧
        V ⊆ B.region (-delta) delta ∧ V ⊆ N.vQᶜ ∧
        B.lK ⊆ closure V := by
    rcases kH with kH | kH
    · refine ⟨B.region 0 delta, ?_, ?_, ?_, ?_⟩
      · exact (jYU B (by linarith [B.epsilon_pos, inv_pos.mpr B.epsilon_pos])
          hdelta dUK).isPreconnected
      · intro y hy
        exact ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩
      · intro y hy
        exact kH.2 ⟨hy.1, hy.2.1, lt_of_lt_of_le hy.2.2 dUK⟩
      · exact p0x B
          (by linarith [inv_pos.mpr B.epsilon_pos]) hdelta dUK le_rfl hdelta.le
    · refine ⟨B.region (-delta) 0, ?_, ?_, ?_, ?_⟩
      · exact (jYU B (by linarith) (neg_lt_zero.mpr hdelta)
          (inv_pos.mpr B.epsilon_pos).le).isPreconnected
      · intro y hy
        exact ⟨hy.1, hy.2.1, by linarith [hy.2.2]⟩
      · intro y hy
        exact kH.1 ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩
      · exact p0x B (by linarith) (neg_lt_zero.mpr hdelta)
          (inv_pos.mpr B.epsilon_pos).le (neg_nonpos.mpr hdelta.le) le_rfl
  have hVE : V ⊆ E.carrier := by
    intro y hy
    by_contra h
    apply hVK hy
    rw [N.dD9]
    exact ⟨N.aEz (p0z hy).1, h⟩
  have hcover : V ⊆ E.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) ∪
      E.region (epsilon⁻¹ / 2) epsilon⁻¹ := by
    intro y hy
    exact ypZ E (hVE hy) (kO (p0z hy))
  have hdisjoint : Disjoint (E.region (-epsilon⁻¹) (-epsilon⁻¹ / 2))
      (E.region (epsilon⁻¹ / 2) epsilon⁻¹) := by
    apply Set.disjoint_left.mpr
    intro y hy h'y
    have hpos := inv_pos.mpr N.epsilon_pos
    linarith [hy.2.2, h'y.2.1]
  rcases aNL.subset_or_subset (M36.bXK E _ _)
    (M36.bXK E _ _) hdisjoint hcover with hleft | hright
  · exact Or.inl (hB ▸ hBV.trans (closure_mono hleft))
  · exact Or.inr (hB ▸ hBV.trans (closure_mono hright))
end PoincareMT.bm4
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
section Scaling
variable {X : Type u} [Qb X] [Qc E₃ X]
  [Qe (𝓡 3) ∞ X] {g : RiemannianMetric 3 X}
theorem lUk (D : aO g)
    {c : ℝ} (hc : 0 < c)
    (D' : aO (aHK g (fun _ => c) contMDiff_const (fun _ => hc)))
    (x : X) : D'.aF x = c⁻¹ * D.aF x := by
  let F : X → ℝ := fun _ => -Real.log c / 2
  have hF : Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := contMDiff_const
  have d7 : aHK g (fun _ => c) contMDiff_const (fun _ => hc) =
      aHK g (fun y => Real.exp (-2 * F y))
        (be1 hF) (fun _ => Real.exp_pos _) := by
    have he : (fun y => Real.exp (-2 * F y)) = fun _ => c := by
      funext y
      change Real.exp (-2 * (-Real.log c / 2)) = c
      rw [show -2 * (-Real.log c / 2) = Real.log c by ring, Real.exp_log hc]
    congr 1
    exact he.symm
  revert D'
  rw [d7]
  intro D'
  have he : Real.exp (2 * (-Real.log c / 2)) = c⁻¹ := by
    rw [show 2 * (-Real.log c / 2) = -Real.log c by ring, Real.exp_neg, Real.exp_log hc]
  have h := lT7 g D F hF D'
    (fun _ => 0) (fun _ => -Real.log c / 2) contDiff_const x contMDiffAt_const
    (Filter.Eventually.of_forall (fun _ => rfl))
  simpa only [deriv_const', deriv_const, he, zero_mul, mul_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] using h
end Scaling
variable {M : Type u} [Qb M]
  [Qc E₃ M] [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
noncomputable def eUE (g₀ : k5)
    (N : d9 g) (C q r : ℝ) :
    azR.{u} g₀ (apN g₀ N.epsilon) → ℝ :=
  dEN g₀ C q N.epsilon r ∘
    asw g₀ (apN g₀ N.epsilon)
theorem iuA (g₀ : k5)
    (N : d9 g) (C q : ℝ) {r : ℝ} (hr : 0 < r) :
    Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ (eUE g₀ N C q r) :=
  (jSh g₀ C q N.epsilon hr).contMDiff.comp
    (cbZ g₀ _)
theorem pCa (g₀ : k5)
    (N : d9 g) (C q : ℝ) {r : ℝ} (hr : 0 < r)
    (hrA : r ≤ g₀.s9.radius)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : blf g₀ N y < 2) :
    eUE g₀ N C q r =ᶠ[𝓝 y]
      fun z => aPf C q N.epsilon (blf g₀ N z) := by
  filter_upwards [(isOpen_lt (pB2 g₀ N)
    continuous_const).mem_nhds hy] with z hz
  exact pCb g₀ C q N.epsilon hr hrA hz.le
theorem pCc (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (C q eta r : ℝ) (aaY : 0 < N.connection.aF N.center)
    (jh : 0 < eta) (hr : 0 < r) :
    aHK (a0X g₀ N j8 C q eta r aaY jh hr)
      (fun _ => N.connection.aF N.center) contMDiff_const (fun _ => aaY) =
    aHK (cuY g₀ N j8 eta jh)
      (fun y => Real.exp (-2 * eUE g₀ N C q r y))
      (be1 (iuA g₀ N C q hr))
      (fun _ => Real.exp_pos _) := by
  have hinner :
      (aHK (a0X g₀ N j8 C q eta r aaY jh hr)
        (fun _ => N.connection.aF N.center) contMDiff_const
        (fun _ => aaY)).inner =
      (aHK (cuY g₀ N j8 eta jh)
        (fun y => Real.exp (-2 * eUE g₀ N C q r y))
        (be1 (iuA g₀ N C q hr))
        (fun _ => Real.exp_pos _)).inner := by
    funext y
    ext v w
    change N.connection.aF N.center *
      (a0X g₀ N j8 C q eta r aaY jh hr).inner y v w =
      Real.exp (-2 * eUE g₀ N C q r y) *
        (cuY g₀ N j8 eta jh).inner y v w
    rw [xgU]
    rw [eUE, Function.comp_apply,
      jSi]
    rfl
  generalize hleft : aHK (a0X g₀ N j8 C q eta r aaY jh hr)
    (fun _ => N.connection.aF N.center) contMDiff_const
    (fun _ => aaY) = A at hinner ⊢
  generalize hright : aHK (cuY g₀ N j8 eta jh)
    (fun y => Real.exp (-2 * eUE g₀ N C q r y))
    (be1 (iuA g₀ N C q hr))
    (fun _ => Real.exp_pos _) = B at hinner ⊢
  cases A
  cases B
  cases hinner
  rfl
theorem xgi (q : ℝ) (hq : 8 ≤ q) :
    ∃ C0 : ℝ, 100 * q < C0 ∧ ∀ C : ℝ, C0 ≤ C →
      ∃ delta : ℝ, 0 < delta ∧
      ∀ (g₀ : k5)
        {M : Type u} [Qb M] [Qc E₃ M] [Qe (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (N : d9 g),
        ∀ (j8 : aoH g₀ < N.epsilon⁻¹), N.epsilon ≤ delta →
        ∀ (r : ℝ) (aaY : 0 < N.connection.aF N.center)
          (jh : 0 < 1 - 6 * N.epsilon) (hr : 0 < r), r ≤ g₀.s9.radius →
        ∀ (D : aO
            (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr))
          (DJ : aO (cuY g₀ N j8 (1 - 6 * N.epsilon) jh))
          (y : azR.{u} g₀ (apN g₀ N.epsilon)),
          0 < blf g₀ N y → blf g₀ N y < 2 →
          N.connection.aF N.center / 2 ≤ D.aF y ∧
          N.connection.aF N.center * DJ.aF y ≤ D.aF y ∧
          D.agn y ≤
            N.connection.aF N.center * DJ.agn y ∧
          ((∀ a b : Qd (𝓡 3) y,
              aO.afl
                (cuY g₀ N j8 (1 - 6 * N.epsilon) jh) y a b →
              0 < DJ.oH y a b) →
            ∀ a b : Qd (𝓡 3) y,
              aO.afl
                (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr) y a b →
              0 < D.oH y a b) ∧
          (1 ≤ blf g₀ N y → ∀ a b : Qd (𝓡 3) y,
            aO.afl
              (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr) y a b →
            0 < D.oH y a b) := by
  obtain ⟨xg3, hdG, K, hK, apj⟩ := xgY
  obtain ⟨C0, hC0, habs⟩ := xgD K q hK hq
  refine ⟨C0, hC0, ?_⟩
  intro C hC
  obtain ⟨b0r, hdA, habs⟩ := habs C hC
  refine ⟨min xg3 b0r, lt_min hdG hdA, ?_⟩
  intro g₀ M _ _ _ g N j8 cQ r aaY jh hr hrA D DJ y hy0 hy2
  let lambda := N.connection.aF N.center
  let H := a0X g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr
  let J := cuY g₀ N j8 (1 - 6 * N.epsilon) jh
  let F := eUE g₀ N C q r
  have hF := iuA g₀ N C q hr
  let HN := aHK H (fun _ => lambda) contMDiff_const (fun _ => aaY)
  let HC := aHK J (fun z => Real.exp (-2 * F z))
    (be1 hF) (fun _ => Real.exp_pos _)
  have d7 : HN = HC :=
    pCc g₀ N j8 C q (1 - 6 * N.epsilon) r aaY jh hr
  have ad5 := apj g₀ N j8 (cQ.trans (min_le_left _ _)) jh DJ y hy0.le hy2
  obtain ⟨DN⟩ := c7v HN
  have hnormal : DJ.aF y ≤ DN.aF y ∧
      DN.agn y ≤ DJ.agn y ∧
      ((∀ a b : Qd (𝓡 3) y, aO.afl J y a b →
          0 < DJ.oH y a b) →
        ∀ a b : Qd (𝓡 3) y, aO.afl HN y a b →
          0 < DN.oH y a b) ∧
      (1 ≤ blf g₀ N y → ∀ a b : Qd (𝓡 3) y,
        aO.afl HN y a b → 0 < DN.oH y a b) := by
    revert DN
    rw [d7]
    intro DN
    apply habs J DJ F hF DN (blf g₀ N) y N.epsilon N.epsilon_pos
      (cQ.trans (min_le_right _ _)) hy0 hy2.le
      (lUf g₀ N hy2)
      (pCa g₀ N C q hr hrA hy2) ad5.gradient
    · intro a ha
      have hn : (cuY g₀ N j8
          (1 - 6 * N.epsilon) jh).cV y a = 1 := by
        rw [RiemannianMetric.cV, ha, Real.sqrt_one]
      simpa only [hn, mul_one] using ad5.k8 a a
    · exact ad5.laplacian
    · exact ad5.scalar
    · exact ad5.pB1
    · exact ad5.dqq
  have lLq := lUk D aaY DN y
  have ePv := jSc D aaY DN y
  have hR : lambda * DJ.aF y ≤ D.aF y := by
    have h := mul_le_mul_of_nonneg_left hnormal.1 aaY.le
    rw [lLq] at h
    simpa only [← mul_assoc, mul_inv_cancel₀ aaY.ne', one_mul] using h
  have lUl : D.agn y ≤ lambda * DJ.agn y := by
    have h := mul_le_mul_of_nonneg_left hnormal.2.1 aaY.le
    rw [ePv] at h
    simpa only [← mul_assoc, mul_inv_cancel₀ aaY.ne', one_mul] using h
  have pCd
      (mo : ∀ a b : Qd (𝓡 3) y,
        aO.afl HN y a b → 0 < DN.oH y a b)
      (a b : Qd (𝓡 3) y) (hab : aO.afl H y a b) :
      0 < D.oH y a b := by
    have yT : Real.sqrt lambda ≠ 0 := (Real.sqrt_pos.mpr aaY).ne'
    have hpair : aO.afl HN y
        ((Real.sqrt lambda)⁻¹ • a) ((Real.sqrt lambda)⁻¹ • b) := by
      rw [lUa H aaY]
      change aO.afl H y
        (Real.sqrt lambda • ((Real.sqrt lambda)⁻¹ • a))
        (Real.sqrt lambda • ((Real.sqrt lambda)⁻¹ • b))
      simpa only [smul_smul, mul_inv_cancel₀ yT, one_smul] using hab
    have hp := mo _ _ hpair
    rw [eu2 DN y a b (inv_ne_zero yT) (inv_ne_zero yT),
      lUb D aaY DN y hab] at hp
    have h := mul_pos aaY hp
    simpa only [← mul_assoc, mul_inv_cancel₀ aaY.ne', one_mul] using h
  refine ⟨?_, hR, lUl, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left ad5.scalar aaY.le).trans hR
    simpa only [div_eq_mul_inv, one_mul] using h
  · intro mo
    exact pCd (hnormal.2.2.1 mo)
  · intro hy1
    exact pCd (hnormal.2.2.2 hy1)
theorem lT2 (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (eta : ℝ) (jh : 0 < eta)
    (DJ : aO (cuY g₀ N j8 eta jh))
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : blf g₀ N y < 5 / 4) :
    DJ.aF y = (N.connection.aF N.center)⁻¹ *
        N.connection.aF (aHX g₀ N y) ∧
    DJ.agn y = (N.connection.aF N.center)⁻¹ *
        N.connection.agn (aHX g₀ N y) ∧
    ((∀ a b : Qd (𝓡 3) (aHX g₀ N y),
        aO.afl g (aHX g₀ N y) a b →
        0 < N.connection.oH (aHX g₀ N y) a b) →
      ∀ a b : Qd (𝓡 3) y,
        aO.afl
          (cuY g₀ N j8 eta jh) y a b →
        0 < DJ.oH y a b) := by
  let J := cuY g₀ N j8 eta jh
  let T := aHX g₀ N
  let U : Set (azR.{u} g₀ (apN g₀ N.epsilon)) :=
    {z | blf g₀ N z < 5 / 4}
  have hU : IsOpen U := isOpen_lt (pB2 g₀ N) continuous_const
  have hne : ∀ z ∈ U, asw g₀ (apN g₀ N.epsilon) z ≠ 0 := by
    intro z hz hzero
    change aGN g₀ (asw g₀ _ z) < 5 / 4 at hz
    rw [hzero, fWG] at hz
    linarith [g₀.s9.radius_pos]
  have hT : Ql (𝓡 3) (𝓡 3) ∞ T U := fun z hz =>
    (dUw g₀ N j8 (hne z hz)).contMDiffWithinAt
  have d7 : ∀ z ∈ U, ∀ a b : Qd (𝓡 3) z,
      J.inner z a b = (aZW N).inner (T z)
        (mfderiv (𝓡 3) (𝓡 3) T z a) (mfderiv (𝓡 3) (𝓡 3) T z b) := by
    intro z hz a b
    have aiL : chH g₀ N z = 1 := lUm (le_of_lt hz)
    change (cuY g₀ N j8 eta jh).inner z a b = _
    rw [lUi, aiL]
    simp only [sub_self, zero_mul, add_zero, one_mul]
    rfl
  let DN := cnj N
  have hR := av9 DJ DN hU hT d7 hy
  have hN := ddj DJ DN hU hT d7 hy
  refine ⟨hR.trans (lUk N.connection N.aiy DN _),
    hN.trans (jSc N.connection N.aiy DN _),
    ?_⟩
  intro mo a b hab
  have hpair : aO.afl (aZW N) (T y)
      (mfderiv (𝓡 3) (𝓡 3) T y a) (mfderiv (𝓡 3) (𝓡 3) T y b) := by
    unfold aO.afl at hab ⊢
    rw [← d7 y hy a a, ← d7 y hy b b, ← d7 y hy a b]
    exact hab
  let lambda := N.connection.aF N.center
  have aaY : 0 < lambda := N.aiy
  have aT8 := (lUa g aaY (T y)
    (mfderiv (𝓡 3) (𝓡 3) T y a) (mfderiv (𝓡 3) (𝓡 3) T y b)).mp hpair
  have hsec := lUb N.connection
    aaY DN (T y) aT8
  rw [eu2 DN (T y)
    (mfderiv (𝓡 3) (𝓡 3) T y a) (mfderiv (𝓡 3) (𝓡 3) T y b)
    (Real.sqrt_pos.mpr aaY).ne' (Real.sqrt_pos.mpr aaY).ne'] at hsec
  rw [cyk DJ DN hU hT d7 hy, hsec]
  exact mul_pos (inv_pos.mpr aaY) (mo _ _ aT8)
theorem pBO (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹) (C q eta r : ℝ)
    (aaY : 0 < N.connection.aF N.center) (jh : 0 < eta) (hr : 0 < r)
    (hq : 0 < q) (hrA : r ≤ g₀.s9.radius)
    (D : aO (a0X g₀ N j8 C q eta r aaY jh hr))
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : blf g₀ N y ≤ 0) :
    D.aF y = N.connection.aF (aHX g₀ N y) := by
  let lambda := N.connection.aF N.center
  let H := a0X g₀ N j8 C q eta r aaY jh hr
  let J := cuY g₀ N j8 eta jh
  let F := eUE g₀ N C q r
  have hF := iuA g₀ N C q hr
  let HN := aHK H (fun _ => lambda) contMDiff_const (fun _ => aaY)
  let HC := aHK J (fun z => Real.exp (-2 * F z))
    (be1 hF) (fun _ => Real.exp_pos _)
  have d7 : HN = HC :=
    pCc g₀ N j8 C q eta r aaY jh hr
  obtain ⟨DJ⟩ := c7v J
  obtain ⟨DN⟩ := c7v HN
  have hy2 : blf g₀ N y < 2 := by linarith only [hy]
  have hz : aPf C q N.epsilon (blf g₀ N y) = 0 :=
    lUn hq hy
  have hd : deriv (aPf C q N.epsilon) (blf g₀ N y) = 0 := by
    rw [gGR hq, hz, mul_zero]
  have hdd : deriv (deriv (aPf C q N.epsilon))
      (blf g₀ N y) = 0 := by
    rw [jR8 hq, hz, mul_zero]
  have hnormal : DN.aF y = DJ.aF y := by
    revert DN
    rw [d7]
    intro DN
    rw [lT7 J DJ F hF DN (blf g₀ N)
      (aPf C q N.epsilon) (gGS C q N.epsilon) y
      (lUf g₀ N hy2)
      (pCa g₀ N C q hr hrA hy2)]
    simp only [hz, hd, hdd, mul_zero, Real.exp_zero, zero_mul, add_zero,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_mul]
  have jg := lUk D aaY DN y
  have ad6 := (lT2 g₀ N j8 eta jh DJ
    (by linarith only [hy] : blf g₀ N y < 5 / 4)).1
  calc
    D.aF y = lambda * DN.aF y := by
      rw [jg]
      change _ = lambda * (lambda⁻¹ * _)
      rw [← mul_assoc, mul_inv_cancel₀ aaY.ne', one_mul]
    _ = lambda * DJ.aF y := congrArg (lambda * ·) hnormal
    _ = N.connection.aF (aHX g₀ N y) := by
      rw [ad6]
      change lambda * (lambda⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ aaY.ne', one_mul]
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem xVc
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {M B c : ℝ} (hc : 0 < c)
    (agz : ∀ n : ℕ, ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop,
      ∃ e : aJN S k A ((n : ℝ) * c) B 1,
        ∀ s hs x, x ∈ S.aj2 k A →
          (S.flow k).scalar (e.embedding.aaF s hs x) ≤ M * S.scale k) :
    ∀ t ∈ J, ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection t).iQ x ≤ M := by
  intro t ht x
  exact ((G.limit.flow.connection t).cq0
    (G.limit.flow.connection t).bRZ x
    (G.limit.au2 t ht x)).trans
      (pQp G hc agz t ht x)
end PoincareMT.M32
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def jWA
    (H : zX F T M) (g9 : kD.{u})
    (q : M) (p : ℝ × Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  if p.1 = T then H.exX g9 q p.2
  else (H.reference.flow.metric p.1).c7 (extChartAt (𝓡 3) q).symm p.2
theorem x1g
    (H : zX F T M) (g9 : kD.{u})
    {q : M} (hq : q ∈ H.reference.anV) :
    ∃ s r : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 < r ∧
      let c := extChartAt (𝓡 3) q
      Metric.closedBall (c q) r ⊆ c.target ∧
      c.symm '' Metric.closedBall (c q) r ⊆ H.reference.anV ∧
      ContDiffOn ℝ ∞ (H.jWA g9 q)
        (Ioc s T ×ˢ Metric.ball (c q) r) := by
  obtain ⟨s, r, hs, hsT, hr, htarget, hreg, hbound⟩ :=
    H.x1j g9 hq
  let c := extChartAt (𝓡 3) q
  let G := Poincare.Geometry.bY.ad8.asr H.reference.flow
    (show Ioo s T ⊆ Ico H.reference.kQ T from
      fun _ ht => ⟨(hs.trans ht.1).le, ht.2⟩)
    ordConnected_Ioo ⟨(2 * s + T) / 3, ⟨by linarith, by linarith⟩,
      (s + 2 * T) / 3, ⟨by linarith, by linarith⟩, by linarith⟩
  refine ⟨s, r, hs, hsT, hr, htarget, hreg, ?_⟩
  apply aho.x1n
    hsT Metric.isOpen_ball (convex_ball _ _) (f := fun p =>
      (H.reference.flow.metric p.1).c7 c.symm p.2)
  · exact (G.cux isOpen_Ioo (isOpen_extChartAt_target q)
      (contMDiffOn_extChartAt_symm q)).mono
      (fun _ hp => ⟨hp.1, htarget (Metric.ball_subset_closedBall hp.2)⟩)
  · intro m
    obtain ⟨B, _, hb⟩ := hbound m
    exact ⟨B, fun p hp => hb p.1 hp.1 p.2 (Metric.ball_subset_closedBall hp.2)⟩
  · intro x hx
    exact H.l42 g9 q
      (hreg ⟨x, Metric.ball_subset_closedBall hx, rfl⟩)
end PoincareMT.zX
end
end
