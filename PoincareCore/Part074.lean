/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PoincareCore.Part066
import PoincareCore.Part067
import PoincareCore.Part068
local notation:max "Qa" => TangentSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => MDifferentiableAt
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => LocallyCompactSpace
local notation:max "Ql" => ContMDiffAt
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => ConnectedSpace
local notation:max "Qp" => EuclideanHalfSpace
local notation:max "Qq" => MetricSpace
local notation:max "Qr" => MeasurableSet
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => IntervalIntegrable
local notation:max "Qu" => MeasurableSpace
local notation:max "Qv" => OpenPartialHomeomorph
local notation:max "Qw" => LipschitzOnWith
local notation:max "Qx" => InnerProductSpace
local notation:max "Qy" => IsCompact
local notation:max "Qz" => IsContinuousRiemannianBundle
local notation:max "Ja" => HasDerivWithinAt
local notation:max "Jb" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point}
private theorem lt4 {y z : G.Point}
    (p : zH G T 0 τ x y) (q : zH G T 0 τ x z)
    (h : y = z)
    (hunique : ∀ r : zH G T 0 τ x y,
      ajV r → Set.EqOn r.curve p.curve (Set.Icc 0 τ))
    (hq : ajV q) : Set.EqOn q.curve p.curve (Set.Icc 0 τ) := by
  cases h
  exact hunique q hq
theorem o0P {E : acB G T x}
    (H : alT G T τ x E) : Set.InjOn H.av4 H.carrier := by
  intro Z hZ W hW heq
  obtain ⟨p, d7R, _, bFW⟩ := H.c0L Z hZ
  obtain ⟨q, ih9, aKC, _⟩ := H.c0L W hW
  have hqp := lt4 p q heq bFW aKC
  have ajQ : Set.EqOn (fun t => E.gamma Z (Real.sqrt t))
      (fun t => E.gamma W (Real.sqrt t)) (Set.Icc 0 τ) := by
    intro t ht
    exact (d7R ht).symm.trans ((hqp ht).symm.trans (ih9 ht))
  apply lt5 E
    (H.awG Z hZ) (H.awG W hW) (Real.sqrt_pos.mpr H.ai5)
  simpa only [Real.sq_sqrt H.ai5.le] using ajQ
theorem ijr {E : acB G T x}
    (H : alT G T τ x E) : Set.InjOn H.ahe H.carrier := by
  intro Z hZ W hW heq
  apply o0P H hZ hW
  calc
    H.av4 Z = (H.ahe Z).val :=
      (H.bPn Z hZ).symm
    _ = (H.ahe W).val := congrArg Subtype.val heq
    _ = H.av4 W := H.bPn W hW
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
theorem ijJ {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) :
    ∃ b : Module.Basis (Fin n) ℝ (Qa (𝓡 n) p),
      ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0 := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qa (𝓡 n) p) = n := by
    change Module.finrank ℝ (Qb ℝ (Fin n)) = n
    simp
  let b := (g.orthonormalBasis p).reindex (finCongr hdim)
  exact ⟨b.toBasis, fun i j => b.inner_eq_ite i j⟩
theorem fh7 {n : ℕ} {X : Type u}
    [Qc X] {time : X → ℝ} {I : mO}
    (G : wN n X time I) (x : G.Point) :
    ∃ b : Module.Basis (Fin n) ℝ (G.Horizontal x),
      ∀ i j, G.e9.q8.inner x (b i) (b j) =
        if i = j then 1 else 0 := by
  let S := G.slices (G.e9.rW x)
  let q : S.Point := ⟨x, rfl⟩
  obtain ⟨b, hb⟩ := ijJ S.abN q
  refine ⟨b.map (S.aoE q).toLinearEquiv, ?_⟩
  intro i j
  change G.e9.q8.inner q.val
    (S.aoE q (b i)) (S.aoE q (b j)) = _
  rw [← S.ahN q]
  exact hb i j
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
  {H : alT G T τ x E}
theorem o1x
    (bcm : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (c1w : ∀ Z : G.Horizontal x, Z ∈ H.carrier →
      Module.Basis (Fin n) ℝ
        (Qa (𝓡 n) (H.ahe Z)))
    (horth : ∀ Z hZ i j,
      (G.slices (T - τ)).abN.inner (H.ahe Z)
        (c1w Z hZ i) (c1w Z hZ j) = if i = j then 1 else 0)
    (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) :
    eQ3 G bcm c1w Z hZ =
      o2k G bcm c1w Z hZ := by
  exact LinearMap.BilinForm.vKM
    bcm (c1w Z hZ)
    ((G.slices (T - τ)).abN.inner
      (H.ahe Z)).toBilinForm
    (horth Z hZ) (cIO G Z hZ).toLinearMap
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContMDiff ContDiff Bundle Topology intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
noncomputable def eQu
    (G : wN n X time I)
    (T : ℝ) (x : G.Point) (τ : ℝ)
    {E : acB G T x} (H : alT G T τ x E) : ℝ :=
  ∫ q in H.ahe '' H.carrier,
    Real.rpow τ (-(n : ℝ) / 2) *
      Real.exp (-aQx G T 0 τ x q.val)
    ∂m7 (G.slices (T - τ)).abN
structure b1b (n : ℕ) : Prop where
  m08 : ∀ (M : Type u) [Qc M]
    [Qe (Qb ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qo M] [T3Space M]
    [SecondCountableTopology M]
    (J : Set ℝ) (F : bY n M J) (T iE : ℝ),
    T ∈ J → 0 < iE → Set.Icc (T - iE) T ⊆ J →
    azg F (Set.Icc (T - iE) T) →
    Nonempty (an6 F T iE)
  m09 : ∀ (M : Type u) [Qc M]
    [Qe (Qb ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qo M] [T3Space M]
    [SecondCountableTopology M]
    (J : Set ℝ) (F : bY n M J) (T iE : ℝ),
    T ∈ J → 0 < iE → Set.Icc (T - iE) T ⊆ J →
    azg F (Set.Icc (T - iE) T) →
    an6 F T iE → Nonempty (aKl F T iE)
  m10 : ∀ (M : Type u) [Qc M]
    [Qe (Qb ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qo M] [T3Space M]
    [SecondCountableTopology M] [Qu M] [BorelSpace M]
    (J : Set ℝ) (F : bY n M J) (T iE : ℝ),
    T ∈ J → 0 < iE → Set.Icc (T - iE) T ⊆ J →
    azg F (Set.Icc (T - iE) T) →
    an6 F T iE → aKl F T iE →
    Nonempty (dRc F T iE)
structure ctB
    (G : wN n X time I)
    (C : Type u) [Qc C]
    [Qe (Qb ℝ (Fin n)) C]
    [Qf (𝓡 n) ∞ C]
    [T3Space C]
    [Qo C] [SecondCountableTopology C]
    [Qu C] [BorelSpace C]
    (K : mO)
    (e : auf G.e9
      (G.oZ.interval K) C)
    (g : aPa e)
    (F : bY n C K.domain) (T iE : ℝ) where
  ahN : Set.EqOn F.metric g.metric K.domain
  point_map : G.Point → C
  cIc : ∀ (s : (G.oZ.interval K).Point) (c : C),
    point_map (e.tol9 (s, c)) = c
  ido : Qi point_map (Set.range e.tol9)
  bqN : ∀ (τ₁ τ₂ : ℝ) (x y : G.Point),
    ∀ p : zH G T τ₁ τ₂ x y,
      (∀ s ∈ Set.Icc τ₁ τ₂, p.curve s ∈ Set.range e.tol9) →
      adA F T τ₁ τ₂
  esP : ∀ τ₁ τ₂ x y (p : zH G T τ₁ τ₂ x y) a1K,
    (bqN τ₁ τ₂ x y p a1K).curve τ₁ = point_map x
  dRb : ∀ τ₁ τ₂ x y (p : zH G T τ₁ τ₂ x y) a1K,
    (bqN τ₁ τ₂ x y p a1K).curve τ₂ = point_map y
  fgp : ∀ τ₁ τ₂ x y (p : zH G T τ₁ τ₂ x y) a1K,
    ∀ s ∈ Set.Icc τ₁ τ₂,
      point_map (p.curve s) = (bqN τ₁ τ₂ x y p a1K).curve s
  gxr : ∀ τ₁ τ₂ x y (p : zH G T τ₁ τ₂ x y) a1K,
    ∀ (s : ℝ) (hs : s ∈ Set.Icc τ₁ τ₂),
      e.tol9
        ((⟨T - s, (bqN τ₁ τ₂ x y p a1K).agF s hs⟩,
          (bqN τ₁ τ₂ x y p a1K).curve s)) = p.curve s
  idp : ∀ (τ₁ τ₂ : ℝ) (q : adA F T τ₁ τ₂),
    ∃ p : zH G T τ₁ τ₂
      (e.tol9
        ((⟨T - τ₁, q.agF τ₁
          ⟨le_rfl, le_of_lt q.ordered⟩⟩, q.curve τ₁)))
      (e.tol9
        ((⟨T - τ₂, q.agF τ₂
          ⟨le_of_lt q.ordered, le_rfl⟩⟩, q.curve τ₂))),
      ∀ (s : ℝ) (hs : s ∈ Set.Icc τ₁ τ₂),
        e.tol9 ((⟨T - s, q.agF s hs⟩, q.curve s)) = p.curve s
  eOW : ∀ (τ₁ τ₂ : ℝ) (x y : G.Point),
    τ₂ ≤ iE → x ∈ Set.range e.tol9 →
    ∀ p : zH G T τ₁ τ₂ x y,
      ∀ s ∈ Set.Icc τ₁ τ₂, p.curve s ∈ Set.range e.tol9
structure eOR
    (G : wN n X time I)
    (C : Type u) [Qc C]
    [Qe (Qb ℝ (Fin n)) C]
    [Qf (𝓡 n) ∞ C]
    [T3Space C]
    [Qo C] [SecondCountableTopology C]
    [Qu C] [BorelSpace C]
    (K : mO)
    (e : auf G.e9
      (G.oZ.interval K) C)
    (g : aPa e)
    (F : bY n C K.domain) (T iE : ℝ)
    (D : ctB G C K e g F T iE) where
  L : an6 F T iE
  eQv : aKl F T iE
  V : dRc F T iE
  ltJ : ∀ (τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (a1K : ∀ s ∈ Set.Icc τ₁ τ₂, p.curve s ∈ Set.range e.tol9),
      ag4 F T τ₁ τ₂
      (D.bqN τ₁ τ₂ x y p a1K).curve = ag5 G p
  vwY : ∀ (τ₁ τ₂ : ℝ) (x y : G.Point),
    0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
    x ∈ Set.range e.tol9 → y ∈ Set.range e.tol9 →
    aMx G T τ₁ τ₂ x y =
      sInf {a | ∃ p : zH G T τ₁ τ₂ x y,
        (∀ s ∈ Set.Icc τ₁ τ₂, p.curve s ∈ Set.range e.tol9) ∧
        ag5 G p = a}
  gxn : ∀ (τ : ℝ) (x y : G.Point),
    0 < τ → τ ≤ iE →
    G.e9.rW x = T →
    G.e9.rW y = T - τ →
    x ∈ Set.range e.tol9 → y ∈ Set.range e.tol9 →
    aQx G T 0 τ x y =
      aat F T (D.point_map x) (D.point_map y) τ
  gxm : ∀ (τ₁ τ₂ : ℝ) (x y : G.Point), τ₂ ≤ iE →
    x ∈ Set.range e.tol9 →
    ∀ (p : zH G T τ₁ τ₂ x y)
      (a1K : ∀ s ∈ Set.Icc τ₁ τ₂, p.curve s ∈ Set.range e.tol9),
      ajV p ↔
        aEx F T τ₁ τ₂ (D.bqN τ₁ τ₂ x y p a1K)
  vwZ : ∀ (τ : ℝ) (x : G.Point), 0 < τ → τ < iE →
    x ∈ Set.range e.tol9 →
    ∀ (E : acB G T x) (H : alT G T τ x E)
      (Z : G.Horizontal x), Z ∈ H.carrier →
    (Z, Real.sqrt τ) ∈ aFx G E →
    ∀ p : zH G T 0 τ x (H.av4 Z), ajV p →
    (∀ s ∈ Set.Icc 0 τ, p.curve s = E.gamma Z (Real.sqrt s)) →
    ∀ a1K : ∀ s ∈ Set.Icc 0 τ, p.curve s ∈ Set.range e.tol9,
      ∃ r : aZQ F T iE
          (D.point_map x) (D.point_map (H.av4 Z)) τ,
        r.path.curve = (D.bqN 0 τ x (H.av4 Z) p a1K).curve
  vw0 : ∀ (τ : ℝ) (x : G.Point)
    (E : acB G T x)
    (H : alT G T τ x E),
    τ ≤ iE → x ∈ Set.range e.tol9 →
    eQu G T x τ H =
      gzz F T (D.point_map x) τ
        (D.point_map '' ((fun q => q.val) ''
          (H.ahe '' H.carrier)))
  vw1 : ∀ (τ : ℝ) (x : G.Point)
    (E : acB G T x)
    (H : alT G T τ x E),
    τ ≤ iE → x ∈ Set.range e.tol9 →
    (fun q => q.val) '' (H.ahe '' H.carrier) ⊆
      Set.range e.tol9
  vw2 : ∀ (τ : ℝ) (x : G.Point)
    (E : acB G T x)
    (H : alT G T τ x E),
    τ ≤ iE → x ∈ Set.range e.tol9 →
    m7 (G.slices (T - τ)).abN
      (H.ahe '' H.carrier) =
      m7 (F.metric (T - τ))
        (D.point_map '' ((fun q => q.val) ''
          (H.ahe '' H.carrier)))
  idc : ∀ (τ : ℝ) (x : G.Point)
    (E : acB G T x)
    (H : alT G T τ x E),
    τ < iE → x ∈ Set.range e.tol9 →
    m7 (G.slices (T - τ)).abN
      ({q | q.val ∈ Set.range e.tol9} \
        (H.ahe '' H.carrier)) = 0
  lk1 : ∀ (τ : ℝ), 0 < τ → τ < iE →
    ∀ A : Set (G.slices (T - τ)).Point, Qr A →
    (fun q => q.val) '' A ⊆ Set.range e.tol9 →
      m7 (G.slices (T - τ)).abN A =
        m7 (F.metric (T - τ))
          (D.point_map '' ((fun q => q.val) '' A))
def fh0
    (G : wN n X time I)
    (O : b1b.{u} n) : Prop :=
  ∀ (C : Type u) [Qc C]
    [Qe (Qb ℝ (Fin n)) C]
    [Qf (𝓡 n) ∞ C] [Qo C] [T3Space C]
    [SecondCountableTopology C] [Qu C] [BorelSpace C]
    (K : mO)
    (e : auf G.e9
      (G.oZ.interval K) C)
    (g : aPa e)
    (F : bY n C K.domain)
    (T iE : ℝ) (hT : T ∈ K.domain) (hτ : 0 < iE)
    (hK : Set.Icc (T - iE) T ⊆ K.domain)
    (kq : azg F (Set.Icc (T - iE) T)),
    ∀ capture : ctB G C K e g F T iE,
      ∃ out : eOR G C K e g F T iE capture,
        out.L = Classical.choice (O.m08 C K.domain F T iE hT hτ hK kq) ∧
        out.eQv = Classical.choice (O.m09 C K.domain F T iE hT hτ hK kq out.L) ∧
        out.V = Classical.choice (O.m10 C K.domain F T iE hT hτ hK kq out.L out.eQv)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b c : ℝ} {x y : G.Point} {p : zH G T a b x y}
def fPY (R : agU G p) (hac : a < c) (hcb : c ≤ b) :
    agU G (cmv p c hac hcb) := by
  have hsub : nU a c ⊆ nU a b :=
    Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hcb)
  have hC : UniqueDiffOn ℝ (nU a c) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW hac)
  refine {
    curve := R.curve
    domain := R.domain
    adn := hsub.trans R.adn
    smooth := R.smooth
    agrees := fun s hs => R.agrees s (hsub hs)
    ay6 := fun s hs => R.ay6 s (hsub hs)
    zP := R.zP
    doh := fun s hs => R.doh s
      ⟨hs.1, hs.2.trans_le (Real.sqrt_le_sqrt hcb)⟩
    a5B := ?_ }
  intro s hs
  rw [mfderivWithin_subset hsub (hC s hs).uniqueMDiffWithinAt
    ((R.smooth.mono R.adn s (hsub hs)).mdifferentiableWithinAt (by simp))]
  exact R.a5B s (hsub hs)
theorem vFC (R : agU G p) (hac : a < c) (hcb : c ≤ b)
    (E : ahK G R.curve (nU a b) R.zP)
    (aCz : ∀ s ∈ nU a b, ∀ W,
      aCy G R E s W = 0) :
    ∀ s ∈ nU a c, ∀ W,
      aCy G (fPY R hac hcb)
        (bXg E (Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hcb))) s W = 0 := by
  intro s hs W
  have hsub : nU a c ⊆ nU a b :=
    Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hcb)
  have hD := cRV E hsub
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW hac) s hs)
    ((R.smooth.mono R.adn s (hsub hs)).mdifferentiableWithinAt (by simp))
  unfold aCy cAy
  dsimp only [fPY]
  rw [← hD]
  exact aCz s (hsub hs) W
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x q0 : G.Point}
theorem vxY (E : acB G T x)
    {N O : Set G.Point} (hN : IsOpen N) (hqN : q0 ∈ N)
    (hO : IsOpen O) (hqO : q0 ∈ O) (bZu : 0 < T - G.e9.rW q0)
    {inv : G.Point → G.Horizontal x × ℝ}
    (ha : Qi (fun q => E.action (inv q).1 (inv q).2) O)
    (hmap : ∀ q ∈ O, inv q ∈ E.domain ∧ 0 < (inv q).2)
    (hright : ∀ q ∈ O, E.gamma (inv q).1 (inv q).2 = q) :
    ∃ U : Set G.Point, IsOpen U ∧ q0 ∈ U ∧ U ⊆ N ∧ U ⊆ O ∧
      ∃ δ H D : ℝ, 0 < δ ∧ 0 ≤ D ∧
        (∀ q ∈ U, δ ≤ Real.sqrt (T - G.e9.rW q) ∧
          Real.sqrt (T - G.e9.rW q) ≤ H) ∧
        ∀ q ∈ U, ∀ p : zH G T 0 (T - G.e9.rW q) x q,
          ajV p → ag5 G p ≤ D := by
  let s0 := Real.sqrt (T - G.e9.rW q0)
  let D := |E.action (inv q0).1 (inv q0).2| + 1
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr bZu
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have ht : Qn (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have hc : Continuous (fun q : G.Point => Real.sqrt (T - G.e9.rW q)) :=
    Real.continuous_sqrt.comp (continuous_const.sub ht.continuous)
  let B := (N ∩ O) ∩ {q | s0 / 2 < Real.sqrt (T - G.e9.rW q) ∧
    Real.sqrt (T - G.e9.rW q) < s0 + 1}
  have hB : IsOpen B := (hN.inter hO).inter
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))
  have hqB : q0 ∈ B := ⟨⟨hqN, hqO⟩, by
    change s0 / 2 < s0 ∧ s0 < s0 + 1
    constructor <;> linarith⟩
  let U := B ∩ (fun q => E.action (inv q).1 (inv q).2) ⁻¹' Iio D
  have hU : IsOpen U := (ha.mono (fun _ hq => hq.1.2)).isOpen_inter_preimage hB isOpen_Iio
  have hqU : q0 ∈ U := by
    refine ⟨hqB, ?_⟩
    change E.action (inv q0).1 (inv q0).2 < |E.action (inv q0).1 (inv q0).2| + 1
    linarith [le_abs_self (E.action (inv q0).1 (inv q0).2)]
  refine ⟨U, hU, hqU, fun _ hq => hq.1.1.1, fun _ hq => hq.1.1.2,
    s0 / 2, s0 + 1, D, half_pos hs0, hD, fun _ hq => ⟨hq.1.2.1.le, hq.1.2.2.le⟩, ?_⟩
  intro q hq p hp
  exact (vxQ E p hp (hmap q hq.1.1.2).1
    (hmap q hq.1.1.2).2 (hright q hq.1.1.2)).trans hq.2.le
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vJe (E : acB G T x)
    {B : Set (G.Horizontal x)} (hB : Qy B) {O : Set G.Point}
    (hO : IsOpen O) (xQ : x ∈ O) {δ : ℝ} (hδ : 0 < δ)
    (ko : Icc (T - δ) T ⊆ I.domain) :
    ∃ N K U : Set (G.Horizontal x), IsOpen N ∧ B ⊆ N ∧ N ⊆ K ∧
      Qy K ∧ K ⊆ U ∧ IsOpen U ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
        ∀ W ∈ U, ∀ σ ∈ Icc 0 η,
          (W, Real.sqrt σ) ∈ E.domain ∧ E.gamma W (Real.sqrt σ) ∈ O := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qg (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : Qx ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (Qb ℝ (Fin n)) G.Horizontal x
  obtain ⟨R, _hR, hBR⟩ := hB.isBounded.exists_pos_norm_le
  let N := Metric.ball (0 : G.Horizontal x) (R + 1)
  let K := Metric.closedBall (0 : G.Horizontal x) (R + 1)
  let U := Metric.ball (0 : G.Horizontal x) (R + 2)
  let L := Metric.closedBall (0 : G.Horizontal x) (R + 2)
  have hBN : B ⊆ N := by
    intro W hW
    change dist W 0 < R + 1
    rw [dist_zero_right]
    exact (hBR W hW).trans_lt (lt_add_one R)
  have hKU : K ⊆ U := by
    intro W hW
    change dist W 0 ≤ R + 1 at hW
    change dist W 0 < R + 2
    linarith
  obtain ⟨η, hη, hηδ, akt⟩ := lwT E
    (B := L) (isCompact_closedBall _ _) ⟨O, hO, xQ, Subset.rfl⟩ hδ ko
  exact ⟨N, K, U, Metric.isOpen_ball, hBN, Metric.ball_subset_closedBall,
    isCompact_closedBall _ _, hKU, Metric.isOpen_ball, η, hη, hηδ,
    fun W hW => akt W (Metric.ball_subset_closedBall hW)⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
  (u : ℝ → G.jN.wA b)
theorem iiU {s : ℝ}
    (hθ : Qh (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ s)
    (hu : Qh (𝓘(ℝ, ℝ)) (𝓡 n) u s) :
    aEb G (fun t => (G.jN.cylinder b).tol9 (θ t, u t)) s =
      (G.jN.metric b).abS (θ s) (u s)
        (deriv (fun t => (u t).val) s) := by
  let D := G.oZ.interval (G.jN.interval b)
  let e := G.jN.cylinder b
  let vt := mfderiv (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ s (1 : ℝ)
  have azZ : vt = D.aWs (θ s) vt • D.apD (θ s) := by
    apply (D.aWs (θ s)).injective
    simp only [map_smul, ayA.apD,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have he : Qh (gI n) (gI n)
      e.tol9 (θ s, u s) := e.smooth.mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply s he (hθ.prodMk hu) (1 : ℝ)
  rw [mfderiv_prodMk hθ hu] at hd
  change mfderiv (𝓘(ℝ, ℝ)) (gI n)
    (fun t => e.tol9 (θ t, u t)) s (1 : ℝ) =
      mfderiv (gI n) (gI n) e.tol9 (θ s, u s)
        (vt, mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) u s (1 : ℝ)) at hd
  rw [mfderiv_prod_eq_add_apply he, azZ, map_smul, e.bqJ,
    ← (G.jN.metric b).abS_eq,
    (G.jN.wA b).vBU hu] at hd
  have hzero : G.e9.aou (e.tol9 (θ s, u s))
      (G.e9.ajt (e.tol9 (θ s, u s))) = 0 := by
    apply Subtype.ext
    simp only [G.e9.cRj, G.e9.ajt_normalized,
      one_smul, sub_self, ZeroMemClass.coe_zero]
  unfold aEb
  rw [hd, map_add, map_smul, hzero, smul_zero, zero_add,
    G.e9.bIL]
theorem iiv {s : ℝ}
    (hθ : Qh (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ s)
    (hu : Qh (𝓘(ℝ, ℝ)) (𝓡 n) u s) :
    aD5 G (fun t => (G.jN.cylinder b).tol9 (θ t, u t))
      (aEb G
        (fun t => (G.jN.cylinder b).tol9 (θ t, u t))) s =
      Real.sqrt s *
        (afA G.wC ((G.jN.cylinder b).tol9 (θ s, u s)) +
        ((G.jN.metric b).metric (θ s).val).inner (u s)
          (deriv (fun t => (u t).val) s) (deriv (fun t => (u t).val) s)) := by
  unfold aD5
  rw [iiU b θ u hθ hu, ← (G.jN.metric b).ahN]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qe (Qb ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
  (e : aFv F T C) (g : aX3 e)
theorem oZn (t : T.Point) (x : C)
    (V : F.Horizontal (e.tol9 (t, x))) :
    (mfderiv (gI n) (gI n) e.tol9 (t, x)).inverse V.val =
      (0, (g.abS t x).symm V) := by
  have h := ic7 e g t x ((g.abS t x).symm V)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [← h]
  exact (fgf e (t, x)).inverse_apply_self _
variable {E H : Type*} [Qg E] [Qm ℝ E]
  [Qc H] {L : ModelWithCorners ℝ E H}
  {P : Type w} [Qc P] [Qe H P]
theorem lvq
    {b : P → T.Point × C} {Y : ∀ z, F.Horizontal (e.tol9 (b z))}
    {S : Set P} {z : P}
    (hb : ContMDiffWithinAt L (gI n) ∞ b S z)
    (hY : ContMDiffWithinAt L
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun a => TotalSpace.mk' (Qb ℝ (Fin n))
        (e.tol9 (b a)) (Y a)) S z) :
    ContMDiffWithinAt L ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun a => TotalSpace.mk' (Qb ℝ (Fin n)) (b a).2
        ((g.abS (b a).1 (b a).2).symm (Y a))) S z := by
  have hi : Qn ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (gI n).tangent ∞
      (fun v : TotalSpace (Qb ℝ (Fin n)) F.Horizontal =>
        TotalSpace.mk' (ahC n)
          (E := (Qa (gI n) : F.Point → Type _)) v.proj v.2.val) :=
    F.dR9
  have aks := (hi.contMDiffAt.comp_contMDiffWithinAt z hY).vBO
    (f := e.tol9) (b := b) (Y := fun a => (Y a).val) hb
    (e.smooth (b z)) (fgf e (b z)) (by simp)
  have r8 := (contMDiff_equivTangentBundleProd
    (I := 𝓡∂ 1) (M := T.Point) (I' := 𝓡 n) (M' := C) (n := ∞)).snd
  have h := r8.contMDiffAt.comp_contMDiffWithinAt z aks
  apply h.congr
  · intro a _
    exact congrArg (fun v : Qa (gI n) (b a) =>
      TotalSpace.mk' (Qb ℝ (Fin n))
        (E := (Qa (𝓡 n) : C → Type _)) (b a).2 v.2)
        (oZn e g (b a).1 (b a).2 (Y a)).symm
  · exact congrArg (fun v : Qa (gI n) (b z) =>
      TotalSpace.mk' (Qb ℝ (Fin n))
        (E := (Qa (𝓡 n) : C → Type _)) (b z).2 v.2)
        (oZn e g (b z).1 (b z).2 (Y z)).symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem vz1
    (hJ : IsClosed J) (hγ : Qi γ J)
    (hloc : ∀ s ∈ J, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      Nonempty (ahK G γ (J ∩ U) Y)) :
    Nonempty (ahK G γ J Y) := by
  classical
  let : Qj (Qp 1) := by
    change Qj {v : Qb ℝ (Fin 1) // 0 ≤ v 0}
    have hc : Continuous (fun v : Qb ℝ (Fin 1) => v 0) := by
      fun_prop
    exact (isClosed_le continuous_const hc).locallyCompactSpace
  let : Qj
      (ModelProd (Qp 1) (Qb ℝ (Fin n))) :=
    inferInstanceAs (Qj
      (Qp 1 × Qb ℝ (Fin n)))
  let : Qj G.Point := ChartedSpace.locallyCompactSpace
    (ModelProd (Qp 1) (Qb ℝ (Fin n))) G.Point
  let f : ContMDiffMap ((𝓘(ℝ, ℝ)).prod (gI n))
      (gI n) (ℝ × G.Point) G.Point ∞ :=
    ⟨Prod.snd, contMDiff_snd⟩
  let : ∀ z, AddCommGroup (((f : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z) :=
    fun z => inferInstanceAs (AddCommGroup (G.Horizontal (f z)))
  let A : Set (ℝ × G.Point) := {z | z.1 ∈ J ∧ γ z.1 = z.2}
  have hA : IsClosed A :=
    (hJ.preimage continuous_fst).isClosed_eq
      (hγ.comp continuous_fst.continuousOn (fun _ hz => hz))
      continuous_snd.continuousOn
  let t (z : ℝ × G.Point) : Set (((f : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) z) :=
    {v | ∀ h : γ z.1 = z.2, z.1 ∈ J → v = (h ▸ Y z.1 : G.Horizontal z.2)}
  have ht (z : ℝ × G.Point) : Convex ℝ (t z) := by
    intro v hv w hw a b _ _ hab h hzJ
    rw [hv h hzJ, hw h hzJ, ← add_smul, hab, one_smul]
  have hlocal (z : ℝ × G.Point) : ∃ U ∈ 𝓝 z,
      ∃ v : ∀ w, ((f : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) w,
        Qd ((𝓘(ℝ, ℝ)).prod (gI n))
          (((𝓘(ℝ, ℝ)).prod (gI n)).prod
            𝓘(ℝ, Qb ℝ (Fin n))) ∞
          (fun w => Bundle.TotalSpace.mk' (Qb ℝ (Fin n)) w (v w)) U ∧
        ∀ w ∈ U, v w ∈ t w := by
    by_cases hz : z ∈ A
    · rcases z with ⟨s, p⟩
      rcases hz with ⟨hsJ, hsp⟩
      change γ s = p at hsp
      subst p
      obtain ⟨U, hU, hsU, ⟨L⟩⟩ := hloc s hsJ
      obtain ⟨D, hD, r7, hsm⟩ := L.aoa
      let N := (U ×ˢ Set.univ) ∩ D
      have hN : N ∈ 𝓝 (s, γ s) :=
        ((hU.prod isOpen_univ).inter hD).mem_nhds
          ⟨⟨hsU, Set.mem_univ _⟩, r7 s ⟨hsJ, hsU⟩⟩
      refine ⟨N, hN, (fun w => L.extension w.1 w.2), ?_, ?_⟩
      · intro w hw
        exact (Bundle.dR4 f
          (fun w => L.extension w.1 w.2) N w).mpr
          ((hsm w hw.2).mono Set.inter_subset_right)
      · intro w hw h hwJ
        rcases w with ⟨r, q⟩
        change γ r = q at h
        subst q
        exact L.agrees r ⟨hwJ, hw.1.1⟩
    · refine ⟨Aᶜ, hA.isOpen_compl.mem_nhds hz, (fun _ => 0),
        (Bundle.contMDiff_zeroSection ℝ _).contMDiffOn, ?_⟩
      intro w hw h hwJ
      exact (hw ⟨hwJ, h⟩).elim
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    ((𝓘(ℝ, ℝ)).prod (gI n))
    (F_fiber := Qb ℝ (Fin n))
    ((f : ℝ × G.Point → G.Point) *ᵖ G.Horizontal) t ht hlocal
  have hs : Qn ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk'
        (Qb ℝ (Fin n)) (E := G.Horizontal) z.2 (V z)) := by
    intro z
    apply contMDiffWithinAt_univ.mp
    exact (Bundle.dR4 f V Set.univ z).mp
      (V.contMDiff z).contMDiffWithinAt
  refine ⟨vzS (fun s p => V (s, p)) hs ?_⟩
  intro s hsJ
  exact hV (s, γ s) rfl hsJ
end PoincareMT.k6
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem gzN (hJ : IsOpen J)
    (hY : Qd (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qb ℝ (Fin n))
        (E := G.Horizontal) (γ s) (Y s)) J) :
    Nonempty (ahK G γ J Y) := by
  classical
  let : Qj (Qp 1) := by
    change Qj {v : Qb ℝ (Fin 1) // 0 ≤ v 0}
    have hc : Continuous (fun v : Qb ℝ (Fin 1) => v 0) := by
      fun_prop
    exact (isClosed_le continuous_const hc).locallyCompactSpace
  let : Qj
      (ModelProd (Qp 1) (Qb ℝ (Fin n))) :=
    inferInstanceAs (Qj
      (Qp 1 × Qb ℝ (Fin n)))
  let : Qj G.Point := ChartedSpace.locallyCompactSpace
    (ModelProd (Qp 1) (Qb ℝ (Fin n))) G.Point
  let D : TopologicalSpace.Opens (ℝ × G.Point) := ⟨J ×ˢ Set.univ, hJ.prod isOpen_univ⟩
  let : Qj D := D.isOpen.locallyCompactSpace
  let f : ContMDiffMap ((𝓘(ℝ, ℝ)).prod (gI n))
      (gI n) D G.Point ∞ :=
    ⟨fun z => z.val.2, contMDiff_snd.comp contMDiff_subtype_val⟩
  let : ∀ z, AddCommGroup (((f : D → G.Point) *ᵖ G.Horizontal) z) :=
    fun z => inferInstanceAs (AddCommGroup (G.Horizontal (f z)))
  have hfst : Qn ((𝓘(ℝ, ℝ)).prod (gI n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : D => z.val.1) := contMDiff_fst.comp contMDiff_subtype_val
  have hYD := hY.comp_contMDiff hfst (fun z => z.property.1)
  have hγ := (FiberBundle.continuous_proj
    (Qb ℝ (Fin n)) G.Horizontal).comp_continuousOn hY.continuousOn
  have hγD : Continuous (fun z : D => γ z.val.1) :=
    hγ.comp_continuous hfst.continuous (fun z => z.property.1)
  let A : Set D := {z | γ z.val.1 = z.val.2}
  have hA : IsClosed A := isClosed_eq hγD f.contMDiff.continuous
  let t (z : D) : Set (((f : D → G.Point) *ᵖ G.Horizontal) z) :=
    {v | ∀ h : γ z.val.1 = z.val.2, v = (h ▸ Y z.val.1 : G.Horizontal z.val.2)}
  have ht (z : D) : Convex ℝ (t z) := by
    intro v hv w hw a b _ _ hab h
    rw [hv h, hw h, ← add_smul, hab, one_smul]
  have hlocal (z : D) : ∃ U ∈ 𝓝 z,
      ∃ v : ∀ w, ((f : D → G.Point) *ᵖ G.Horizontal) w,
        Qd ((𝓘(ℝ, ℝ)).prod (gI n))
          (((𝓘(ℝ, ℝ)).prod (gI n)).prod
            𝓘(ℝ, Qb ℝ (Fin n))) ∞
          (fun w => Bundle.TotalSpace.mk' (Qb ℝ (Fin n)) w (v w)) U ∧
        ∀ w ∈ U, v w ∈ t w := by
    by_cases hz : z ∈ A
    · let e := trivializationAt (Qb ℝ (Fin n)) G.Horizontal (γ z.val.1)
      let U : Set D := {w | γ w.val.1 ∈ e.baseSet ∧ w.val.2 ∈ e.baseSet}
      have hU : IsOpen U :=
        (e.open_baseSet.preimage hγD).inter
          (e.open_baseSet.preimage f.contMDiff.continuous)
      have hp : γ z.val.1 ∈ e.baseSet :=
        mem_baseSet_trivializationAt (Qb ℝ (Fin n)) G.Horizontal _
      have hzU : z ∈ U := ⟨hp, hz ▸ hp⟩
      let y : D → Qb ℝ (Fin n) := fun w =>
        (e (Bundle.TotalSpace.mk' (Qb ℝ (Fin n))
          (E := G.Horizontal) (γ w.val.1) (Y w.val.1))).2
      have hpair := e.contMDiffOn.comp hYD.contMDiffOn
        (fun w (hw : w ∈ U) => e.mem_source.mpr hw.1)
      have hy : Qd ((𝓘(ℝ, ℝ)).prod (gI n))
          (𝓡 n) ∞ y U := fun w hw => (hpair w hw).snd
      have hmap := f.contMDiff.contMDiffOn.prodMk hy
      have hs := (e.contMDiffOn_symm.comp hmap
        (fun w (hw : w ∈ U) => e.mem_target.mpr hw.2)).congr
          (fun w hw => e.mk_symm hw.2 (y w))
      refine ⟨U, hU.mem_nhds hzU, (fun w => e.symm (f w) (y w)), ?_, ?_⟩
      · intro w hw
        exact (Bundle.dR4 f
          (fun w => e.symm (f w) (y w)) U w).mpr (hs w hw)
      · intro w hw h
        rcases w with ⟨⟨r, q⟩, hr⟩
        change γ r = q at h
        subst q
        exact e.symm_apply_apply_mk hw.1 (Y r)
    · refine ⟨Aᶜ, hA.isOpen_compl.mem_nhds hz, (fun _ => 0),
        (Bundle.contMDiff_zeroSection ℝ _).contMDiffOn, ?_⟩
      intro w hw h
      exact (hw h).elim
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    ((𝓘(ℝ, ℝ)).prod (gI n))
    (F_fiber := Qb ℝ (Fin n))
    ((f : D → G.Point) *ᵖ G.Horizontal) t ht hlocal
  have hVs : Qn ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun z : D => Bundle.TotalSpace.mk'
        (Qb ℝ (Fin n)) (E := G.Horizontal) z.val.2 (V z)) := by
    intro z
    apply contMDiffWithinAt_univ.mp
    exact (Bundle.dR4 f V Set.univ z).mp
      (V.contMDiff z).contMDiffWithinAt
  let W : ℝ → as6 G.e9 := fun r p =>
    if hr : r ∈ J then V ⟨(r, p), ⟨hr, Set.mem_univ p⟩⟩ else 0
  have hW_eq (w : D) : W w.val.1 w.val.2 = V w := by
    dsimp only [W]
    rw [dif_pos w.property.1]
  have hW : Qd ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk'
        (Qb ℝ (Fin n)) (E := G.Horizontal) z.2 (W z.1 z.2))
      (J ×ˢ Set.univ) := by
    intro z hz
    have hh : Ql ((𝓘(ℝ, ℝ)).prod (gI n))
        ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
        (fun w : D => Bundle.TotalSpace.mk'
          (Qb ℝ (Fin n)) (E := G.Horizontal) w.val.2
            (W w.val.1 w.val.2)) ⟨z, hz⟩ := by
      simpa only [hW_eq] using hVs ⟨z, hz⟩
    exact ((contMDiffAt_subtype_iff (U := D)
      (f := fun z : ℝ × G.Point => Bundle.TotalSpace.mk'
        (Qb ℝ (Fin n)) (E := G.Horizontal) z.2 (W z.1 z.2))).mp
          hh).contMDiffWithinAt
  refine ⟨{
    extension := W
    domain := Set.univ
    aHN := isOpen_univ
    arY := fun _ _ => Set.mem_univ _
    wA_smooth := ?_
    aoa := ⟨J ×ˢ Set.univ, hJ.prod isOpen_univ,
      fun s hs => ⟨hs, Set.mem_univ _⟩, hW⟩
    agrees := ?_
    b5X := ?_ }⟩
  · intro r
    by_cases hr : r ∈ J
    · intro p _
      have hh := (hW (r, p) ⟨hr, Set.mem_univ _⟩).contMDiffAt
        ((hJ.prod isOpen_univ).mem_nhds ⟨hr, Set.mem_univ _⟩)
      exact (hh.comp p (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
    · have hw0 : W r = (fun _ => 0) := by
        funext p
        exact dif_neg hr
      rw [hw0]
      exact (Bundle.contMDiff_zeroSection ℝ G.e9.Horizontal).contMDiffOn
  · intro s hs
    dsimp only [W]
    rw [dif_pos hs]
    exact hV ⟨(s, γ s), ⟨hs, Set.mem_univ _⟩⟩ rfl
  · intro s hs
    exact jE9 W s (γ s)
      ((hW (s, γ s) ⟨hs, Set.mem_univ _⟩).contMDiffAt
        ((hJ.prod isOpen_univ).mem_nhds ⟨hs, Set.mem_univ _⟩))
end PoincareMT.k6
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
def eQE (V : aoo G p R) {u : ℝ} (hu : u ∈ V.afZ)
    (hx : V.family τ₁ u = x) (hy : V.family τ₂ u = y) :
    zH G T τ₁ τ₂ x y := by
  have hmaps : Set.MapsTo (fun τ : ℝ => (Real.sqrt τ, u))
      (Set.Icc τ₁ τ₂) V.awH := by
    intro τ hτ
    exact V.aA2 ⟨⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩, hu⟩
  have aFy (τ : ℝ) (hτ : τ ∈ Set.Icc τ₁ τ₂) :
      V.wJ (Real.sqrt τ) u = V.family τ u := by
    simpa only [Real.sq_sqrt (p.akW.trans hτ.1)] using V.azL (Real.sqrt τ)
      ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩ u hu
  refine {
    akW := p.akW
    ad4 := p.ad4
    a0H := p.a0H
    bhl := p.bhl
    curve := fun τ => V.family τ u
    aTy := hx
    aQy := hy
    ay6 := V.fh9 u hu
    bqM := ?_
    a2Y := ?_
    zP := V.dbK u
    a5B := V.fP4 u hu
    a7U := V.a7U u hu }
  · exact (V.azM.continuousOn.comp
      (Real.continuous_sqrt.prodMk continuous_const).continuousOn hmaps).congr
        (fun τ hτ => (aFy τ hτ).symm)
  · have yT : Qd (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1 Real.sqrt (Set.Ioo τ₁ τ₂) := by
      intro τ hτ
      exact (Real.contDiffAt_sqrt
        (ne_of_gt (p.akW.trans_lt hτ.1))).contMDiffAt.contMDiffWithinAt
    exact ((V.azM.of_le (by simp)).comp
      (yT.prodMk contMDiffOn_const) (hmaps.mono_left Set.Ioo_subset_Icc_self)).congr
        (fun τ hτ => (aFy τ (Set.Ioo_subset_Icc_self hτ)).symm)
theorem fh4 (V : aoo G p R) :
    a5G V 0 = ag5 G p := by
  have hz : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  let q := eQE V hz ((V.gzL τ₁).trans p.aTy)
    ((V.gzL τ₂).trans p.aQy)
  exact et7 q p (fun τ _ => V.gzL τ)
theorem oYp (V : aoo G p R)
    (hmin : ajV p) (hfix : b1C V) :
    IsLocalMin (a5G V) 0 := by
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hz : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  apply Filter.eventually_of_mem (hP.mem_nhds hz)
  intro u hu
  change a5G V 0 ≤ a5G V u
  rw [fh4 V]
  exact hmin (eQE V hu
    (((V.dbI.mp hfix.1) u hu).trans p.aTy)
    (((V.fia.mp hfix.2) u hu).trans p.aQy))
theorem vzv (V : aoo G p R)
    (hmin : ajV p) (hfix : b1C V)
    {d : ℝ} (hd : Qs (a5G V) d 0) : d = 0 :=
  (oYp V hmin hfix).hasDerivAt_eq_zero hd
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
private theorem dor (V : aoo G p R) :
    IsOpen V.afZ := by
  rw [V.afZ_eq]
  exact isOpen_Ioo
private theorem iiu (V : aoo G p R) :
    (0 : ℝ) ∈ V.afZ := by
  rw [V.afZ_eq]
  exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
private theorem iiN {q r : G.Point} (h : q = r) :
    (h.symm ▸ (0 : G.Horizontal q) : G.Horizontal r) = 0 := by
  cases h
  rfl
theorem oZf (V : aoo G p R)
    {s : ℝ}
    (hfix : Set.EqOn (V.wJ s) (fun _ => V.wJ s 0) V.afZ)
    {u : ℝ} (hu : u ∈ V.afZ) : cmw V s u = 0 := by
  have hg : V.wJ s =ᶠ[𝓝 u] (fun _ => V.wJ s 0) :=
    Filter.eventually_of_mem ((dor V).mem_nhds hu) (fun _ hr => hfix hr)
  have hd : (mfderiv (𝓘(ℝ, ℝ)) (gI n) (V.wJ s) u :
      ℝ →L[ℝ] ahC n) = 0 :=
    (hg.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI n)).trans mfderiv_const
  have hv : mfderiv (𝓘(ℝ, ℝ)) (gI n) (V.wJ s) u (1 : ℝ) =
      (0 : Qa (gI n) (V.wJ s u)) :=
    congrArg (fun L : ℝ →L[ℝ] ahC n => L 1) hd
  simp only [cmw, hv, map_zero]
  rfl
theorem fif (V : aoo G p R)
    {s : ℝ}
    (hfix : Set.EqOn (V.wJ s) (fun _ => V.wJ s 0) V.afZ) :
    axO V s = 0 := by
  change (V.a0M s).symm ▸ cmw V s 0 = 0
  rw [oZf V hfix (iiu V)]
  exact iiN (V.a0M s)
theorem gzF (V : aoo G p R)
    (D : a0L V) {s : ℝ}
    (hs : s ∈ nU τ₁ τ₂)
    (hfix : Set.EqOn (V.wJ s) (fun _ => V.wJ s 0) V.afZ) :
    d8Z V D s hs = 0 := by
  have h0 := iiu V
  have hc := vBx (D.c1o s hs)
    h0 ((dor V).uniqueDiffOn 0 h0) hfix
      (fun _ hu => oZf V hfix hu)
  unfold d8Z
  rw [hc]
  exact iiN (V.a0M s)
private theorem oZg (V : aoo G p R)
    {τ : ℝ} (hτ : 0 ≤ τ) (hs : Real.sqrt τ ∈ nU τ₁ τ₂)
    (hfix : ∀ u ∈ V.afZ, V.family τ u = p.curve τ) :
    Set.EqOn (V.wJ (Real.sqrt τ))
      (fun _ => V.wJ (Real.sqrt τ) 0) V.afZ := by
  have heq (u : ℝ) (hu : u ∈ V.afZ) :
      V.wJ (Real.sqrt τ) u = p.curve τ := by
    rw [V.azL _ hs u hu, Real.sq_sqrt hτ]
    exact hfix u hu
  intro u hu
  exact (heq u hu).trans (heq 0 (iiu V)).symm
private theorem lvf (V : aoo G p R)
    (hfix : b1C V) :
    Set.EqOn (V.wJ (Real.sqrt τ₁))
        (fun _ => V.wJ (Real.sqrt τ₁) 0) V.afZ ∧
      Set.EqOn (V.wJ (Real.sqrt τ₂))
        (fun _ => V.wJ (Real.sqrt τ₂) 0) V.afZ := by
  have hle := Real.sqrt_le_sqrt p.ad4.le
  exact ⟨oZg V p.akW ⟨le_rfl, hle⟩
      (V.dbI.mp hfix.1),
    oZg V (p.akW.trans p.ad4.le) ⟨hle, le_rfl⟩
      (V.fia.mp hfix.2)⟩
theorem vBy (V : aoo G p R)
    (hfix : b1C V) : gzM V = 0 := by
  obtain ⟨hl, hr⟩ := lvf V hfix
  simp only [gzM, fif V hl,
    fif V hr, map_zero, sub_self]
theorem lve (V : aoo G p R)
    (hfix : b1C V) :
    axO V (Real.sqrt τ₁) = 0 ∧ axO V (Real.sqrt τ₂) = 0 := by
  obtain ⟨hl, hr⟩ := lvf V hfix
  exact ⟨fif V hl, fif V hr⟩
theorem fQm (V : aoo G p R)
    (D : a0L V) (hfix : b1C V) :
    eQz V D = 0 := by
  obtain ⟨hl, hr⟩ := lvf V hfix
  have hle := Real.sqrt_le_sqrt p.ad4.le
  have hleft := gzF V D ⟨le_rfl, hle⟩ hl
  have hright := gzF V D ⟨hle, le_rfl⟩ hr
  simp only [eQz, hleft, hright, map_zero, sub_self]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
set_option maxHeartbeats 1000000 in
theorem vC7
    (E : ahK G γ J Y) {s : ℝ} (hs : s ∈ J)
    (W : as6 G.e9)
    (hW : Ql (gI n)
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun p => Bundle.TotalSpace.mk' (Qb ℝ (Fin n))
        (E := G.Horizontal) p (W p)) (γ s)) :
    Ql ((𝓘(ℝ, ℝ)).prod (gI n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × G.Point => G.e9.q8.inner z.2
        (E.extension z.1 z.2) (W z.2)) (s, γ s) := by
  have d7 : Ql ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod
        𝓘(ℝ, Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk'
        (E := fun p : G.Point => G.Horizontal p →L[ℝ] G.Horizontal p →L[ℝ] ℝ)
        (Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
        z.2 (G.e9.q8.inner z.2)) (s, γ s) :=
    G.e9.q8.contMDiff.contMDiffAt.comp (s, γ s)
      (show ContMDiffAt ((𝓘(ℝ, ℝ)).prod (gI n)) (gI n) ∞
        (Prod.snd : ℝ × G.Point → G.Point) (s, γ s) from contMDiffAt_snd)
  obtain ⟨U, hU, r7, hE⟩ := E.aoa
  have aaL := (hE (s, γ s) (r7 s hs)).contMDiffAt (hU.mem_nhds (r7 s hs))
  have af3 := hW.comp (s, γ s)
    (show ContMDiffAt ((𝓘(ℝ, ℝ)).prod (gI n)) (gI n) ∞
      (Prod.snd : ℝ × G.Point → G.Point) (s, γ s) from contMDiffAt_snd)
  have h : Ql ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk' ℝ
        (E := Bundle.Trivial G.Point ℝ) z.2
        (G.e9.q8.inner z.2 (E.extension z.1 z.2) (W z.2)))
      (s, γ s) := by
    apply ContMDiffAt.clm_bundle_apply₂
      (F₁ := Qb ℝ (Fin n)) (F₂ := Qb ℝ (Fin n))
    · exact d7
    · exact aaL
    · exact af3
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffAt_totalSpace.mp h).2
theorem lu3
    (E : ahK G γ J Y) {s : ℝ} (hs : s ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J s)
    (hγ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) γ J s)
    (W : as6 G.e9)
    (hW : Ql (gI n)
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun p => Bundle.TotalSpace.mk' (Qb ℝ (Fin n))
        (E := G.Horizontal) p (W p)) (γ s)) :
    Ja
      (fun r => G.e9.q8.inner (γ r)
        (E.extension r (γ r)) (W (γ r)))
      (G.e9.q8.inner (γ s)
          (as7 G γ J Y E s) (W (γ s)) +
        G.e9.q8.inner (γ s) (Y s)
          (aYW G.wC W (γ s)
            (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))) -
        2 * (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
          (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))) *
          arB G.wC (γ s) (Y s) (W (γ s))) J s := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have hEs := ((E.wA_smooth s (γ s) (E.arY s hs)).contMDiffAt
    (E.aHN.mem_nhds (E.arY s hs))).mdifferentiableAt (by simp)
  have oD := jAC G.wC hEs
    (hW.mdifferentiableAt (by simp))
    (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))
  rw [G.d7S, E.agrees s hs] at oD
  let clock : ℝ := mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
    (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))
  change _ = clock * (-2 * arB G.wC (γ s) (Y s) (W (γ s))) at oD
  obtain ⟨d, hd⟩ := E.b5X s hs
  have hpair := ((G.e9.q8.inner (γ s)).flip (W (γ s))).hasFDerivAt
    (x := E.extension s (γ s))
  have htime := hpair.comp_hasDerivAt s hd.differentiableAt.hasDerivAt
  change Qs (fun r => G.e9.q8.inner (γ s)
      (E.extension r (γ s)) (W (γ s)))
    (G.e9.q8.inner (γ s)
      (deriv (fun r => E.extension r (γ s)) s) (W (γ s))) s at htime
  have h := oZu _
    ((vC7 E hs W hW).mdifferentiableAt (by simp)) hγ hJ
  rw [htime.deriv] at h
  have hvalue : G.e9.q8.inner (γ s)
          (as7 G γ J Y E s) (W (γ s)) +
        G.e9.q8.inner (γ s) (Y s)
          (aYW G.wC W (γ s)
            (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))) -
        2 * (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (γ s)
          (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))) *
          arB G.wC (γ s) (Y s) (W (γ s)) =
      G.e9.q8.inner (γ s)
        (deriv (fun r => E.extension r (γ s)) s) (W (γ s)) +
      mvfderiv (gI n)
        (fun q => G.e9.q8.inner q (E.extension s q) (W q)) (γ s)
          (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ)) := by
    simp only [as7, map_add, add_apply]
    change _ - 2 * clock * arB G.wC (γ s) (Y s) (W (γ s)) = _
    linear_combination -oD
  exact hvalue.symm ▸ h
theorem eub
    (E₁ E₂ : ahK G γ J Y) {s : ℝ} (hs : s ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J s)
    (hγ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) γ J s) :
    as7 G γ J Y E₁ s =
      as7 G γ J Y E₂ s := by
  let v := as7 G γ J Y E₁ s -
    as7 G γ J Y E₂ s
  let W := FiberBundle.extend (Qb ℝ (Fin n)) v
  have hW : Ql (gI n)
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun p => Bundle.TotalSpace.mk' (Qb ℝ (Fin n))
        (E := G.Horizontal) p (W p)) (γ s) :=
    FiberBundle.contMDiffAt_extend (gI n) (Qb ℝ (Fin n)) v
  have h₁ := lu3 E₁ hs hJ hγ W hW
  have h₂ := lu3 E₂ hs hJ hγ W hW
  have h₁' := h₁.congr_of_mem
    (show ∀ r ∈ J, G.e9.q8.inner (γ r)
        (E₂.extension r (γ r)) (W (γ r)) =
      G.e9.q8.inner (γ r) (E₁.extension r (γ r)) (W (γ r)) from by
      intro r hr
      rw [E₁.agrees r hr, E₂.agrees r hr]) hs
  have heq := (h₁'.derivWithin hJ).symm.trans (h₂.derivWithin hJ)
  have fKW : W (γ s) = v := FiberBundle.extend_apply_self _ _
  rw [fKW] at heq
  have hz : G.e9.q8.inner (γ s) v v = 0 := by
    calc
      _ = G.e9.q8.inner (γ s)
          (as7 G γ J Y E₁ s) v -
          G.e9.q8.inner (γ s)
            (as7 G γ J Y E₂ s) v :=
        congrArg (fun L : G.Horizontal (γ s) →L[ℝ] ℝ => L v)
          ((G.e9.q8.inner (γ s)).map_sub _ _)
      _ = 0 := by linarith
  by_contra hne
  exact (ne_of_gt (G.e9.q8.pos (γ s) v (sub_ne_zero.mpr hne))) hz
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma gD5 (x : M)
    (i : Fin (Module.finrank ℝ (Qa (𝓡 n) x))) :
    g.cV x (g.orthonormalBasis x i) = 1 := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Real.sqrt (inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = 1
  rw [real_inner_self_eq_norm_sq, (g.orthonormalBasis x).norm_eq_one]
  norm_num
lemma lJi
    (D : aO g) (hD : D.adt)
    (x : M) (a b c d : Qa (𝓡 n) x) :
    |D.jW x a b c d| ≤ D.aah 0 x *
      g.cV x a * g.cV x b *
      g.cV x c * g.cV x d := by
  obtain ⟨A, hA⟩ := hD.1.1 x
  simpa [aah, aaC,
    wX, Fin.prod_univ_succ, mul_assoc] using
    bSa g D.wX x A hA ![a, b, c, d]
lemma fkP
    (D : aO g) (hD : D.adt)
    (x : M) (u v : Qa (𝓡 n) x) :
    |D.e4 x u v| ≤ (n : ℝ) * D.aah 0 x *
      g.cV x u * g.cV x v := by
  have hdim : Module.finrank ℝ (Qa (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  unfold e4
  calc
    _ ≤ ∑ i, |D.jW x u (g.orthonormalBasis x i)
        v (g.orthonormalBasis x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
        D.aah 0 x * g.cV x u * g.cV x v := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [gD5, mul_one] using
        D.lJi hD x u
          (g.orthonormalBasis x i) v (g.orthonormalBasis x i)
    _ = _ := by simp [hdim, mul_assoc]
lemma plP
    (D : aO g) (hD : D.adt)
    (x : M) (a b u v : Qa (𝓡 n) x) :
    |D.j7 (D.j7 D.v9)
        x ![a, b, u, v]| ≤ (n : ℝ) * D.aah 2 x *
      g.cV x a * g.cV x b *
      g.cV x u * g.cV x v := by
  have hdim : Module.finrank ℝ (Qa (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  obtain ⟨A, hA⟩ := (hD.2.2.1 _ _ (hD.2.2.1 _ _ hD.1)).1 x
  rw [D.sCU hD]
  calc
    _ ≤ ∑ i, |D.j7 (D.j7
        D.wX) x ![a, b, u, g.orthonormalBasis x i,
          v, g.orthonormalBasis x i]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
        D.aah 2 x * g.cV x a * g.cV x b *
          g.cV x u * g.cV x v := by
      apply Finset.sum_le_sum
      intro i _
      have h := bSa g
        (D.j7 (D.j7 D.wX))
        x A hA ![a, b, u, g.orthonormalBasis x i, v, g.orthonormalBasis x i]
      simpa only [aah, aaC,
        Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.prod_univ_zero, gD5, mul_one, one_mul, mul_assoc] using h
    _ = _ := by simp [hdim, mul_assoc]
lemma wys
    (D : aO g) (hD : D.adt)
    (x : M) (u v : Qa (𝓡 n) x) :
    |D.agS D.v9 x ![u, v]| ≤
      (n : ℝ) ^ 2 * D.aah 2 x *
        g.cV x u * g.cV x v := by
  have hdim : Module.finrank ℝ (Qa (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  unfold agS
  calc
    _ ≤ ∑ i, |D.aaC D.v9 2 x
        ![g.orthonormalBasis x i, g.orthonormalBasis x i, u, v]| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
        (n : ℝ) * D.aah 2 x *
          g.cV x u * g.cV x v := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [aaC, gD5, mul_one] using
        D.plP hD x
          (g.orthonormalBasis x i) (g.orthonormalBasis x i) u v
    _ = _ := by simp [hdim]; ring
lemma plQ
    (D : aO g) (hD : D.adt)
    (x : M) (u v : Qa (𝓡 n) x) :
    |D.k8 D.aF x u v| ≤
      (n : ℝ) ^ 2 * D.aah 2 x *
        g.cV x u * g.cV x v := by
  have hdim : Module.finrank ℝ (Qa (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  have he := D.ocZ
    hD.2.1 (hD.2.2.1 _ _ hD.2.1) x u v
  change (∑ i, D.aaC D.v9 2 x
    ![u, v, g.orthonormalBasis x i, g.orthonormalBasis x i]) =
      D.k8 D.aF x u v at he
  rw [← he]
  calc
    _ ≤ ∑ i, |D.aaC D.v9 2 x
        ![u, v, g.orthonormalBasis x i, g.orthonormalBasis x i]| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
        (n : ℝ) * D.aah 2 x *
          g.cV x u * g.cV x v := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [aaC, gD5, mul_one] using
        D.plP hD x
          u v (g.orthonormalBasis x i) (g.orthonormalBasis x i)
    _ = _ := by simp [hdim]; ring
lemma fS2
    (D : aO g) (hD : D.adt) (x : M) :
    |D.laplacian D.aF x| ≤
      (n : ℝ) ^ 3 * D.aah 2 x := by
  have hdim : Module.finrank ℝ (Qa (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  unfold laplacian
  calc
    _ ≤ ∑ i, |D.k8 D.aF x
        (g.orthonormalBasis x i) (g.orthonormalBasis x i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
        (n : ℝ) ^ 2 * D.aah 2 x := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [gD5, mul_one] using
        D.plQ hD x
          (g.orthonormalBasis x i) (g.orthonormalBasis x i)
    _ = _ := by simp [hdim]; ring
lemma fkb
    (D : aO g) (hD : D.adt)
    (x : M) (u v w : Qa (𝓡 n) x) :
    |D.j7 D.v9 x ![u, v, w]| ≤
      (n : ℝ) * D.aah 1 x *
        g.cV x u * g.cV x v * g.cV x w := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i) : g.cV x (b i) = 1 := by
    change Real.sqrt (inner ℝ (b i) (b i)) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    norm_num
  have hdim : Module.finrank ℝ (Qa (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  obtain ⟨A, hA⟩ := (hD.2.2.1 _ _ hD.1).1 x
  have hterm (i) :
      |D.j7 D.wX x ![u, v, b i, w, b i]| ≤
        D.aah 1 x *
          g.cV x u * g.cV x v * g.cV x w := by
    have h := bSa g
      (D.j7 D.wX) x A hA ![u, v, b i, w, b i]
    simpa only [aah, aaC,
      Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.prod_univ_zero, hb, mul_one, one_mul, mul_assoc] using h
  rw [D.fDj hD]
  calc
    _ ≤ ∑ i, |D.j7 D.wX x
        ![u, v, b i, w, b i]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
        D.aah 1 x *
          g.cV x u * g.cV x v * g.cV x w :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp [hdim, mul_assoc]
end PoincareMT.aO
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma plR
    (D : aO g) (hD : D.adt)
    (x : M) (u v w : Qa (𝓡 n) x) :
    |akR D x u v w| ≤
      2 * (n : ℝ) * D.aah 1 x *
        g.cV x u * g.cV x v * g.cV x w := by
  have hu := D.fkb hD x u v w
  have hv := D.fkb hD x v u w
  have hsub := abs_sub
    (D.j7 D.v9 x ![u, v, w])
    (D.j7 D.v9 x ![v, u, w])
  have h := hsub.trans (add_le_add hu hv)
  unfold akR
  nlinarith only [h]
lemma plS
    (D : aO g) (hD : D.adt)
    (τ : ℝ) (x : M) (u v : Qa (𝓡 n) x) :
    |aLs D τ x u v - D.e4 x u v / (2 * τ)| ≤
      (2 * (n : ℝ) ^ 2 * D.aah 2 x +
        3 * (n : ℝ) ^ 3 * (D.aah 0 x) ^ 2) *
          g.cV x u * g.cV x v := by
  let b := g.orthonormalBasis x
  let K := D.aah 0 x
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hu : 0 ≤ g.cV x u := Real.sqrt_nonneg _
  have hv : 0 ≤ g.cV x v := Real.sqrt_nonneg _
  have hb (i) : g.cV x (b i) = 1 :=
    PoincareMT.aO.gD5 x i
  have hdim : Module.finrank ℝ (Qa (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  have kq (i j) : |D.jW x (b i) u (b j) v| ≤
      K * g.cV x u * g.cV x v := by
    simpa only [hb, mul_one] using
      D.lJi hD x (b i) u (b j) v
  have awc (i j) : |D.e4 x (b i) (b j)| ≤ (n : ℝ) * K := by
    simpa only [hb, mul_one] using D.fkP hD x (b i) (b j)
  have plT : |∑ i, ∑ j, D.jW x (b i) u (b j) v * D.e4 x (b i) (b j)| ≤
      (n : ℝ) ^ 3 * K ^ 2 * g.cV x u * g.cV x v := by
    calc
      _ ≤ ∑ i, |∑ j, D.jW x (b i) u (b j) v * D.e4 x (b i) (b j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |D.jW x (b i) u (b j) v * D.e4 x (b i) (b j)| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
          ∑ _j : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
            (n : ℝ) * K ^ 2 * g.cV x u * g.cV x v := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have h := mul_le_mul (kq i j) (awc i j) (abs_nonneg _) (by positivity)
        nlinarith only [h]
      _ = _ := by simp [hdim]; ring
  have jKZ : |∑ i, D.e4 x u (b i) * D.e4 x (b i) v| ≤
      (n : ℝ) ^ 3 * K ^ 2 * g.cV x u * g.cV x v := by
    calc
      _ ≤ ∑ i, |D.e4 x u (b i) * D.e4 x (b i) v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qa (𝓡 n) x)),
          (n : ℝ) ^ 2 * K ^ 2 * g.cV x u * g.cV x v := by
        apply Finset.sum_le_sum
        intro i _
        have h₁ := D.fkP hD x u (b i)
        have h₂ := D.fkP hD x (b i) v
        simp only [hb, mul_one] at h₁ h₂
        rw [abs_mul]
        have h := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
        nlinarith only [h]
      _ = _ := by simp [hdim]; ring
  have hL := D.wys hD x u v
  have hH := D.plQ hD x u v
  have hC₂ : 0 ≤ (n : ℝ) ^ 2 * D.aah 2 x *
      g.cV x u * g.cV x v := by
    have h₂ : 0 ≤ D.aah 2 x := Real.sqrt_nonneg _
    positivity
  have adp := abs_add_le
    (D.agS D.v9 x ![u, v] - D.k8 D.aF x u v / 2)
    (2 * (∑ i, ∑ j, D.jW x (b i) u (b j) v * D.e4 x (b i) (b j)) -
      ∑ i, D.e4 x u (b i) * D.e4 x (b i) v)
  have hdiff := abs_sub (D.agS D.v9 x ![u, v])
    (D.k8 D.aF x u v / 2)
  have halg := abs_sub
    (2 * (∑ i, ∑ j, D.jW x (b i) u (b j) v * D.e4 x (b i) (b j)))
    (∑ i, D.e4 x u (b i) * D.e4 x (b i) v)
  norm_num only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdiff halg
  unfold aLs
  dsimp only
  rw [add_sub_cancel_right]
  change |_ + (2 * (∑ i, ∑ j, D.jW x (b i) u (b j) v *
    D.e4 x (b i) (b j)) - ∑ i, D.e4 x u (b i) * D.e4 x (b i) v)| ≤ _
  dsimp only [K] at plT jKZ
  nlinarith only [adp, hdiff, halg, hL, hH, plT, jKZ, hC₂]
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def gEb (D : aO g) (x : M)
    (u v w : Qa (𝓡 n) x) : ℝ :=
  let b := g.orthonormalBasis x
  2 * ∑ d, ∑ e,
      (D.j7 D.wX x ![u, v, b d, w, b e] *
          D.e4 x (b d) (b e) +
        D.jW x v (b d) w (b e) *
          D.j7 D.v9 x ![u, b d, b e] +
        D.jW x u (b d) v (b e) *
          D.j7 D.v9 x ![b d, b e, w] +
        D.jW x u (b d) w (b e) *
          D.j7 D.v9 x ![b d, v, b e])
lemma wAl
    (D : aO g) (hD : D.adt) (x : M)
    (u v w : Qa (𝓡 n) x) :
    gEb D x u v w - gEb D x v u w =
      2 * ∑ d, ∑ e,
        (D.jW x u (g.orthonormalBasis x d) v (g.orthonormalBasis x e) *
            akR D x (g.orthonormalBasis x d) (g.orthonormalBasis x e) w +
          D.jW x u (g.orthonormalBasis x d) w (g.orthonormalBasis x e) *
            akR D x (g.orthonormalBasis x d) v (g.orthonormalBasis x e) +
          D.jW x v (g.orthonormalBasis x d) w (g.orthonormalBasis x e) *
            akR D x u (g.orthonormalBasis x d) (g.orthonormalBasis x e)) -
      2 * ∑ d, ∑ e,
        D.e4 x (g.orthonormalBasis x d) (g.orthonormalBasis x e) *
          D.j7 D.wX x
            ![g.orthonormalBasis x d, u, v, w, g.orthonormalBasis x e] := by
  let b := g.orthonormalBasis x
  have oOj (a c d e : Qa (𝓡 n) x) :
      D.jW x a c d e = -D.jW x a c e d :=
    (hD.2.2.2.1 x a c d e).1
  have ipD (a c d e : Qa (𝓡 n) x) :
      D.jW x a c d e = D.jW x d e a c :=
    (hD.2.2.2.1 x a c d e).2.1
  have hK₁ (a c d e f : Qa (𝓡 n) x) :
      D.j7 D.wX x ![a, c, d, e, f] =
        -D.j7 D.wX x ![a, d, c, e, f] :=
    D.dMu hD x a c d e f
  have hS (a c d : Qa (𝓡 n) x) :
      D.j7 D.v9 x ![a, c, d] =
        D.j7 D.v9 x ![a, d, c] :=
    D.cPG hD x a c d
  have hB (a c d e f : Qa (𝓡 n) x) :
      D.j7 D.wX x ![a, c, d, e, f] +
        D.j7 D.wX x ![c, d, a, e, f] +
        D.j7 D.wX x ![d, a, c, e, f] = 0 :=
    D.glE hD x a c d e f
  have hpoint (d e : Fin (Module.finrank ℝ (Qa (𝓡 n) x))) :
      (D.j7 D.wX x ![u, v, b d, w, b e] *
          D.e4 x (b d) (b e) +
        D.jW x v (b d) w (b e) *
          D.j7 D.v9 x ![u, b d, b e] +
        D.jW x u (b d) v (b e) *
          D.j7 D.v9 x ![b d, b e, w] +
        D.jW x u (b d) w (b e) *
          D.j7 D.v9 x ![b d, v, b e]) -
      (D.j7 D.wX x ![v, u, b d, w, b e] *
          D.e4 x (b d) (b e) +
        D.jW x u (b d) w (b e) *
          D.j7 D.v9 x ![v, b d, b e] +
        D.jW x v (b e) u (b d) *
          D.j7 D.v9 x ![b e, b d, w] +
        D.jW x v (b d) w (b e) *
          D.j7 D.v9 x ![b d, u, b e]) =
        (D.jW x u (b d) v (b e) *
          akR D x (b d) (b e) w +
          D.jW x u (b d) w (b e) *
          akR D x (b d) v (b e) +
          D.jW x v (b d) w (b e) *
          akR D x u (b d) (b e)) -
      D.e4 x (b d) (b e) *
        D.j7 D.wX x ![b d, u, v, w, b e] := by
    have hK :
        D.j7 D.wX x ![u, v, b d, w, b e] -
            D.j7 D.wX x ![v, u, b d, w, b e] =
          -D.j7 D.wX x ![b d, u, v, w, b e] := by
      have hb := hB u v (b d) w (b e)
      rw [hK₁ v (b d) u w (b e)] at hb
      linarith
    simp only [akR]
    rw [hS, hS, ipD, ipD, ipD, ipD,
      ipD v (b e) u (b d)]
    linear_combination D.e4 x (b d) (b e) * hK
  dsimp only [gEb, b]
  simp only [Finset.sum_add_distrib]
  rw [show (∑ x_1, ∑ x_2,
      D.jW x v (b x_1) u (b x_2) *
        D.j7 D.v9 x ![b x_1, b x_2, w]) =
      ∑ x_1, ∑ x_2,
      D.jW x v (b x_2) u (b x_1) *
        D.j7 D.v9 x ![b x_2, b x_1, w] by
    rw [Finset.sum_comm]]
  simp_rw [← Finset.sum_add_distrib]
  have hs : (∑ d, ∑ e,
      ((D.j7 D.wX x ![u, v, b d, w, b e] *
          D.e4 x (b d) (b e) +
        D.jW x v (b d) w (b e) *
          D.j7 D.v9 x ![u, b d, b e] +
        D.jW x u (b d) v (b e) *
          D.j7 D.v9 x ![b d, b e, w] +
        D.jW x u (b d) w (b e) *
          D.j7 D.v9 x ![b d, v, b e]) -
      (D.j7 D.wX x ![v, u, b d, w, b e] *
          D.e4 x (b d) (b e) +
        D.jW x u (b d) w (b e) *
          D.j7 D.v9 x ![v, b d, b e] +
        D.jW x v (b e) u (b d) *
          D.j7 D.v9 x ![b e, b d, w] +
        D.jW x v (b d) w (b e) *
          D.j7 D.v9 x ![b d, u, b e]))) =
      ∑ d, ∑ e, ((D.jW x u (b d) v (b e) *
          akR D x (b d) (b e) w +
        D.jW x u (b d) w (b e) *
          akR D x (b d) v (b e) +
        D.jW x v (b d) w (b e) *
          akR D x u (b d) (b e)) -
      D.e4 x (b d) (b e) *
        D.j7 D.wX x ![b d, u, v, w, b e]) := by
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    exact hpoint d e
  convert congrArg (fun z : ℝ => 2 * z) hs using 1 <;>
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, b] <;> ring_nf
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma wAm
    (D : aO g) (x : M)
    (a b : Qa (𝓡 n) x) :
    g.ak7 (g.ak7 (fun y z =>
      tensorProduct D.wX D.v9 y
        (z ∘ (Equiv.ofBijective ![4, 0, 5, 2, 1, 3] (by decide))))) x ![a, b] =
      ∑ d, ∑ e, D.jW x a (g.orthonormalBasis x d) b
        (g.orthonormalBasis x e) * D.e4 x (g.orthonormalBasis x d)
          (g.orthonormalBasis x e) := by
  let σ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective ![4, 0, 5, 2, 1, 3] (by decide)
  simp only [RiemannianMetric.ak7]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hz :
      (Fin.cons (g.orthonormalBasis x d)
        (Fin.cons (g.orthonormalBasis x d)
          (Fin.cons (g.orthonormalBasis x e)
            (Fin.cons (g.orthonormalBasis x e) ![a, b]))) :
          Fin 6 → Qa (𝓡 n) x) ∘ σ =
        ![a, g.orthonormalBasis x d, b, g.orthonormalBasis x e,
          g.orthonormalBasis x d, g.orthonormalBasis x e] := by
    ext i
    fin_cases i <;> rfl
  change tensorProduct D.wX D.v9 x
      ((Fin.cons (g.orthonormalBasis x d)
        (Fin.cons (g.orthonormalBasis x d)
          (Fin.cons (g.orthonormalBasis x e)
            (Fin.cons (g.orthonormalBasis x e) ![a, b]))) :
        Fin 6 → Qa (𝓡 n) x) ∘ σ) = _
  rw [hz]
  simp only [tensorProduct]
  unfold wX v9
  rfl
lemma lJx (D : aO g) :
    (fun y (z : Fin 2 → Qa (𝓡 n) y) =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 1)
        (g.orthonormalBasis y j) * D.e4 y (g.orthonormalBasis y i)
          (g.orthonormalBasis y j)) =
    g.ak7 (g.ak7 (fun y z =>
      tensorProduct D.wX D.v9 y
        (z ∘ (Equiv.ofBijective ![4, 0, 5, 2, 1, 3] (by decide))))) := by
  funext x z
  have hz : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
  simpa only [hz] using (D.wAm x (z 0) (z 1)).symm
lemma wAn
    (D : aO g) (hD : D.adt)
    (x : M) (a b c : Qa (𝓡 n) x) :
    D.j7 (fun y z =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 1)
        (g.orthonormalBasis y j) * D.e4 y (g.orthonormalBasis y i)
          (g.orthonormalBasis y j)) x ![a, b, c] =
    ∑ i, ∑ j, (D.j7 D.wX x
      ![a, b, g.orthonormalBasis x i, c, g.orthonormalBasis x j] *
        D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) +
      D.jW x b (g.orthonormalBasis x i) c (g.orthonormalBasis x j) *
        D.j7 D.v9 x
          ![a, g.orthonormalBasis x i, g.orthonormalBasis x j]) := by
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![4, 0, 5, 2, 1, 3] (by decide)
  let S := fun y z => tensorProduct D.wX D.v9 y (z ∘ σ)
  have hS : vX S :=
    (bHX hD.1 hD.2.1).perm σ
  rw [D.lJx]
  have ht := D.cq1 (hS.ak7 (g := g)) x a ![b, c]
  simp only [Matrix.Fin.cons_vecCons] at ht
  rw [ht]
  have ht' (i : Fin (Module.finrank ℝ (Qa (𝓡 n) x))) :=
    D.cq1 hS x a
      ![g.orthonormalBasis x i, g.orthonormalBasis x i, b, c]
  simp only [Matrix.Fin.cons_vecCons] at ht'
  simp_rw [ht']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change D.j7 S x
    ![a, g.orthonormalBasis x i, g.orthonormalBasis x i,
      g.orthonormalBasis x j, g.orthonormalBasis x j, b, c] = _
  dsimp only [S]
  rw [D.bpY]
  have hz : Fin.cons a (fun q : Fin 6 =>
      ![a, g.orthonormalBasis x i, g.orthonormalBasis x i,
        g.orthonormalBasis x j, g.orthonormalBasis x j, b, c] (σ q).succ) =
      ![a, b, g.orthonormalBasis x i, c, g.orthonormalBasis x j,
        g.orthonormalBasis x i, g.orthonormalBasis x j] := by
    ext q
    fin_cases q <;> rfl
  change D.j7 (tensorProduct D.wX D.v9) x
    (Fin.cons a (fun q : Fin 6 =>
      ![a, g.orthonormalBasis x i, g.orthonormalBasis x i,
        g.orthonormalBasis x j, g.orthonormalBasis x j, b, c] (σ q).succ)) = _
  rw [hz]
  have hp := D.cO7 hD.1 hD.2.1 x a
    ![b, g.orthonormalBasis x i, c, g.orthonormalBasis x j,
      g.orthonormalBasis x i, g.orthonormalBasis x j]
  simp only [Matrix.Fin.cons_vecCons] at hp
  rw [hp]
  have hv₁ : (fun q : Fin 4 =>
      ![b, g.orthonormalBasis x i, c, g.orthonormalBasis x j,
        g.orthonormalBasis x i, g.orthonormalBasis x j] (Fin.castAdd 2 q)) =
      ![b, g.orthonormalBasis x i, c, g.orthonormalBasis x j] := by
    ext q
    fin_cases q <;> rfl
  have hv₂ : (fun q : Fin 2 =>
      ![b, g.orthonormalBasis x i, c, g.orthonormalBasis x j,
        g.orthonormalBasis x i, g.orthonormalBasis x j] (Fin.natAdd 4 q)) =
      ![g.orthonormalBasis x i, g.orthonormalBasis x j] := by
    ext q
    fin_cases q <;> rfl
  rw [hv₁, hv₂]
  rfl
lemma jMS
    (D : aO g) (hD : D.adt) :
    vX (fun y (z : Fin 2 → Qa (𝓡 n) y) =>
      ∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 1)
        (g.orthonormalBasis y j) * D.e4 y (g.orthonormalBasis y i)
          (g.orthonormalBasis y j)) := by
  rw [D.lJx]
  exact ((bHX hD.1 hD.2.1).perm _).ak7.ak7
lemma wAo
    (D : aO g) (hD : D.adt) :
    vX (fun y (z : Fin 2 → Qa (𝓡 n) y) =>
      D.bhf y (z 0) (z 1)) := by
  exact ((D.jMS hD).const_mul 2).sub
    ((D.oc3 hD.2.1 hD.2.1).const_mul 2)
lemma wAp
    (D : aO g) (hD : D.adt)
    (x : M) (a b c : Qa (𝓡 n) x) :
    let e := g.orthonormalBasis x
    D.j7 (fun y z => D.bhf y (z 0) (z 1)) x ![a, b, c] =
      2 * (∑ i, ∑ j, (D.j7 D.wX x ![a, b, e i, c, e j] *
        D.e4 x (e i) (e j) + D.jW x b (e i) c (e j) *
          D.j7 D.v9 x ![a, e i, e j])) -
      2 * (∑ i, (D.j7 D.v9 x ![a, b, e i] *
        D.e4 x (e i) c + D.e4 x b (e i) *
          D.j7 D.v9 x ![a, e i, c])) := by
  have hC := D.jMS hD
  have hQ := D.oc3 hD.2.1 hD.2.1
  change D.j7 (fun y z =>
      2 * (∑ i, ∑ j, D.jW y (z 0) (g.orthonormalBasis y i) (z 1)
        (g.orthonormalBasis y j) * D.e4 y (g.orthonormalBasis y i) (g.orthonormalBasis y j)) -
      2 * (∑ i, D.v9 y ![z 0, g.orthonormalBasis y i] *
        D.v9 y ![g.orthonormalBasis y i, z 1])) x ![a, b, c] = _
  rw [D.cYN (hC.const_mul 2) (hQ.const_mul 2)]
  dsimp only
  rw [D.d41 hC, D.d41 hQ]
  dsimp only
  rw [D.wAn hD,
    D.tzE hD.2.1 hD.2.1]
  rfl
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
open Matrix
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {I : Type} [Fintype I]
lemma wzW
    (D : aO g) {A : M → Matrix I I ℝ} {z : M → I → ℝ}
    (hA : ∀ i j, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => A y i j))
    (hz : ∀ i, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => z y i))
    {x : M} (hpos : (A x).PosSemidef)
    (aag : z x ⬝ᵥ (A x *ᵥ z x) = 0) :
    D.laplacian (fun y => z y ⬝ᵥ (A y *ᵥ z y)) x =
      (∑ i, ∑ j, z x i * D.laplacian (fun y => A y i j) x * z x j) +
      2 * (∑ i, ∑ j,
        (z x i * g.inner x (D.gradient (fun y => A y i j) x)
          (D.gradient (fun y => z y j) x) +
        z x j * g.inner x (D.gradient (fun y => z y i) x)
          (D.gradient (fun y => A y i j) x) +
        A x i j * g.inner x (D.gradient (fun y => z y i) x)
          (D.gradient (fun y => z y j) x))) := by
  have hzero : A x *ᵥ z x = 0 :=
    (hpos.dotProduct_mulVec_zero_iff (z x)).mp (by simpa only [star_trivial] using aag)
  have hright (i : I) : (∑ j, A x i j * z x j) = 0 := congrFun hzero i
  have hleft (j : I) : (∑ i, z x i * A x i j) = 0 := by
    have hs (i : I) : A x i j = A x j i := by
      simpa only [star_trivial] using hpos.1.apply j i
    simpa only [hs, mul_comm] using hright j
  have jor : (∑ i, ∑ j,
      z x i * A x i j * D.laplacian (fun y => z y j) x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hleft, zero_mul, Finset.sum_const_zero]
  have kVK : (∑ i, ∑ j,
      D.laplacian (fun y => z y i) x * (A x i j * z x j)) = 0 := by
    simp only [← Finset.mul_sum, hright, mul_zero, Finset.sum_const_zero]
  have hterm (i j : I) :
      D.laplacian (fun y => z y i * A y i j * z y j) x =
        z x i * A x i j * D.laplacian (fun y => z y j) x +
        D.laplacian (fun y => z y i) x * (A x i j * z x j) +
        z x i * D.laplacian (fun y => A y i j) x * z x j +
        2 * (z x i * g.inner x (D.gradient (fun y => A y i j) x)
            (D.gradient (fun y => z y j) x) +
          z x j * g.inner x (D.gradient (fun y => z y i) x)
            (D.gradient (fun y => A y i j) x) +
          A x i j * g.inner x (D.gradient (fun y => z y i) x)
            (D.gradient (fun y => z y j) x)) := by
    erw [D.eH4 (f := fun y => z y i * A y i j)
        (h := fun y => z y j) ((hz i).mul (hA i j)) (hz j),
      D.eH4 (hz i) (hA i j),
      D.biq ((hz i x).mdifferentiableAt (by simp))
        ((hA i j x).mdifferentiableAt (by simp))]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have heval : (fun y => z y ⬝ᵥ (A y *ᵥ z y)) =
      (fun y => ∑ i, ∑ j, z y i * A y i j * z y j) := by
    funext y
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [heval]
  have hsmooth (i : I) : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ j, z y i * A y i j * z y j) := by
    exact ContMDiff.sum fun j _ => ((hz i).mul (hA i j)).mul (hz j)
  erw [D.kVV (fun i y => ∑ j, z y i * A y i j * z y j) isOpen_univ
    (fun i => (hsmooth i).contMDiffOn) (Set.mem_univ x)]
  have hsum (i : I) := D.kVV
    (fun j y => z y i * A y i j * z y j) isOpen_univ
    (fun j => (((hz i).mul (hA i j)).mul (hz j)).contMDiffOn) (Set.mem_univ x)
  simp_rw [hsum, hterm]
  simp only [Finset.sum_add_distrib, jor, kVK, zero_add]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
lemma wzX
    (D : aO g) {A : M → Matrix I I ℝ} {z : M → I → ℝ}
    (hA : ∀ i j, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => A y i j))
    (hz : ∀ i, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => z y i))
    {x : M} (hpos : ∀ᶠ y in 𝓝 x, (A y).PosSemidef)
    (aag : z x ⬝ᵥ (A x *ᵥ z x) = 0) :
    0 ≤ (∑ i, ∑ j, z x i * D.laplacian (fun y => A y i j) x * z x j) +
      2 * (∑ i, ∑ j,
        (z x i * g.inner x (D.gradient (fun y => A y i j) x)
          (D.gradient (fun y => z y j) x) +
        z x j * g.inner x (D.gradient (fun y => z y i) x)
          (D.gradient (fun y => A y i j) x) +
        A x i j * g.inner x (D.gradient (fun y => z y i) x)
          (D.gradient (fun y => z y j) x))) := by
  rw [← wzW D hA hz hpos.self_of_nhds aag]
  apply D.laplacian_nonneg_of_isLocalMin
  · simp only [dotProduct, mulVec]
    exact ContMDiff.sum fun i _ => (hz i).mul
      (ContMDiff.sum fun j _ => (hA i j).mul (hz j))
  · filter_upwards [hpos] with y hy
    change z x ⬝ᵥ (A x *ᵥ z x) ≤ z y ⬝ᵥ (A y *ᵥ z y)
    rw [aag]
    simpa only [star_trivial] using hy.dotProduct_mulVec_nonneg (z y)
private lemma lJv [T2Space M]
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) :
    ∃ F : M → ℝ, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (hU.mem_nhds hx)
  refine ⟨fun y => b y * f y, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro y hy
    have hyU : y ∈ U := hb (tsupport_mul_subset_left hy)
    exact b.contMDiffAt.mul ((hf y hyU).contMDiffAt (hU.mem_nhds hyU))
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp only [hy, Pi.one_apply, one_mul]
private lemma wzY [T2Space M]
    (x : M) (c : ℝ) (L : Qa (𝓡 n) x →L[ℝ] ℝ) :
    ∃ f : M → ℝ, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ f x = c ∧
      mvfderiv (𝓡 n) f x = L := by
  let chart := extChartAt (𝓡 n) x
  let e : Qa (𝓡 n) x ≃L[ℝ] Qb ℝ (Fin n) :=
    { toFun := fun v => v
      invFun := fun v => v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Lc : Qb ℝ (Fin n) →L[ℝ] ℝ :=
    L.comp e.symm.toContinuousLinearMap
  let h : Qb ℝ (Fin n) → ℝ := fun v => c + Lc (v - chart x)
  have hL : ContDiff ℝ ∞ (fun v : Qb ℝ (Fin n) => Lc (v - chart x)) :=
    Lc.contDiff.comp (contDiff_id.sub contDiff_const)
  have hh : ContDiff ℝ ∞ h := contDiff_const.add hL
  have hlocal : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h ∘ chart) chart.source := by
    apply hh.contMDiff.comp_contMDiffOn
    simpa only [chart, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := x) (n := ∞))
  obtain ⟨f, hf, heq⟩ := lJv
    (isOpen_extChartAt_source x) hlocal (mem_extChartAt_source x)
  refine ⟨f, hf, ?_, ?_⟩
  · rw [heq.self_of_nhds]
    simp [h]
  · rw [Poincare.aMc heq]
    have hd := (Lc.hasFDerivAt.comp (chart x)
      ((hasFDerivAt_id (chart x)).sub_const (chart x))).const_add c
    have hd' : fderiv ℝ h (chart x) = Lc := by
      simpa only [h, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using! hd.fderiv
    rw [mvfderiv_comp x (hh.differentiable (by simp)).differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source _ _))]
    simp only [mfderiv_extChartAt_self, ContinuousLinearMap.comp_id]
    simp only [mvfderiv, mfderiv_eq_fderiv]
    ext v
    change fderiv ℝ h (chart x) (e v) = L v
    rw [hd']
    change L (e.symm (e v)) = L v
    rw [e.symm_apply_apply]
lemma wzZ [T2Space M]
    (D : aO g) {A : M → Matrix I I ℝ} {z : M → I → ℝ}
    {U : Set M} (hU : IsOpen U)
    (hA : ∀ i j, Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => A y i j) U)
    (hz : ∀ i, Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => z y i) U)
    {x : M} (hx : x ∈ U) (hpos : ∀ᶠ y in 𝓝 x, (A y).PosSemidef)
    (aag : z x ⬝ᵥ (A x *ᵥ z x) = 0) :
    0 ≤ (∑ i, ∑ j, z x i * D.laplacian (fun y => A y i j) x * z x j) +
      2 * (∑ i, ∑ j,
        (z x i * g.inner x (D.gradient (fun y => A y i j) x)
          (D.gradient (fun y => z y j) x) +
        z x j * g.inner x (D.gradient (fun y => z y i) x)
          (D.gradient (fun y => A y i j) x) +
        A x i j * g.inner x (D.gradient (fun y => z y i) x)
          (D.gradient (fun y => z y j) x))) := by
  classical
  choose B hB aUp using fun i j => lJv hU (hA i j) hx
  choose w hw hweq using fun i => lJv hU (hz i) hx
  have a7E : (fun y i j => B i j y) =ᶠ[𝓝 x] A := by
    filter_upwards [Filter.eventually_all.mpr
      (fun i => Filter.eventually_all.mpr (aUp i))] with y hy
    exact funext fun i => funext fun j => hy i j
  have bvj : (fun y i => w i y) =ᶠ[𝓝 x] z := by
    filter_upwards [Filter.eventually_all.mpr hweq] with y hy
    exact funext hy
  have mo : ∀ᶠ y in 𝓝 x, Matrix.PosSemidef (fun i j => B i j y) := by
    filter_upwards [a7E, hpos] with y hy hp
    simpa only [hy] using hp
  have d7D : (fun i => w i x) ⬝ᵥ ((fun i j => B i j x) *ᵥ (fun i => w i x)) = 0 := by
    simpa only [a7E.self_of_nhds, bvj.self_of_nhds] using aag
  have h := wzX D hB hw mo d7D
  have oR {f k : M → ℝ} (heq : f =ᶠ[𝓝 x] k) : D.gradient f x = D.gradient k x := by
    unfold aO.gradient
    rw [Poincare.aMc heq]
  simpa only [(hweq _).self_of_nhds, (aUp _ _).self_of_nhds,
    D.aUf (aUp _ _), oR (aUp _ _), oR (hweq _)] using h
lemma wzK [T2Space M]
    (D : aO g) {A : M → Matrix I I ℝ}
    {U : Set M} (hU : IsOpen U)
    (hA : ∀ i j, Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => A y i j) U)
    {x : M} (hx : x ∈ U) (hpos : ∀ᶠ y in 𝓝 x, (A y).PosSemidef)
    (z : I → ℝ) (aag : z ⬝ᵥ (A x *ᵥ z) = 0)
    (V : I → Qa (𝓡 n) x) :
    0 ≤ (∑ i, ∑ j, z i * D.laplacian (fun y => A y i j) x * z j) +
      2 * (∑ i, ∑ j,
        (z i * g.inner x (D.gradient (fun y => A y i j) x) (V j) +
        z j * g.inner x (V i) (D.gradient (fun y => A y i j) x) +
        A x i j * g.inner x (V i) (V j))) := by
  classical
  choose w hw a94 ipC using
    fun i => wzY x (z i) (g.inner x (V i))
  have wz0 (i : I) : D.gradient (w i) x = V i := by
    apply (g.akx x).injective
    ext v
    rw [D.aha, ipC i]
  have hn : (fun i => w i x) ⬝ᵥ (A x *ᵥ (fun i => w i x)) = 0 := by
    simpa only [a94] using aag
  have h := wzZ D hU hA
    (fun i => (hw i).contMDiffOn) hx hpos hn
  simpa only [a94, wz0] using h
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Set Filter
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma wAT
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X : Fin 2 → (y : M) → Qa (𝓡 n) y}
    (hX : ∀ i, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (T% (X i)) x) :
    Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).k8
        (F.connection p.1).aF p.2 (X 0 p.2) (X 1 p.2)) (t, x) := by
  have oD (s : ℝ) : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (F.connection s).aF := by
    intro y
    have h := ((hC.acO n M (F.metric s) (F.connection s)).2.1.ak7
      (g := F.metric s)).ceh (x := y)
        (X := fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
    convert h using 1
    funext z
    unfold RiemannianMetric.ak7 aO.aF
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have hscalar : Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (t, x) :=
    (hC.azp n M J F (t, x) ⟨interior_subset ht, mem_univ x⟩).contMDiffAt
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) Filter.univ_mem)
  have hreg (Y : Fin 1 → (y : M) → Qa (𝓡 n) y)
      (hY : ∀ i, Ql (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (Y i)) x) :
      Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => eJK (F.connection p.1).aF
          p.2 (fun i => Y i p.2)) (t, x) := by
    change Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => mvfderiv (𝓡 n) (F.connection p.1).aF
        p.2 (Y 0 p.2)) (t, x)
    exact Poincare.Manifold.emB (I := 𝓡 n)
      (f := fun p : ℝ × M => (F.connection p.1).aF p.2)
      (X := Y 0) hscalar (hY 0)
  have h := F.plO (k := 1) (X := X)
    (T := fun s => eJK (F.connection s).aF) ht
    (fun s => fFx (oD s)) hreg hX
  convert h using 1
  funext p
  rw [aO.kP9]
  congr 1
  ext i
  fin_cases i <;> rfl
lemma wAU
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X : Fin 2 → (y : M) → Qa (𝓡 n) y}
    (hX : ∀ i, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (T% (X i)) x) :
    Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∑ i,
        (F.connection p.1).e4 p.2 (X 0 p.2) ((F.metric p.1).orthonormalBasis p.2 i) *
        (F.connection p.1).e4 p.2 ((F.metric p.1).orthonormalBasis p.2 i) (X 1 p.2))
      (t, x) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 0, 1, 3] (by decide)
  let S : ℝ → r6 n M 4 := fun s y z =>
    tensorProduct (F.connection s).v9 (F.connection s).v9
      y (z ∘ σ)
  have hS (s : ℝ) : vX (S s) :=
    (bHX
      (hC.acO n M (F.metric s) (F.connection s)).2.1
      (hC.acO n M (F.metric s) (F.connection s)).2.1).perm σ
  have h := F.pmB (T := S) ht hS
    (fun Y hY => (F.er5 ht (hY (σ 0)) (hY (σ 1))).mul
      (F.er5 ht (hY (σ 2)) (hY (σ 3)))) hX
  exact h
lemma phM
    (hC : ai0.{u}) (F : bY n M J)
    (T₀ : ℝ) {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0) {x : M}
    {X : Fin 2 → (y : M) → Qa (𝓡 n) y}
    (hX : ∀ i, Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (T% (X i)) x) :
    Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => aLs (F.connection p.1) (p.1 - T₀) p.2
        (X 0 p.2) (X 1 p.2)) (t, x) := by
  have m5 := F.er5 ht (hX 0) (hX 1)
  have lhW := Poincare.Manifold.cNZ m5
  have hH := wAT hC F ht hX
  have hS := wAU hC F ht hX
  have hQ : Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).e4 p.2 (X 0 p.2) (X 1 p.2) /
        (2 * (p.1 - T₀))) (t, x) :=
    m5.div₀ (contMDiffAt_const.mul (contMDiffAt_fst.sub contMDiffAt_const))
      (mul_ne_zero (by norm_num) hτ)
  have h := ((lhW.sub (hH.div_const 2)).add hS).add hQ
  apply h.congr_of_eventuallyEq
  have htime : ∀ᶠ p : ℝ × M in 𝓝 (t, x), p.1 ∈ interior J :=
    (continuousAt_fst : ContinuousAt Prod.fst (t, x)).eventually
      (isOpen_interior.mem_nhds ht)
  filter_upwards [htime] with p hp
  have heq := (wyr hC J F p.1 (interior_subset hp)
    (p.1 - T₀) p.2 (X 0 p.2) (X 1 p.2)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hp) |>.deriv
  simp only [Pi.add_apply] at ⊢
  linarith only [heq]
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma wyt (D : aO g) (hD : D.adt)
    (x : M) (v : Qa (𝓡 n) x) :
    (∑ i, akR D x v (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
      mvfderiv (𝓡 n) D.aF x v / 2 := by
  let b := g.orthonormalBasis x
  have hdiv : (∑ i, D.j7 D.v9 x ![b i, v, b i]) =
      mvfderiv (𝓡 n) D.aF x v / 2 := by
    rw [← D.e9n hD x v]
    simp_rw [D.fDj hD]
    exact kIT
      (fun u a b c d => D.j7 D.wX x ![u, a, b, c, d])
      b (D.dMu hD x)
      (D.eHH hD x)
      (D.glE hD x) v
  simp only [akR, Finset.sum_sub_distrib]
  rw [D.e9n hD x v, hdiv]
  ring
lemma plW (D : aO g) (hD : D.adt)
    (τ : ℝ) (x : M) :
    (∑ i, aLs D τ x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
      D.laplacian D.aF x / 2 + D.z6 x +
        D.aF x / (2 * τ) := by
  let b := g.orthonormalBasis x
  exact wmv
    (fun i j k l => D.jW x (b i) (b j) (b k) (b l))
    (fun i j => D.e4 x (b i) (b j))
    (fun i j => D.agS D.v9 x ![b i, b j])
    (fun i j => D.k8 D.aF x (b i) (b j))
    (D.laplacian D.aF x) τ (fun _ _ => rfl)
    (fun i j => (hD.2.2.2.1 x (b i) (b j) (b i) (b j)).2.2.2)
    (D.oc1 hD x) rfl
lemma wyu (D : aO g) (hD : D.adt)
    (τ : ℝ) (x : M) (v : Qa (𝓡 n) x) :
    2 * (∑ i, (aLs D τ x (g.orthonormalBasis x i) (g.orthonormalBasis x i) +
      2 * akR D x v (g.orthonormalBasis x i) (g.orthonormalBasis x i) +
      D.jW x v (g.orthonormalBasis x i) v (g.orthonormalBasis x i))) =
      (D.laplacian D.aF x + 2 * D.z6 x) +
        D.aF x / τ + 2 * mvfderiv (𝓡 n) D.aF x v +
        2 * D.e4 x v v := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    plW D hD, wyt D hD]
  change 2 * (D.laplacian D.aF x / 2 + D.z6 x +
    D.aF x / (2 * τ) +
    2 * (mvfderiv (𝓡 n) D.aF x v / 2) + D.e4 x v v) = _
  ring
theorem wyv
    (hC : ai0.{u}) (T₀ T₁ : ℝ)
    (F : bY n M (Set.Ioo T₀ T₁)) (t : ℝ) (ht : t ∈ Set.Ioo T₀ T₁)
    (x : M) (v : Qa (𝓡 n) x) :
    ∃ dR : ℝ,
      Ja (fun s => (F.connection s).aF x) dR
        (Set.Ioo T₀ T₁) t ∧
      dR + (F.connection t).aF x / (t - T₀) +
        2 * mvfderiv (𝓡 n) (F.connection t).aF x v +
        2 * (F.connection t).e4 x v v =
      2 * (∑ i, (aLs (F.connection t) (t - T₀) x
          ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x i) +
        2 * akR (F.connection t) x v
          ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x i) +
        (F.connection t).jW x v ((F.metric t).orthonormalBasis x i)
          v ((F.metric t).orthonormalBasis x i))) := by
  refine ⟨_, hC.ay4 n M (Set.Ioo T₀ T₁) F t ht x, ?_⟩
  exact (wyu (F.connection t)
    (hC.acO n M (F.metric t) (F.connection t)) (t - T₀) x v).symm
theorem wmm
    (hC : ai0.{u}) (T₀ T₁ : ℝ)
    (F : bY n M (Set.Ioo T₀ T₁)) (t : ℝ)
    (ht : t ∈ Set.Ioo T₀ T₁) (x : M)
    (v : Qa (𝓡 n) x)
    (hpos : ∀ i,
      0 ≤ (aLs (F.connection t) (t - T₀) x
          ((F.metric t).orthonormalBasis x i)
          ((F.metric t).orthonormalBasis x i) +
        2 * akR (F.connection t) x v
          ((F.metric t).orthonormalBasis x i)
          ((F.metric t).orthonormalBasis x i) +
        (F.connection t).jW x v
          ((F.metric t).orthonormalBasis x i) v
          ((F.metric t).orthonormalBasis x i)) ) :
    ∃ dR : ℝ,
      Ja (fun s ↦ (F.connection s).aF x) dR
        (Set.Ioo T₀ T₁) t ∧
      0 ≤ dR + (F.connection t).aF x / (t - T₀) +
        2 * mvfderiv (𝓡 n) (F.connection t).aF x v +
        2 * (F.connection t).e4 x v v := by
  obtain ⟨dR, hdR, htrace⟩ := wyv
    hC T₀ T₁ F t ht x v
  refine ⟨dR, hdR, ?_⟩
  rw [htrace]
  have hsum : 0 ≤ ∑ i,
      (aLs (F.connection t) (t - T₀) x
          ((F.metric t).orthonormalBasis x i)
          ((F.metric t).orthonormalBasis x i) +
        2 * akR (F.connection t) x v
          ((F.metric t).orthonormalBasis x i)
          ((F.metric t).orthonormalBasis x i) +
        (F.connection t).jW x v
          ((F.metric t).orthonormalBasis x i) v
          ((F.metric t).orthonormalBasis x i)) :=
    Finset.sum_nonneg (fun i _ ↦ hpos i)
  exact mul_nonneg (by norm_num) hsum
end Poincare.bY.ad8
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.adL
private theorem ww9
    {X : Type*} [Qc X] {γ : ℝ → X} {O K : Set X}
    (hO : IsOpen O) (hK : IsClosed K) (hOK : O ⊆ K)
    (hγ : Qi γ (Icc (0 : ℝ) 1)) (h0 : γ 0 ∈ O) (h1 : γ 1 ∉ O) :
    ∃ t ∈ Ioc (0 : ℝ) 1, γ t ∈ K ∧ γ t ∉ O ∧
      ∀ s ∈ Ico (0 : ℝ) t, γ s ∈ O := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ O}
  have hS : IsClosed S :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  have hSne : S.Nonempty := ⟨1, ⟨by norm_num, h1⟩⟩
  have bqa : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have htS : sInf S ∈ S := hS.csInf_mem hSne bqa
  have htpos : 0 < sInf S :=
    lt_of_le_of_ne htS.1.1 (fun h => (h ▸ htS).2 h0)
  have hbelow : ∀ s ∈ Ico (0 : ℝ) (sInf S), γ s ∈ O := by
    intro s hs
    by_contra hnot
    exact (not_le.mpr hs.2) (csInf_le bqa ⟨⟨hs.1, hs.2.le.trans htS.1.2⟩, hnot⟩)
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' K) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hsub : Ico (0 : ℝ) (sInf S) ⊆ Icc (0 : ℝ) 1 ∩ γ ⁻¹' K := by
    intro s hs
    exact ⟨⟨hs.1, hs.2.le.trans htS.1.2⟩, hOK (hbelow s hs)⟩
  have htK : sInf S ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' K := by
    apply hclosed.closure_subset_iff.mpr hsub
    rw [closure_Ico htpos.ne]
    exact ⟨htpos.le, le_rfl⟩
  exact ⟨sInf S, ⟨htpos, htS.1.2⟩, htK.2, htS.2, hbelow⟩
private theorem wxa
    {n : ℕ} {M N : Type*}
    [Qc M] [Qe (Qb ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    [Qc N] [Qe (Qb ℝ (Fin n)) N]
    [Qf (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : M → N) {γ : ℝ → M} {a b C : ℝ} (hC : 0 ≤ C)
    (hγ : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (hf : ∀ t ∈ Icc a b, Qh (𝓡 n) (𝓡 n) f (γ t))
    (hbound : ∀ t ∈ Icc a b, ∀ v : Qa (𝓡 n) (γ t),
      h.cV (f (γ t)) (mfderiv (𝓡 n) (𝓡 n) f (γ t) v) ≤
        C * g.cV (γ t) v) :
    h.pathELength (f ∘ γ) a b ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  rw [RiemannianMetric.aUb,
    RiemannianMetric.aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hchain : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ γ) t 1 =
      mfderiv (𝓡 n) (𝓡 n) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) :=
    mfderiv_comp_apply t (hf t ht) (hγ.mdifferentiable (by simp) t) 1
  exact (ENNReal.ofReal_le_ofReal (by rw [hchain]; exact hbound t ht _)).trans_eq
    (ENNReal.ofReal_mul hC)
theorem lI8
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcomplete : G.f9.aio (G.m4.w9 0)) :
    ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qb ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let : T3Space G.f9.carrier := G.f9.t3Space
  let gL := G.m4.w9 0
  let pL := G.m4.base
  intro A hA
  let K := {x | gL.edist pL x ≤ ENNReal.ofReal (4 * A)}
  let V := gL.ball pL (4 * A)
  have hK : Qy K := gL.aEl hcomplete pL (4 * A)
  have hVK : V ⊆ K := by
    intro x hx
    change gL.edist pL x < ENNReal.ofReal (4 * A) at hx
    exact hx.le
  have hV : IsOpen V := by
    let : EMetricSpace G.f9.carrier := G.f9.bck gL
    have heq : V = Metric.eball pL (ENNReal.ofReal (4 * A)) := by
      ext x
      change gL.edist pL x < ENNReal.ofReal (4 * A) ↔
        gL.edist x pL < ENNReal.ofReal (4 * A)
      rw [show gL.edist pL x = gL.edist x pL from edist_comm pL x]
    rw [heq]
    exact Metric.isOpen_eball
  obtain ⟨j, hj⟩ := G.aoZ hK
  obtain ⟨N, hjN, hN⟩ := G.b12 j K {0} hK hj
    isCompact_singleton (singleton_subset_iff.mpr hT) (1 / 2) (by norm_num)
  refine ⟨j, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  let Q := S.carrier (G.subsequence k)
  let : Qc Q.carrier := Q.topologicalSpace
  let : Qe (Qb ℝ (Fin n)) Q.carrier := Q.chartedSpace
  let : Qf (𝓡 n) ∞ Q.carrier := Q.isManifold
  let : T2Space Q.carrier := Q.t2Space
  let gS := (S.flow (G.subsequence k)).w9 0
  let pS := (S.flow (G.subsequence k)).base
  let f := fun x => ((G.embedding k).toFun (0, x)).2
  let inv := fun y => ((G.embedding k).inverse (0, y)).2
  have hKk : K ⊆ G.exhaustion k := hj.trans (G.auQ (hjN.trans hk))
  have hleft (x : G.f9.carrier) (hx : x ∈ K) : inv (f x) = x :=
    (G.embedding k).gD3 hT (hKk hx)
  have hnorm (x : G.f9.carrier) (hx : x ∈ K)
      (v : Qa (𝓡 n) x) :
      gL.cV x v ≤ 2 * gS.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
    apply (gL.jMc gS f (by norm_num : (1 : ℝ) < 2)
      (fun u hu => ?_) v).2
    convert (hN k hk 0 (mem_singleton 0) x hx u u hu hu).le using 1 <;>
      first | rfl | norm_num
  have d5t : ∀ y ∈ f '' K, Ql (𝓡 n) (𝓡 n) 1 inv y := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((G.embedding k).cBx (G.ae9 k) hT
      (hKk hx)).of_le (by simp)
  have eS2 : ∀ y ∈ f '' K, ∀ v : Qa (𝓡 n) y,
      gL.cV (inv y) (mfderiv (𝓡 n) (𝓡 n) inv y v) ≤ 2 * gS.cV y v := by
    rintro _ ⟨x, hx, rfl⟩ v
    obtain ⟨w, hw⟩ := ((G.embedding k).dcy
      (G.ae9 k) hT (hKk hx)).2 v
    rw [← hw, (G.embedding k).plm (G.ae9 k) hT (hKk hx)]
    rw [hleft x hx]
    exact hnorm x hx w
  have hopen : IsOpen (f '' V) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← Poincare.bVy
      ((G.embedding k).aVQ (G.ae9 k) hT (hKk (hVK hx)))
      ((G.embedding k).dcy (G.ae9 k) hT (hKk (hVK hx)))]
    exact image_mem_map (hV.mem_nhds hx)
  have hclosed : IsClosed (f '' K) :=
    (hK.image_of_continuousOn (fun x hx =>
      ((G.embedding k).aVQ (G.ae9 k) hT
        (hKk hx)).continuousAt.continuousWithinAt)).isClosed
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : G.f9.carrier → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : Q.carrier → Type _) :=
    ⟨gS.toRiemannianMetric⟩
  have hpV : pL ∈ V := by
    change Manifold.riemannianEDist (𝓡 n) pL pL < ENNReal.ofReal (4 * A)
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hfp : f pL = pS := congrArg Prod.snd (G.ay7 k)
  have hip : inv pS = pL := by rw [← hfp, hleft pL (hVK hpV)]
  intro y hy
  suffices hyV : y ∈ f '' V by
    exact image_mono (hVK.trans hj) hyV
  by_contra hyV
  obtain ⟨γ, hγ0, hγ1, hγ, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hy
      (zero_lt_one : (0 : ℝ) < 1)
  change γ 0 = pS at hγ0
  obtain ⟨t, ht, htK, htV, hbelow⟩ := ww9
    hopen hclosed (image_mono hVK) hγ.continuous.continuousOn
    (by rw [hγ0, ← hfp]; exact mem_image_of_mem f hpV) (by rwa [hγ1])
  have abf : ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ f '' K := by
    intro s hs
    rcases hs.2.eq_or_lt with hst | hst
    · simpa only [hst] using htK
    · exact image_mono hVK (hbelow s ⟨hs.1, hst⟩)
  have hsmooth : Qd 𝓘(ℝ, ℝ) (𝓡 n) 1 (inv ∘ γ) (Icc 0 t) := by
    intro s hs
    exact ((d5t _ (abf s hs)).comp s hγ.contMDiffAt).contMDiffWithinAt
  have hlen := wxa gS gL inv (by norm_num : (0 : ℝ) ≤ 2) hγ
    (fun s hs => (d5t _ (abf s hs)).mdifferentiableAt (by simp))
    (fun s hs => eS2 _ (abf s hs))
  have hdist : gL.edist pL (inv (γ t)) ≤ ENNReal.ofReal 2 * gS.pathELength γ 0 1 := by
    have hd := Manifold.riemannianEDist_le_pathELength hsmooth
      (show (inv ∘ γ) 0 = pL by simp only [Function.comp_apply, hγ0, hip]) rfl ht.1.le
    exact hd.trans (hlen.trans (mul_le_mul_right (Manifold.pathELength_mono le_rfl ht.2) _))
  have cQ : inv (γ t) ∈ V := by
    apply hdist.trans_lt
    calc
      ENNReal.ofReal 2 * gS.pathELength γ 0 1 < ENNReal.ofReal 2 * ENNReal.ofReal A :=
        (ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top) uj
      _ ≤ ENNReal.ofReal (4 * A) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  apply htV
  obtain ⟨x, hx, heq⟩ := htK
  rw [← heq, hleft x hx] at cQ
  exact ⟨x, cQ, heq⟩
end PoincareMT.adL
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wn1
    (hC : kD.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) (φ : ℝ → M → ℝ)
    (hφ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ t))
    (evv : Jb ℝ (fun s => φ s x) t)
    (hφpos : 0 < φ t x)
    (m5 : ∀ v : Qa (𝓡 n) x, 0 ≤ (F.connection t).e4 x v v)
    (hmax : IsLocalMax (fun y => φ t y * (F.connection t).aF y) x) :
    deriv (fun s => φ s x * (F.connection s).aF x) t ≤
      2 * (F.connection t).aF x *
        (φ t x * (F.connection t).aF x) +
      (F.connection t).aF x *
        (deriv (fun s => φ s x) t - (F.connection t).laplacian (φ t) x +
          2 * (F.metric t).inner x ((F.connection t).gradient (φ t) x)
            ((F.connection t).gradient (φ t) x) / φ t x) := by
  let D := F.connection t
  have hD := hC.acO n M (F.metric t) D
  have hR := hD.atH
  have hprod := hφ.mul hR
  have oR := congrArg (fun A : Qa (𝓡 n) x →L[ℝ] ℝ =>
    A (D.gradient (φ t) x)) (aO.e9w hprod hmax)
  change mvfderiv (𝓡 n) (fun y => φ t y * D.aF y) x
    (D.gradient (φ t) x) = 0 at oR
  rw [mvfderiv_fun_mul ((hφ x).mdifferentiableAt (by simp))
    ((hR x).mdifferentiableAt (by simp))] at oR
  simp only [add_apply, smul_apply, smul_eq_mul, ← D.aha] at oR
  rw [(F.metric t).symm x (D.gradient D.aF x) (D.gradient (φ t) x)] at oR
  have ab7 := D.laplacian_nonpos_of_isLocalMax hprod hmax
  change D.laplacian (fun y => φ t y * D.aF y) x ≤ 0 at ab7
  rw [D.eH4 hφ hR x] at ab7
  have hd := (hC.ay4 n M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  rw [deriv_fun_mul evv hd.differentiableAt, hd.deriv]
  have hnorm := D.dDg hD x m5
  have a3U := mul_le_mul_of_nonneg_left hnorm hφpos.le
  have mD :
      2 * (F.metric t).inner x (D.gradient (φ t) x) (D.gradient D.aF x) =
        -(D.aF x * (2 * (F.metric t).inner x
          (D.gradient (φ t) x) (D.gradient (φ t) x) / φ t x)) := by
    field_simp [ne_of_gt hφpos]
    nlinarith
  dsimp only [D] at a3U mD ab7
  rw [mD] at ab7
  nlinarith
theorem wn2 [T2Space M]
    (hC : kD.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) (φ : ℝ → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    (hφ : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ t) U)
    (evv : Jb ℝ (fun s => φ s x) t)
    (hφpos : 0 < φ t x)
    (m5 : ∀ v : Qa (𝓡 n) x, 0 ≤ (F.connection t).e4 x v v)
    (hmax : IsLocalMax (fun y => φ t y * (F.connection t).aF y) x) :
    deriv (fun s => φ s x * (F.connection s).aF x) t ≤
      2 * (F.connection t).aF x *
        (φ t x * (F.connection t).aF x) +
      (F.connection t).aF x *
        (deriv (fun s => φ s x) t - (F.connection t).laplacian (φ t) x +
          2 * (F.metric t).inner x ((F.connection t).gradient (φ t) x)
            ((F.connection t).gradient (φ t) x) / φ t x) := by
  obtain ⟨f, hf, heq⟩ := Poincare.Manifold.cXY hU hφ hx
  let ψ : ℝ → M → ℝ := fun s y => φ s y + f y - φ t y
  have hψ : ψ t = f := by
    funext y
    dsimp only [ψ]
    ring
  have hψx (s : ℝ) : ψ s x = φ s x := by
    dsimp only [ψ]
    rw [heq.self_of_nhds]
    ring
  have hlocal : IsLocalMax
      (fun y => ψ t y * (F.connection t).aF y) x := by
    apply hmax.congr
    filter_upwards [heq] with y hy
    rw [hψ, hy]
  have oR : (F.connection t).gradient f x = (F.connection t).gradient (φ t) x := by
    unfold aO.gradient
    rw [Poincare.aMc heq]
  have h := F.wn1 hC ht x ψ
    (by simpa only [hψ] using hf)
    (by simpa only [hψx] using evv)
    (by simpa only [hψx] using hφpos) m5 hlocal
  simpa only [hψx, hψ, oR,
    (F.connection t).aUf heq] using h
theorem wnX [T2Space M]
    (hC : kD.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) (φ : ℝ → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    (hφ : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ t) U)
    (evv : Jb ℝ (fun s => φ s x) t)
    (hφpos : 0 < φ t x)
    (m5 : ∀ v : Qa (𝓡 n) x, 0 ≤ (F.connection t).e4 x v v)
    (hmax : IsLocalMax (fun y => φ t y * (F.connection t).aF y) x)
    {Q A : ℝ} (hQ : (F.connection t).aF x ≤ Q) (hA : 0 ≤ A)
    (aix : deriv (fun s => φ s x) t - (F.connection t).laplacian (φ t) x +
      2 * (F.metric t).inner x ((F.connection t).gradient (φ t) x)
        ((F.connection t).gradient (φ t) x) / φ t x ≤ A) :
    deriv (fun s => φ s x * (F.connection s).aF x) t ≤
      2 * Q * (φ t x * (F.connection t).aF x) + Q * A := by
  have hR : 0 ≤ (F.connection t).aF x :=
    Finset.sum_nonneg (fun _ _ => m5 _)
  apply (F.wn2
    hC ht x φ hU hx hφ evv hφpos m5 hmax).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num))
      (mul_nonneg hφpos.le hR)
  · exact (mul_le_mul_of_nonneg_left aix hR).trans
      (mul_le_mul_of_nonneg_right hQ hA)
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qu M] [BorelSpace M] [T3Space M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem RiemannianMetric.jLO
    (g : RiemannianMetric n M)
    (e : Qv (Qb ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {s : Set (Qb ℝ (Fin n))} (hs : Qr s)
    (hse : s ⊆ e.source) {f : M → ℝ} (hf : Qi f e.target) :
    (∫ y in e '' s, f y ∂g.e6) =
      ∫ x in s, f (e x) * g.zR e x := by
  have hmap := g.dxu e he hei
  have hc : Qi (fun x => f (e x)) e.source :=
    hf.comp e.continuousOn e.mapsTo
  have hm : AEStronglyMeasurable (fun x => f (e x))
      ((g.e6.restrict e.target).map e.symm) := by
    rw [hmap]
    exact hc.aestronglyMeasurable e.open_source.measurableSet
  have hi := setIntegral_map hs hm
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
  have hset : e.symm ⁻¹' s ∩ e.target = e '' s := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, hy.1, e.right_inv hy.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa only [mem_preimage, e.left_inv (hse hx)], e.map_source (hse hx)⟩
  have hid : (∫ y in e.symm ⁻¹' s, f (e (e.symm y))
      ∂g.e6.restrict e.target) =
      ∫ y in e '' s, f y ∂g.e6 := by
    calc
      _ = ∫ y in e.symm ⁻¹' s, f y ∂g.e6.restrict e.target := by
        apply integral_congr_ae
        apply ae_restrict_of_ae
        filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
        exact congrArg f (e.right_inv hy)
      _ = _ := by rw [Measure.restrict_restrict' e.open_target.measurableSet, hset]
  rw [hid, hmap, Measure.restrict_restrict hs, inter_eq_left.mpr hse] at hi
  rw [← hi]
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qi (g.zR e) s := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds (hse hx)))
      (hD.mfderiv_injective (hse hx))).1.continuousAt.continuousWithinAt
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (μ := volume) (f := fun x => ENNReal.ofReal (g.zR e x))
    (s := s)
    ((ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable hs)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => f (e x)) hs]
  apply setIntegral_congr_fun hs
  intro x hx
  simp [RiemannianMetric.zR, Real.sqrt_nonneg,
    smul_eq_mul, mul_comm]
theorem RiemannianMetric.wnx
    (g : RiemannianMetric n M)
    (e : Qv (Qb ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {s : Set (Qb ℝ (Fin n))} (hs : Qr s)
    (hse : s ⊆ e.source) :
    (g.e6 (e '' s)).toReal = ∫ x in s, g.zR e x := by
  simpa [integral_const, Measure.real, smul_eq_mul] using
    g.jLO e he hei hs hse
      (f := fun _ => 1) continuousOn_const
theorem bY.wny
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (hD : (F.connection t).adt)
    (e : Qv (Qb ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K L : Set (Qb ℝ (Fin n))}
    (hK : Qr K) (hL : Qy L) (hKL : K ⊆ L)
    (hLe : L ⊆ e.source) :
    Qs (fun s => ((F.metric s).e6 (e '' K)).toReal)
      (-(∫ y in e '' K, (F.connection t).aF y
        ∂(F.metric t).e6)) t := by
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hd := F.wnn ht hD e hK hL hKL
    (fun x hx => he.contMDiffAt (e.open_source.mem_nhds (hLe hx)))
    (fun x hx => heD.mfderiv_injective (hLe hx))
  have hfun : (fun s => ((F.metric s).e6 (e '' K)).toReal) =
      (fun s => ∫ x in K, (F.metric s).zR e x) := by
    funext s
    exact (F.metric s).wnx
      e he hei hK (hKL.trans hLe)
  rw [hfun]
  convert hd using 1
  rw [(F.metric t).jLO e he hei
    hK (hKL.trans hLe) hD.atH.continuous.continuousOn]
  simp only [neg_mul, integral_neg]
end PoincareMT
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem vPz
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (Y Z : (y : M) → Qa (𝓡 n) y)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (F.connection t).e4 y (Y y) (Z y)) x := by
  let c := extChartAt (𝓡 n) x
  have hcx : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have euI : c x ∈ c.target := mem_extChartAt_target x
  have hc : Ql 𝓘(ℝ, Qb ℝ (Fin n)) (𝓡 n) ∞ c.symm (c x) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).contMDiffAt
      (extChartAt_target_mem_nhds' euI)
  have hn : interior J ×ˢ (c.target ∩ c.symm ⁻¹' U) ∈ 𝓝 (t, c x) :=
    prod_mem_nhds (isOpen_interior.mem_nhds ht)
      (Filter.inter_mem (extChartAt_target_mem_nhds' euI)
        (hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa only [hcx] using hx))))
  have hh := (lzM F hU Y Z hY hZ x).contDiffAt hn
  have hs := hh.comp (c x) (contDiffAt_const.prodMk contDiffAt_id)
  rw [contMDiffAt_iff_source]
  rw [(𝓡 n).range_eq_univ, contMDiffWithinAt_univ]
  change Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
    ((fun p : ℝ × Qb ℝ (Fin n) =>
      (F.connection p.1).e4 (c.symm p.2)
        (Y (c.symm p.2)) (Z (c.symm p.2))) ∘ fun z => (t, z)) (c x)
  exact hs.contMDiffAt
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem o33
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (X Y A B C : (x : M) → Qa (𝓡 n) x)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Y) U)
    (hA : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U)
    (hB : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% B) U)
    (hC : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% C) U)
    {x : M} (hx : x ∈ U) :
    let dR := fun
        (A B C E : (y : M) → Qa (𝓡 n) y) (y : M) =>
      D.connection (fun z => D.abO B C E z) y (A y) -
        D.abO
          (fun z => D.connection B z (A z)) C E y -
        D.abO B
          (fun z => D.connection C z (A z)) E y -
        D.abO B C
          (fun z => D.connection E z (A z)) y
    let ddR := fun
        (P Q A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
      D.connection (fun z => dR Q A B C z) y (P y) -
        dR (fun z => D.connection Q z (P z)) A B C y -
        dR Q (fun z => D.connection A z (P z)) B C y -
        dR Q A (fun z => D.connection B z (P z)) C y -
        dR Q A B (fun z => D.connection C z (P z)) y
    ddR X Y A B C x - ddR Y X A B C x =
      D.abO X Y
        (fun z => D.abO A B C z) x -
      D.abO
        (fun z => D.abO X Y A z) B C x -
      D.abO A
        (fun z => D.abO X Y B z) C x -
      D.abO A B
        (fun z => D.abO X Y C z) x := by
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y =>
    D.connection Q y (P y)
  let L := VectorField.mlieBracket (𝓡 n) (M := M)
  let R := fun (P Q E : (y : M) → Qa (𝓡 n) y) y =>
    D.abO P Q E y
  let K := fun (P E F G : (y : M) → Qa (𝓡 n) y) y =>
    N P (R E F G) y - R (N P E) F G y -
      R E (N P F) G y - R E F (N P G) y
  let S := fun E : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% E) U
  have hmd (E : (y : M) → Qa (𝓡 n) y) (hE : S E)
      {y : M} (hy : y ∈ U) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) (T% E) y :=
    (hE.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (E F : (y : M) → Qa (𝓡 n) y)
      (hE : S E) (hF : S F) : S (N E F) :=
    D.baN hU E F hE hF
  have hL (E F : (y : M) → Qa (𝓡 n) y)
      (hE : S E) (hF : S F) : S (L E F) := by
    intro y hy
    exact ((hE.contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (hF.contMDiffAt (hU.mem_nhds hy)) (m := ⊤) (n := ⊤) (by simp)).contMDiffWithinAt
  have hR (E F G : (y : M) → Qa (𝓡 n) y)
      (hE : S E) (hF : S F) (hG : S G) : S (R E F G) :=
    ((hN E _ hE (hN F G hF hG)).sub_section
      (hN F _ hF (hN E G hE hG))).sub_section
        (hN _ G (hL E F hE hF) hG)
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have hsub (E F : (y : M) → Qa (𝓡 n) y)
      (hE : S E) (hF : S F) (v : Qa (𝓡 n) x) :
      D.connection (E - F) x v = D.connection E x v - D.connection F x v := by
    have heq := congrArg (fun C => C v)
      (hc.add (hmd _ (hE.sub_section hF) hx) (hmd F hF hx))
    rw [sub_add_cancel] at heq
    exact eq_sub_iff_add_eq.mpr heq.symm
  have o9 (P Q E F G : (y : M) → Qa (𝓡 n) y)
      (hQ : S Q) (hE : S E) (hF : S F) (hG : S G) :
      N P (K Q E F G) x =
        N P (N Q (R E F G)) x - N P (R (N Q E) F G) x -
          N P (R E (N Q F) G) x - N P (R E F (N Q G)) x := by
    have h₀ := hN Q _ hQ (hR E F G hE hF hG)
    have h₁ := hR _ F G (hN Q E hQ hE) hF hG
    have h₂ := hR E _ G hE (hN Q F hQ hF) hG
    have h₃ := hR E F _ hE hF (hN Q G hQ hG)
    change D.connection
      (((N Q (R E F G) - R (N Q E) F G) - R E (N Q F) G) -
        R E F (N Q G)) x (P x) = _
    rw [hsub _ _ ((h₀.sub_section h₁).sub_section h₂) h₃,
      hsub _ _ (h₀.sub_section h₁) h₂, hsub _ _ h₀ h₁]
  obtain ⟨T, hT⟩ := cmH D x
  have heval (E F G : (y : M) → Qa (𝓡 n) y)
      (hE : S E) (hF : S F) (hG : S G) :
      R E F G x = T (E x) (F x) (G x) :=
    ((hT (E x) (F x) (G x)).trans
      (bSd D hU E F G hE hF hG hx)).symm
  have hinner (E : (y : M) → Qa (𝓡 n) y) :
      R X Y E x = N X (N Y E) x - N Y (N X E) x - N (L X Y) E x := rfl
  have htors : N X Y x - N Y X x = L X Y x :=
    (D.connection.torsion_eq_zero_iff.mp D.aTg)
      (hmd X hX hx) (hmd Y hY hx)
  have hdir (E : (y : M) → Qa (𝓡 n) y) :
      N (N X Y) E x = N (N Y X) E x + N (L X Y) E x := by
    have hxy : N X Y x = N Y X x + L X Y x := by
      rw [← htors]
      module
    change D.connection E x (N X Y x) =
      D.connection E x (N Y X x) + D.connection E x (L X Y x)
    rw [hxy, map_add]
  change
    (N X (K Y A B C) x - K (N X Y) A B C x - K Y (N X A) B C x -
      K Y A (N X B) C x - K Y A B (N X C) x) -
    (N Y (K X A B C) x - K (N Y X) A B C x - K X (N Y A) B C x -
      K X A (N Y B) C x - K X A B (N Y C) x) =
    R X Y (R A B C) x - R (R X Y A) B C x -
      R A (R X Y B) C x - R A B (R X Y C) x
  rw [o9 X Y A B C hY hA hB hC, o9 Y X A B C hX hA hB hC]
  dsimp only [K]
  rw [hinner (R A B C),
    heval (R X Y A) B C (hR X Y A hX hY hA) hB hC,
    heval A (R X Y B) C hA (hR X Y B hX hY hB) hC,
    heval A B (R X Y C) hA hB (hR X Y C hX hY hC),
    hinner A, hinner B, hinner C]
  simp (disch := solve_by_elim [hN, hL, hR]) only
    [heval, hdir, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply]
  module
theorem o4c
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (P Q : (y : M) → Qa (𝓡 n) y)
    (Z : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
    (hP : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% P) U)
    (hQ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Q) U)
    (hZ : ∀ j, Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (Z j)) U)
    {x : M} (hx : x ∈ U) :
    arL D (k + 2) (Fin.cons P (Fin.cons Q Z)) x -
      arL D (k + 2) (Fin.cons Q (Fin.cons P Z)) x =
      D.abO P Q (arL D k Z) x -
        ∑ j : Fin (k + 3), arL D k
          (Function.update Z j (fun y => D.abO P Q (Z j) y)) x := by
  classical
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let N := fun (A B : (y : M) → Qa (𝓡 n) y) y =>
    D.connection B y (A y)
  let L := VectorField.mlieBracket (𝓡 n) (M := M)
  let R := fun (A B C : (y : M) → Qa (𝓡 n) y) y =>
    D.abO A B C y
  let K := arL D
  let S := fun A : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U
  have hmd (A : (y : M) → Qa (𝓡 n) y) (hA : S A) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) (T% A) x :=
    (hA.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hN (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  have hL (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) : S (L A B) := by
    intro y hy
    exact ((hA.contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (hB.contMDiffAt (hU.mem_nhds hy)) (m := ⊤) (n := ⊤) (by simp)).contMDiffWithinAt
  have hR (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (R A B C) :=
    ((hN A _ hA (hN B C hB hC)).sub_section
      (hN B _ hB (hN A C hA hC))).sub_section
        (hN _ C (hL A B hA hB) hC)
  have hup (V : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hV : ∀ j, S (V j)) (j : Fin (k + 3))
      (A : (y : M) → Qa (𝓡 n) y) (hA : S A) :
      ∀ i, S (Function.update V j A i) := by
    intro i
    by_cases hij : i = j
    · subst i
      simpa only [Function.update_self] using hA
    · simpa only [Function.update_of_ne hij] using hV i
  have hK (V : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hV : ∀ j, S (V j)) : S (K k V) :=
    cBg D hU k V hV
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have hsub (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (v : Qa (𝓡 n) x) :
      D.connection (A - B) x v = D.connection A x v - D.connection B x v := by
    have hh := congrArg (fun C => C v)
      (hc.add (hmd _ (hA.sub_section hB)) (hmd B hB))
    rw [sub_add_cancel] at hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  have cIV (V : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hV : ∀ j, S (V j)) (v : Qa (𝓡 n) x) :
      D.connection (fun y => ∑ j, V j y) x v = ∑ j, D.connection (V j) x v := by
    have aux (s : Finset (Fin (k + 3))) :
        D.connection (fun y => ∑ j ∈ s, V j y) x v =
          ∑ j ∈ s, D.connection (V j) x v := by
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          change D.connection 0 x v = 0
          rw [hc.zero, zero_apply]
      | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          change D.connection (V j + fun y => ∑ l ∈ s, V l y) x v = _
          rw [hc.add (hmd _ (hV j))
            (MDifferentiableAt.sum_section fun l _ => hmd _ (hV l)), add_apply, ih]
    exact aux Finset.univ
  have hsucc (r : ℕ) (A : (y : M) → Qa (𝓡 n) y)
      (V : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) :
      K (r + 1) (Fin.cons A V) =
        N A (K r V) - fun y => ∑ j, K r (Function.update V j (N A (V j))) y := by
    funext y
    simp only [K, arL,
      Fin.tail_cons, Fin.cons_zero, Fin.cons_succ, N, Pi.sub_apply]
  have o9 (A B : (y : M) → Qa (𝓡 n) y) (hB : S B) :
      N A (K (k + 1) (Fin.cons B Z)) x =
        N A (N B (K k Z)) x -
          ∑ j, N A (K k (Function.update Z j (N B (Z j)))) x := by
    rw [hsucc]
    change D.connection (N B (K k Z) -
      (fun y => ∑ j, K k (Function.update Z j (N B (Z j))) y)) x (A x) = _
    have hh (j : Fin (k + 3)) : S (K k (Function.update Z j (N B (Z j)))) :=
      hK _ (hup Z hZ j _ (hN B _ hB (hZ j)))
    rw [hsub _ _ (hN B _ hB (hK Z hZ)) (ContMDiffOn.sum_section (fun j _ => hh j)),
      cIV _ hh]
  have hexpand (A B : (y : M) → Qa (𝓡 n) y)
      (hB : S B) :
      K (k + 2) (Fin.cons A (Fin.cons B Z)) x =
        N A (N B (K k Z)) x -
          (∑ j, N A (K k (Function.update Z j (N B (Z j)))) x) -
          N (N A B) (K k Z) x +
          (∑ j, K k (Function.update Z j (N (N A B) (Z j))) x) -
          (∑ j, N B (K k (Function.update Z j (N A (Z j)))) x) +
          ∑ j, ∑ l, K k (Function.update (Function.update Z j (N A (Z j))) l
            (N B (Function.update Z j (N A (Z j)) l))) x := by
    rw [hsucc (k + 1)]
    simp only [Pi.sub_apply]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ← Fin.cons_update]
    rw [o9 A B hB]
    simp only [hsucc, Pi.sub_apply, Finset.sum_sub_distrib]
    abel
  have aEM :
      (∑ j, ∑ l, K k (Function.update (Function.update Z j (N P (Z j))) l
        (N Q (Function.update Z j (N P (Z j)) l))) x) -
      (∑ j, ∑ l, K k (Function.update (Function.update Z j (N Q (Z j))) l
        (N P (Function.update Z j (N Q (Z j)) l))) x) =
      ∑ j, (K k (Function.update Z j (N Q (N P (Z j)))) x -
        K k (Function.update Z j (N P (N Q (Z j)))) x) := by
    rw [Finset.sum_comm (f := fun j l => K k
      (Function.update (Function.update Z j (N Q (Z j))) l
        (N P (Function.update Z j (N Q (Z j)) l))) x)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp only [Function.update_self, Function.update_idem]
    · intro l _ hlj
      rw [Function.update_of_ne hlj, Function.update_of_ne (Ne.symm hlj),
        Function.update_comm (Ne.symm hlj)]
      exact sub_self _
    · simp
  obtain ⟨T, hT⟩ := cR1 D k x
  have heval (j : Fin (k + 3)) (A : (y : M) → Qa (𝓡 n) y) (hA : S A) :
      K k (Function.update Z j A) x = T (Function.update (fun l => Z l x) j (A x)) := by
    change arL D k (Function.update Z j A) x = _
    rw [← hT hU _ (hup Z hZ j A hA) hx]
    congr 1
    funext l
    by_cases hlj : l = j
    · subst l
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hlj]
  have htors : N P Q x - N Q P x = L P Q x :=
    (D.connection.torsion_eq_zero_iff.mp D.aTg) (hmd P hP) (hmd Q hQ)
  have hdir (A : (y : M) → Qa (𝓡 n) y) :
      N (N P Q) A x - N (N Q P) A x = N (L P Q) A x := by
    change D.connection A x (N P Q x) - D.connection A x (N Q P x) =
      D.connection A x (L P Q x)
    rw [← map_sub, htors]
  have kq (A : (y : M) → Qa (𝓡 n) y) :
      R P Q A x = N P (N Q A) x - N Q (N P A) x - N (L P Q) A x := rfl
  have aFt (j : Fin (k + 3)) :
      K k (Function.update Z j (N (N P Q) (Z j))) x -
        K k (Function.update Z j (N (N Q P) (Z j))) x +
        (K k (Function.update Z j (N Q (N P (Z j)))) x -
          K k (Function.update Z j (N P (N Q (Z j)))) x) =
      -K k (Function.update Z j (R P Q (Z j))) x := by
    rw [heval j _ (hN _ _ (hN _ _ hP hQ) (hZ j)),
      heval j _ (hN _ _ (hN _ _ hQ hP) (hZ j)),
      heval j _ (hN _ _ hQ (hN _ _ hP (hZ j))),
      heval j _ (hN _ _ hP (hN _ _ hQ (hZ j))),
      heval j _ (hR _ _ _ hP hQ (hZ j))]
    rw [← T.map_update_sub, hdir, kq, T.map_update_sub, T.map_update_sub]
    abel
  change K (k + 2) (Fin.cons P (Fin.cons Q Z)) x -
    K (k + 2) (Fin.cons Q (Fin.cons P Z)) x =
      R P Q (K k Z) x - ∑ j, K k (Function.update Z j (R P Q (Z j))) x
  rw [hexpand P Q hQ, hexpand Q P hP, kq]
  have ikH := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun j _ => aFt j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at ikH
  simp only [Finset.sum_sub_distrib] at aEM
  have hd := hdir (K k Z)
  linear_combination (norm := module) aEM + ikH - hd
theorem vQb
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (A P Q : (y : M) → Qa (𝓡 n) y)
    (Z : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
    (hA : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U)
    (hP : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% P) U)
    (hQ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Q) U)
    (hZ : ∀ j, Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (Z j)) U)
    {x : M} (hx : x ∈ U) :
    arL D (k + 3)
        (Fin.cons A (Fin.cons P (Fin.cons Q Z))) x -
      arL D (k + 3)
        (Fin.cons A (Fin.cons Q (Fin.cons P Z))) x =
      D.abO P Q
        (arL D (k + 1) (Fin.cons A Z)) x -
      (∑ j : Fin (k + 3), arL D (k + 1)
        (Fin.cons A (Function.update Z j (fun y => D.abO P Q (Z j) y))) x) +
      arL D 1
        ![A, P, Q, arL D k Z] x -
      ∑ j : Fin (k + 3), arL D k
        (Function.update Z j (arL D 1 ![A, P, Q, Z j])) x := by
  classical
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let N := fun (B C : (y : M) → Qa (𝓡 n) y) y => D.connection C y (B y)
  let R := fun (B C E : (y : M) → Qa (𝓡 n) y) y => D.abO B C E y
  let K := arL D
  let G := fun (B C E V : (y : M) → Qa (𝓡 n) y) => K 1 ![B, C, E, V]
  let S := fun B : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% B) U
  let E := fun (B C : (y : M) → Qa (𝓡 n) y)
      (V : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) y =>
    R B C (K k V) y - ∑ j, K k (Function.update V j (R B C (V j))) y
  have hcons {r : ℕ} (B : (y : M) → Qa (𝓡 n) y)
      (V : Fin r → (y : M) → Qa (𝓡 n) y) (hB : S B) (hV : ∀ j, S (V j)) :
      ∀ j : Fin (r + 1), S ((Fin.cons B V :
        Fin (r + 1) → (y : M) → Qa (𝓡 n) y) j) := by
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa only [Fin.cons_zero] using hB
    · simpa only [Fin.cons_succ] using hV l
  have hup {r : ℕ} (V : Fin r → (y : M) → Qa (𝓡 n) y)
      (hV : ∀ j, S (V j)) (j : Fin r)
      (B : (y : M) → Qa (𝓡 n) y) (hB : S B) : ∀ l, S (Function.update V j B l) := by
    intro l
    by_cases hlj : l = j
    · subst l
      simpa only [Function.update_self] using hB
    · simpa only [Function.update_of_ne hlj] using hV l
  have hK (r : ℕ) (V : Fin (r + 3) → (y : M) → Qa (𝓡 n) y)
      (hV : ∀ j, S (V j)) : S (K r V) :=
    cBg D hU r V hV
  have hN (B C : (y : M) → Qa (𝓡 n) y) (hB : S B) (hC : S C) : S (N B C) :=
    D.baN hU B C hB hC
  have hR (B C V : (y : M) → Qa (𝓡 n) y)
      (hB : S B) (hC : S C) (hV : S V) : S (R B C V) :=
    hK 0 ![B, C, V] (hcons B _ hB (hcons C _ hC (hcons V _ hV (fun j => Fin.elim0 j))))
  have hG (B C V W : (y : M) → Qa (𝓡 n) y)
      (hB : S B) (hC : S C) (hV : S V) (hW : S W) : S (G B C V W) :=
    hK 1 ![B, C, V, W]
      (hcons B _ hB (hcons C _ hC (hcons V _ hV (hcons W _ hW (fun j => Fin.elim0 j)))))
  have hE (B C : (y : M) → Qa (𝓡 n) y)
      (V : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hB : S B) (hC : S C) (hV : ∀ j, S (V j)) : S (E B C V) :=
    (hR B C _ hB hC (hK k V hV)).sub_section
      (ContMDiffOn.sum_section (fun j _ => hK k _ (hup V hV j _ (hR B C _ hB hC (hV j)))))
  have hmd (B : (y : M) → Qa (𝓡 n) y) (hB : S B) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) (T% B) x :=
    (hB.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have hsub (B C : (y : M) → Qa (𝓡 n) y) (hB : S B) (hC : S C) :
      N A (B - C) x = N A B x - N A C x := by
    have hh := congrArg (fun f => f (A x)) (hc.add (hmd _ (hB.sub_section hC)) (hmd C hC))
    rw [sub_add_cancel] at hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  have cIV (V : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hV : ∀ j, S (V j)) : N A (fun y => ∑ j, V j y) x = ∑ j, N A (V j) x := by
    have aux (s : Finset (Fin (k + 3))) :
        D.connection (fun y => ∑ j ∈ s, V j y) x (A x) =
          ∑ j ∈ s, D.connection (V j) x (A x) := by
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          change D.connection 0 x (A x) = 0
          rw [hc.zero, zero_apply]
      | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          change D.connection (V j + fun y => ∑ l ∈ s, V l y) x (A x) = _
          rw [hc.add (hmd _ (hV j))
            (MDifferentiableAt.sum_section fun l _ => hmd _ (hV l)), add_apply, ih]
    exact aux Finset.univ
  have hsucc (r : ℕ) (B : (y : M) → Qa (𝓡 n) y)
      (V : Fin (r + 3) → (y : M) → Qa (𝓡 n) y) :
      K (r + 1) (Fin.cons B V) = N B (K r V) -
        fun y => ∑ j, K r (Function.update V j (N B (V j))) y := by
    funext y
    simp only [K, arL,
      Fin.tail_cons, Fin.cons_zero, Fin.cons_succ, N, Pi.sub_apply]
  have fO (B C V : (y : M) → Qa (𝓡 n) y) :
      G A B C V x = N A (R B C V) x - R (N A B) C V x -
        R B (N A C) V x - R B C (N A V) x := by
    simp [G, K, arL, Fin.sum_univ_succ, N, R]
    abel
  have hcomm (B C : (y : M) → Qa (𝓡 n) y)
      (V : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hB : S B) (hC : S C) (hV : ∀ j, S (V j)) {y : M} (hy : y ∈ U) :
      K (k + 2) (Fin.cons B (Fin.cons C V)) y -
        K (k + 2) (Fin.cons C (Fin.cons B V)) y = E B C V y :=
    o4c D hU k B C V hB hC hV hy
  have hNE :
      N A (K (k + 2) (Fin.cons P (Fin.cons Q Z))) x -
        N A (K (k + 2) (Fin.cons Q (Fin.cons P Z))) x = N A (E P Q Z) x := by
    have hPQ := hK (k + 2) _ (hcons P _ hP (hcons Q Z hQ hZ))
    have hQP := hK (k + 2) _ (hcons Q _ hQ (hcons P Z hP hZ))
    have hh := congrArg (fun f => f (A x))
      ((D.connection.isCovariantDerivativeOn (s := U)).congr_of_eqOn
        (hmd _ (hPQ.sub_section hQP)) (hmd _ (hE P Q Z hP hQ hZ))
        (hU.mem_nhds hx) (fun y hy => hcomm P Q Z hP hQ hZ hy))
    change N A (K (k + 2) (Fin.cons P (Fin.cons Q Z)) -
      K (k + 2) (Fin.cons Q (Fin.cons P Z))) x = N A (E P Q Z) x at hh
    rw [hsub _ _ hPQ hQP] at hh
    exact hh
  have fdQ : N A (E P Q Z) x = N A (R P Q (K k Z)) x -
      ∑ j, N A (K k (Function.update Z j (R P Q (Z j)))) x := by
    change N A (R P Q (K k Z) -
      (fun y => ∑ j, K k (Function.update Z j (R P Q (Z j))) y)) x = _
    have hh (j : Fin (k + 3)) : S (K k (Function.update Z j (R P Q (Z j)))) :=
      hK k _ (hup Z hZ j _ (hR P Q _ hP hQ (hZ j)))
    rw [hsub _ _ (hR P Q _ hP hQ (hK k Z hZ))
      (ContMDiffOn.sum_section fun j _ => hh j), cIV _ hh]
  have apq (B C : (y : M) → Qa (𝓡 n) y) :
      K (k + 3) (Fin.cons A (Fin.cons B (Fin.cons C Z))) x =
        N A (K (k + 2) (Fin.cons B (Fin.cons C Z))) x -
        K (k + 2) (Fin.cons (N A B) (Fin.cons C Z)) x -
        K (k + 2) (Fin.cons B (Fin.cons (N A C) Z)) x -
        ∑ j, K (k + 2) (Fin.cons B (Fin.cons C (Function.update Z j (N A (Z j))))) x := by
    rw [hsucc (k + 2)]
    simp only [Pi.sub_apply]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
    abel
  have hleft :
      K (k + 3) (Fin.cons A (Fin.cons P (Fin.cons Q Z))) x -
        K (k + 3) (Fin.cons A (Fin.cons Q (Fin.cons P Z))) x =
      N A (E P Q Z) x - E (N A P) Q Z x - E P (N A Q) Z x -
        ∑ j, E P Q (Function.update Z j (N A (Z j))) x := by
    calc
      _ = (N A (K (k + 2) (Fin.cons P (Fin.cons Q Z))) x -
          N A (K (k + 2) (Fin.cons Q (Fin.cons P Z))) x) -
          (K (k + 2) (Fin.cons (N A P) (Fin.cons Q Z)) x -
            K (k + 2) (Fin.cons Q (Fin.cons (N A P) Z)) x) -
          (K (k + 2) (Fin.cons P (Fin.cons (N A Q) Z)) x -
            K (k + 2) (Fin.cons (N A Q) (Fin.cons P Z)) x) -
          ∑ j, (K (k + 2) (Fin.cons P (Fin.cons Q (Function.update Z j (N A (Z j))))) x -
            K (k + 2) (Fin.cons Q (Fin.cons P (Function.update Z j (N A (Z j))))) x) := by
        rw [apq P Q, apq Q P]
        simp only [Finset.sum_sub_distrib]
        abel
      _ = _ := by
        rw [hNE, hcomm _ _ _ (hN A P hA hP) hQ hZ hx,
          hcomm _ _ _ hP (hN A Q hA hQ) hZ hx]
        congr 1
        exact Finset.sum_congr rfl (fun j _ =>
          hcomm P Q _ hP hQ (hup Z hZ j _ (hN A _ hA (hZ j))) hx)
  rw [fdQ] at hleft
  dsimp only [E] at hleft
  simp only [Finset.sum_sub_distrib] at hleft
  have hderiv (V : Fin (k + 3) → (y : M) → Qa (𝓡 n) y) :
      N A (K k V) x = K (k + 1) (Fin.cons A V) x +
        ∑ j, K k (Function.update V j (N A (V j))) x := by
    rw [hsucc]
    change N A (K k V) x = (N A (K k V) x - _) + _
    abel
  have vQf :
      (∑ j, N A (K k (Function.update Z j (R P Q (Z j)))) x) =
      (∑ j, K (k + 1) (Fin.cons A (Function.update Z j (R P Q (Z j)))) x) +
        ∑ j, ∑ l, K k (Function.update (Function.update Z j (R P Q (Z j))) l
          (N A (Function.update Z j (R P Q (Z j)) l))) x := by
    simp only [hderiv, Finset.sum_add_distrib]
  have aEM :
      (∑ j, ∑ l, K k (Function.update (Function.update Z j (N A (Z j))) l
        (R P Q (Function.update Z j (N A (Z j)) l))) x) -
      (∑ j, ∑ l, K k (Function.update (Function.update Z j (R P Q (Z j))) l
        (N A (Function.update Z j (R P Q (Z j)) l))) x) =
      ∑ j, (K k (Function.update Z j (R P Q (N A (Z j)))) x -
        K k (Function.update Z j (N A (R P Q (Z j)))) x) := by
    rw [Finset.sum_comm (f := fun j l => K k
      (Function.update (Function.update Z j (R P Q (Z j))) l
        (N A (Function.update Z j (R P Q (Z j)) l))) x)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp only [Function.update_self, Function.update_idem]
    · intro l _ hlj
      rw [Function.update_of_ne hlj, Function.update_of_ne (Ne.symm hlj),
        Function.update_comm (Ne.symm hlj)]
      exact sub_self _
    · simp
  obtain ⟨T, hT⟩ := cR1 D k x
  have ikI (j : Fin (k + 3)) (B : (y : M) → Qa (𝓡 n) y) (hB : S B) :
      K k (Function.update Z j B) x = T (Function.update (fun l => Z l x) j (B x)) := by
    change arL D k (Function.update Z j B) x = _
    rw [← hT hU _ (hup Z hZ j B hB) hx]
    congr 1
    funext l
    by_cases hlj : l = j
    · subst l
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hlj]
  have aFt (j : Fin (k + 3)) :
      K k (Function.update Z j (R (N A P) Q (Z j))) x +
        K k (Function.update Z j (R P (N A Q) (Z j))) x +
        (K k (Function.update Z j (R P Q (N A (Z j)))) x -
          K k (Function.update Z j (N A (R P Q (Z j)))) x) =
        -K k (Function.update Z j (G A P Q (Z j))) x := by
    rw [ikI j _ (hR _ Q _ (hN A P hA hP) hQ (hZ j)),
      ikI j _ (hR P _ _ hP (hN A Q hA hQ) (hZ j)),
      ikI j _ (hR P Q _ hP hQ (hN A _ hA (hZ j))),
      ikI j _ (hN A _ hA (hR P Q _ hP hQ (hZ j))),
      ikI j _ (hG A P Q _ hA hP hQ (hZ j))]
    rw [fO, T.map_update_sub, T.map_update_sub, T.map_update_sub]
    abel
  obtain ⟨B, hB⟩ := cmH D x
  have ly9 (V W F : (y : M) → Qa (𝓡 n) y)
      (hV : S V) (hW : S W) (hF : S F) : R V W F x = B (V x) (W x) (F x) :=
    ((hB (V x) (W x) (F x)).trans
      (bSd D hU V W F hV hW hF hx)).symm
  have jy6 : R P Q (K (k + 1) (Fin.cons A Z)) x = R P Q (N A (K k Z)) x -
      ∑ j, R P Q (K k (Function.update Z j (N A (Z j)))) x := by
    rw [ly9 _ _ _ hP hQ (hK (k + 1) _ (hcons A Z hA hZ)),
      ly9 _ _ _ hP hQ (hN A _ hA (hK k Z hZ)), hsucc]
    change B (P x) (Q x) (N A (K k Z) x -
      ∑ j, K k (Function.update Z j (N A (Z j))) x) = _
    rw [map_sub, map_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ =>
      (ly9 P Q _ hP hQ (hK k _ (hup Z hZ j _ (hN A _ hA (hZ j))))).symm)
  have eRn : N A (R P Q (K k Z)) x - R (N A P) Q (K k Z) x -
      R P (N A Q) (K k Z) x - (∑ j, R P Q (K k (Function.update Z j (N A (Z j)))) x) =
      R P Q (K (k + 1) (Fin.cons A Z)) x + G A P Q (K k Z) x := by
    rw [jy6, fO]
    abel
  have ikH := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun j _ => aFt j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at ikH
  simp only [Finset.sum_sub_distrib] at aEM
  change K (k + 3) (Fin.cons A (Fin.cons P (Fin.cons Q Z))) x -
    K (k + 3) (Fin.cons A (Fin.cons Q (Fin.cons P Z))) x =
      R P Q (K (k + 1) (Fin.cons A Z)) x -
      (∑ j, K (k + 1) (Fin.cons A (Function.update Z j (R P Q (Z j)))) x) +
      G A P Q (K k Z) x - ∑ j, K k (Function.update Z j (G A P Q (Z j))) x
  linear_combination (norm := module) hleft + eRn - vQf + aEM + ikH
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Set
universe u v
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem jG9
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (P Q B C : (x : M) → Qa (𝓡 n) x)
    (hP : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% P) U)
    (hQ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Q) U)
    (hB : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% B) U)
    (hC : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% C) U)
    {x : M} (hx : x ∈ U)
    {ι : Type v} [Fintype ι]
    (b : Module.Basis ι ℝ (Qa (𝓡 n) x)) :
    let dR := fun
        (A B C E : (y : M) → Qa (𝓡 n) y) (y : M) =>
      D.connection (fun z => D.abO B C E z) y (A y) -
        D.abO
          (fun z => D.connection B z (A z)) C E y -
        D.abO B
          (fun z => D.connection C z (A z)) E y -
        D.abO B C
          (fun z => D.connection E z (A z)) y
    let a4r := fun
        (A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
      mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
        D.e4 y (D.connection B y (A y)) (C y) -
        D.e4 y (B y) (D.connection C y (A y))
    let ddR := fun
        (P Q A B C : (y : M) → Qa (𝓡 n) y) (y : M) =>
      D.connection (fun z => dR Q A B C z) y (P y) -
        dR (fun z => D.connection Q z (P z)) A B C y -
        dR Q (fun z => D.connection A z (P z)) B C y -
        dR Q A (fun z => D.connection B z (P z)) C y -
        dR Q A B (fun z => D.connection C z (P z)) y
    let bPF := fun
        (P Q A B : (y : M) → Qa (𝓡 n) y) (y : M) =>
      mvfderiv (𝓡 n) (fun z => a4r Q A B z) y (P y) -
        a4r (fun z => D.connection Q z (P z)) A B y -
        a4r Q (fun z => D.connection A z (P z)) B y -
        a4r Q A (fun z => D.connection B z (P z)) y
    bPF P Q B C x =
      ∑ i, b.repr
        (ddR P Q (FiberBundle.extend (Qb ℝ (Fin n)) (b i)) B C x) i := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let e := trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b0 := b.map (e.linearEquivAt (R := ℝ) x he)
  let V := U ∩ e.baseSet
  have hV : IsOpen V := hU.inter e.open_baseSet
  have hxV : x ∈ V := ⟨hx, he⟩
  let E := fun i => FiberBundle.extend (Qb ℝ (Fin n)) (b i)
  let θ := e.localFrameCoeff (𝓡 n) b0
  let q := fun (i : ι) (W : (y : M) → Qa (𝓡 n) y) y => θ i y (W y)
  let N := fun (A B : (y : M) → Qa (𝓡 n) y) y =>
    D.connection B y (A y)
  let L := VectorField.mlieBracket (𝓡 n) (M := M)
  let R := fun (A B C : (y : M) → Qa (𝓡 n) y) y =>
    D.abO A B C y
  let K := fun (A B C W : (y : M) → Qa (𝓡 n) y) y =>
    N A (R B C W) y - R (N A B) C W y -
      R B (N A C) W y - R B C (N A W) y
  let H := fun (A B C : (y : M) → Qa (𝓡 n) y) y =>
    mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
      D.e4 y (N A B y) (C y) - D.e4 y (B y) (N A C y)
  let J := fun (P Q A B C : (y : M) → Qa (𝓡 n) y) y =>
    N P (K Q A B C) y - K (N P Q) A B C y -
      K Q (N P A) B C y - K Q A (N P B) C y - K Q A B (N P C) y
  let I2 := fun (P Q A B : (y : M) → Qa (𝓡 n) y) y =>
    mvfderiv (𝓡 n) (H Q A B) y (P y) -
      H (N P Q) A B y - H Q (N P A) B y - H Q A (N P B) y
  let S := fun W : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% W) V
  have hPV : S P := hP.mono inter_subset_left
  have hQV : S Q := hQ.mono inter_subset_left
  have hBV : S B := hB.mono inter_subset_left
  have hCV : S C := hC.mono inter_subset_left
  have hmd (W : (y : M) → Qa (𝓡 n) y) (hW : S W)
      {y : M} (hy : y ∈ V) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) (T% W) y :=
    (hW.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hV A B hA hB
  have hL (A B : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) : S (L A B) := by
    intro y hy
    exact ((hA.contMDiffAt (hV.mem_nhds hy)).mlieBracket_vectorField
      (hB.contMDiffAt (hV.mem_nhds hy)) (m := ⊤) (n := ⊤) (by simp)).contMDiffWithinAt
  have hR (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (R A B C) :=
    ((hN A _ hA (hN B C hB hC)).sub_section
      (hN B _ hB (hN A C hA hC))).sub_section
        (hN _ C (hL A B hA hB) hC)
  have hK (A B C W : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hW : S W) : S (K A B C W) :=
    (((hN A _ hA (hR B C W hB hC hW)).sub_section
      (hR _ C W (hN A B hA hB) hC hW)).sub_section
      (hR B _ W hB (hN A C hA hC) hW)).sub_section
      (hR B C _ hB hC (hN A W hA hW))
  have bXk (i : ι) {y : M} (hy : y ∈ e.baseSet) :
      E i y = e.basisAt b0 hy i := by
    simp only [E, FiberBundle.extend, Bundle.Trivialization.basisAt, b0,
      Module.Basis.map_apply, Bundle.Trivialization.linearEquivAt_apply,
      Bundle.Trivialization.linearEquivAt_symm_apply]
    rfl
  have hE (i : ι) : S (E i) := by
    apply ((e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b0 i).mono
      (inter_subset_right : V ⊆ e.baseSet)).congr
    intro y hy
    change (⟨y, E i y⟩ : Bundle.TotalSpace (Qb ℝ (Fin n))
      (Qa (𝓡 n))) = ⟨y, e.localFrame b0 i y⟩
    rw [bXk i hy.2, e.localFrame_apply_of_mem_baseSet b0 hy.2]
  have dk2 (W : (y : M) → Qa (𝓡 n) y) (i : ι)
      {y : M} (hy : y ∈ e.baseSet) :
      θ i y (W y) = (e.basisAt b0 hy).repr (W y) i :=
    e.localFrameCoeff_apply_of_mem_baseSet b0 hy W i
  have hq (i : ι) (W : (y : M) → Qa (𝓡 n) y) (hW : S W) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q i W) V :=
    contMDiffOn_localFrameCoeff b0 hV inter_subset_right hW i
  have cFY (i : ι) (W : (y : M) → Qa (𝓡 n) y) (hW : S W) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) (q i W) x :=
    ((hq i W hW).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
  have hrec (W : (y : M) → Qa (𝓡 n) y)
      {y : M} (hy : y ∈ V) : W y = ∑ i, q i W y • E i y := by
    simpa only [q, dk2 W _ hy.2, bXk _ hy.2] using
      ((e.basisAt b0 hy.2).sum_repr (W y)).symm
  have ikN (i j : ι) : θ i x (E j x) = if j = i then 1 else 0 := by
    rw [dk2 (E j) i he, bXk j he]
    exact Module.Basis.repr_self_apply _ _ _
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have cIV (W : ι → (y : M) → Qa (𝓡 n) y)
      (hW : ∀ i, Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) (T% (W i)) x)
      (v : Qa (𝓡 n) x) :
      D.connection (fun y => ∑ i, W i y) x v = ∑ i, D.connection (W i) x v := by
    have aux (s : Finset ι) :
        D.connection (fun y => ∑ i ∈ s, W i y) x v =
          ∑ i ∈ s, D.connection (W i) x v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change D.connection 0 x v = 0
        rw [hc.zero, zero_apply]
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change D.connection (W i + fun y => ∑ j ∈ s, W j y) x v = _
        rw [hc.add (hW i) (MDifferentiableAt.sum_section fun j _ => hW j),
          add_apply, ih]
    exact aux Finset.univ
  have erh (f : ι → M → ℝ)
      (hf : ∀ i, Qh (𝓡 n) 𝓘(ℝ, ℝ) (f i) x)
      (v : Qa (𝓡 n) x) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ i, f i y) x ∧
      mvfderiv (𝓡 n) (fun y => ∑ i, f i y) x v =
        ∑ i, mvfderiv (𝓡 n) (f i) x v := by
    have aux (s : Finset ι) :
        Qh (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ i ∈ s, f i y) x ∧
        mvfderiv (𝓡 n) (fun y => ∑ i ∈ s, f i y) x v =
          ∑ i ∈ s, mvfderiv (𝓡 n) (f i) x v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨mdifferentiableAt_const, by rw [mvfderiv_const, zero_apply]⟩
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ⟨(hf i).add ih.1, by
          rw [mvfderiv_fun_add (hf i) ih.1, add_apply, ih.2]⟩
    exact aux Finset.univ
  have hNW (A W : (y : M) → Qa (𝓡 n) y) (hW : S W) :
      N A W x = ∑ j, (q j W x • N A (E j) x +
        mvfderiv (𝓡 n) (q j W) x (A x) • E j x) := by
    have hs (j : ι) : Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
        (T% ((q j W) • E j)) x :=
      (cFY j W hW).smul_section (hmd _ (hE j) hxV)
    have heq := hc.congr_of_eventuallyEq (hmd W hW hxV)
      (MDifferentiableAt.sum_section fun j _ => hs j) Filter.univ_mem
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) fun y hy => hrec W hy)
    calc
      _ = D.connection (fun y => ∑ j, q j W y • E j y) x (A x) :=
        congrArg (fun T => T (A x)) heq
      _ = ∑ j, D.connection ((q j W) • E j) x (A x) :=
        cIV (fun j => (q j W) • E j) hs (A x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [N, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
          congrArg (fun T => T (A x))
            (hc.leibniz (hmd _ (hE j) hxV) (cFY j W hW))
  have hcoeff (A W : (y : M) → Qa (𝓡 n) y) (hW : S W) (i : ι) :
      θ i x (N A W x) = mvfderiv (𝓡 n) (q i W) x (A x) +
        ∑ j, q j W x * θ i x (N A (E j) x) := by
    rw [hNW A W hW]
    simp only [map_sum, map_add, map_smul, smul_eq_mul, ikN,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_univ i)]
    exact add_comm _ _
  have bxN (A E' B C : (z : M) → Qa (𝓡 n) z)
      (hA : S A) (hE' : S E') (hB : S B) (hC : S C)
      {y : M} (hy : y ∈ V) :
      K A (FiberBundle.extend (Qb ℝ (Fin n)) (E' y)) B C y =
        K A E' B C y := by
    obtain ⟨T, hT⟩ := fQ7 D y
    obtain ⟨s, hs, biN⟩ := FiberBundle.exists_contMDiffOn_extend
      (k := ∞) (𝓡 n) (Qb ℝ (Fin n)) (E' y)
    obtain ⟨W, hW, hWo, hyW⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (hV.mem_nhds hy) hs)
    have hWV : W ⊆ V := fun _ hz => (hW hz).1
    have hWs : W ⊆ s := fun _ hz => (hW hz).2
    have hext := hT hWo A
      (FiberBundle.extend (Qb ℝ (Fin n)) (E' y)) B C
      (hA.mono hWV) (biN.mono hWs) (hB.mono hWV) (hC.mono hWV) hyW
    have nT := hT hV A E' B C hA hE' hB hC hy
    simp only [FiberBundle.extend_apply_self] at hext
    simpa only [K, N, R] using hext.symm.trans nT
  have htrace (A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) {y : M} (hy : y ∈ V) :
      H A B C y = ∑ i, q i (K A (E i) B C) y := by
    have ht := o3X
      D hV A B C hA hB hC hy (e.basisAt b0 hy.2)
    change H A B C y = ∑ i, (e.basisAt b0 hy.2).repr
      (K A (FiberBundle.extend (Qb ℝ (Fin n))
        (e.basisAt b0 hy.2 i)) B C y) i at ht
    rw [ht]
    apply Finset.sum_congr rfl
    intro i _
    rw [← bXk i hy.2,
      bxN A (E i) B C hA (hE i) hB hC hy]
    exact (dk2 (K A (E i) B C) i hy.2).symm
  have hderiv (P A B C : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      mvfderiv (𝓡 n) (H A B C) x (P x) =
        ∑ i, mvfderiv (𝓡 n) (q i (K A (E i) B C)) x (P x) := by
    have heq : H A B C =ᶠ[𝓝 x] (fun y => ∑ i, q i (K A (E i) B C) y) :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) fun y hy =>
        htrace A B C hA hB hC hy
    calc
      _ = mvfderiv (𝓡 n) (fun y => ∑ i, q i (K A (E i) B C) y) x (P x) := by
        dsimp only [mvfderiv]
        rw [heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)), heq.eq_of_nhds]
      _ = _ := (erh _
        (fun i => cFY i _ (hK A _ B C hA (hE i) hB hC)) (P x)).2
  obtain ⟨T, hT⟩ := fQ7 D x
  have heval (A B C W : (y : M) → Qa (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hW : S W) :
      K A B C W x = T (A x) (B x) (C x) (W x) := by
    simpa only [K, N, R] using (hT hV A B C W hA hB hC hW hxV).symm
  have bHJ (P A B C : (y : M) → Qa (𝓡 n) y)
      (hP : S P) (hA : S A) (hB : S B) (hC : S C) :
      (∑ i, θ i x (K A (N P (E i)) B C x)) =
        ∑ i, ∑ j, q j (K A (E i) B C) x * θ i x (N P (E j) x) := by
    have hrow (i : ι) : θ i x (K A (N P (E i)) B C x) =
        ∑ j, θ j x (N P (E i) x) * q i (K A (E j) B C) x := by
      conv_lhs => rw [heval A _ B C hA (hN P _ hP (hE i)) hB hC,
        hrec (N P (E i)) hxV]
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [q]
      rw [heval A _ B C hA (hE j) hB hC]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have ajC (P A B C : (y : M) → Qa (𝓡 n) y)
      (hP : S P) (hA : S A) (hB : S B) (hC : S C) :
      (∑ i, θ i x (N P (K A (E i) B C) x)) =
        (∑ i, mvfderiv (𝓡 n) (q i (K A (E i) B C)) x (P x)) +
          ∑ i, θ i x (K A (N P (E i)) B C x) := by
    calc
      _ = ∑ i, (mvfderiv (𝓡 n) (q i (K A (E i) B C)) x (P x) +
          ∑ j, q j (K A (E i) B C) x * θ i x (N P (E j) x)) :=
        Finset.sum_congr rfl fun i _ => hcoeff P _ (hK A _ B C hA (hE i) hB hC) i
      _ = _ := by rw [Finset.sum_add_distrib, bHJ P A B C hP hA hB hC]
  have vQG (P A B C : (y : M) → Qa (𝓡 n) y)
      (hP : S P) (hA : S A) (hB : S B) (hC : S C) :
      I2 P A B C x = ∑ i, θ i x (J P A (E i) B C x) := by
    dsimp only [I2]
    rw [hderiv P A B C hA hB hC,
      htrace (N P A) B C (hN P A hP hA) hB hC hxV,
      htrace A (N P B) C hA (hN P B hP hB) hC hxV,
      htrace A B (N P C) hA hB (hN P C hP hC) hxV]
    simp only [J, map_sub, Finset.sum_sub_distrib]
    rw [ajC P A B C hP hA hB hC]
    dsimp only [q]
    ring
  have hbx : e.basisAt b0 he = b := by
    ext i
    simp only [Bundle.Trivialization.basisAt, b0, Module.Basis.map_apply,
      LinearEquiv.symm_apply_apply]
  have hθx (v : Qa (𝓡 n) x) (i : ι) :
      θ i x v = b.repr v i := by
    simpa only [FiberBundle.extend_apply_self, hbx] using
      dk2 (FiberBundle.extend (Qb ℝ (Fin n)) v) i he
  simpa only [hθx, E, J, I2, K, H, N, R] using vQG P Q B C hPV hQV hBV hCV
abbrev ap6 (k : ℕ) :=
  Σ (p : ℕ) (q : ℕ),
    ℤ × ((Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
namespace ap6
theorem orders {k : ℕ} (r : ap6 k) : r.1 + r.2.1 = k := by
  have h := Fintype.card_congr r.2.2.2
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega
def eRr {α β : Type*} : (Option α ⊕ β) ≃ Option (α ⊕ β) where
  toFun
    | .inl none => none
    | .inl (some a) => some (.inl a)
    | .inr b => some (.inr b)
  invFun
    | none => .inl none
    | some (.inl a) => .inl (some a)
    | some (.inr b) => .inr b
  left_inv := by
    intro s
    rcases s with s | s
    · cases s <;> rfl
    · rfl
  right_inv := by
    intro s
    cases s with
    | none => rfl
    | some s => cases s <;> rfl
def jHz {α β : Type*} : (α ⊕ Option β) ≃ Option (α ⊕ β) where
  toFun
    | .inl a => some (.inl a)
    | .inr none => none
    | .inr (some b) => some (.inr b)
  invFun
    | none => .inr none
    | some (.inl a) => .inl a
    | some (.inr b) => .inr (some b)
  left_inv := by
    intro s
    rcases s with s | s
    · rfl
    · cases s <;> rfl
  right_inv := by
    intro s
    cases s with
    | none => rfl
    | some s => cases s <;> rfl
def euA {k : ℕ} : (Fin (k + 4) ⊕ Fin 4) → (Fin (k + 1 + 4) ⊕ Fin 4) :=
  Sum.map Fin.succ id
def eRs {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4)) :
    (Fin (p + 1 + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 1 + 4) ⊕ Fin 4) :=
  (Equiv.sumCongr (finSuccEquiv (p + 4)) (Equiv.refl _)).trans
    (eRr.trans ((Equiv.optionCongr slots).trans
      (eRr.symm.trans
        (Equiv.sumCongr (finSuccEquiv (k + 4)).symm (Equiv.refl _)))))
def eRt {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4)) :
    (Fin (p + 4) ⊕ Fin (q + 1 + 4)) ≃ (Fin (k + 1 + 4) ⊕ Fin 4) :=
  (Equiv.sumCongr (Equiv.refl _) (finSuccEquiv (q + 4))).trans
    (jHz.trans ((Equiv.optionCongr slots).trans
      (eRr.symm.trans
        (Equiv.sumCongr (finSuccEquiv (k + 4)).symm (Equiv.refl _)))))
theorem vQH {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4)) :
    eRs slots (.inl 0) = .inl 0 := by
  simp [eRs, eRr, Equiv.optionCongr]
theorem vQI {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (i : Fin (p + 4)) :
    eRs slots (.inl i.succ) = euA (slots (.inl i)) := by
  cases h : slots (.inl i) <;>
    simp [eRs, eRr, Equiv.optionCongr, euA, h]
theorem vQJ {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (i : Fin (q + 4)) :
    eRs slots (.inr i) = euA (slots (.inr i)) := by
  cases h : slots (.inr i) <;>
    simp [eRs, eRr, Equiv.optionCongr, euA, h]
theorem vQK {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4)) :
    eRt slots (.inr 0) = .inl 0 := by
  simp [eRt, eRr, jHz, Equiv.optionCongr]
theorem vQL {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (i : Fin (p + 4)) :
    eRt slots (.inl i) = euA (slots (.inl i)) := by
  cases h : slots (.inl i) <;>
    simp [eRt, eRr, jHz, Equiv.optionCongr, euA, h]
theorem vQM {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (i : Fin (q + 4)) :
    eRt slots (.inr i.succ) = euA (slots (.inr i)) := by
  cases h : slots (.inr i) <;>
    simp [eRt, eRr, jHz, Equiv.optionCongr, euA, h]
def d9w {k : ℕ} (r : ap6 k) :
    ap6 (k + 1) :=
  ⟨r.1 + 1, r.2.1, r.2.2.1, eRs r.2.2.2⟩
def d9x {k : ℕ} (r : ap6 k) :
    ap6 (k + 1) :=
  ⟨r.1, r.2.1 + 1, r.2.2.1, eRt r.2.2.2⟩
theorem jHA {V : Type*} {k : ℕ}
    (P : V) (X : Fin (k + 4) → V) (ends : Fin 4 → V)
    (s : Fin (k + 4) ⊕ Fin 4) :
    Sum.elim (Fin.cons P X) ends (euA s) = Sum.elim X ends s := by
  cases s <;> simp [euA]
theorem vQN {V : Type*} {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (P : V) (X : Fin (k + 4) → V) (ends : Fin 4 → V) :
    (fun j => Sum.elim (Fin.cons P X) ends (eRs slots (.inl j))) =
      Fin.cons P (fun j => Sum.elim X ends (slots (.inl j))) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [vQH]
    rfl
  · rw [vQI, jHA]
    rfl
theorem vQO {V : Type*} {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (P : V) (X : Fin (k + 4) → V) (ends : Fin 4 → V) :
    (fun j => Sum.elim (Fin.cons P X) ends (eRs slots (.inr j))) =
      (fun j => Sum.elim X ends (slots (.inr j))) := by
  funext j
  rw [vQJ, jHA]
theorem vQP {V : Type*} {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (P : V) (X : Fin (k + 4) → V) (ends : Fin 4 → V) :
    (fun j => Sum.elim (Fin.cons P X) ends (eRt slots (.inl j))) =
      (fun j => Sum.elim X ends (slots (.inl j))) := by
  funext j
  rw [vQL, jHA]
theorem vQQ {V : Type*} {p q k : ℕ}
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (P : V) (X : Fin (k + 4) → V) (ends : Fin 4 → V) :
    (fun j => Sum.elim (Fin.cons P X) ends (eRt slots (.inr j))) =
      Fin.cons P (fun j => Sum.elim X ends (slots (.inr j))) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [vQK]
    rfl
  · rw [vQM, jHA]
    rfl
noncomputable def evaluate {ι V : Type*} [Fintype ι] {k : ℕ}
    (r : ap6 k) (a : ι → ι → ℝ)
    (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (X : Fin (k + 4) → V) : ℝ :=
  (r.2.2.1 : ℝ) * ∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
    (low r.1 (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inl j))) *
      low r.2.1 (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inr j))))
theorem vQR {ι V : Type*} [Fintype ι] {k : ℕ}
    (r : ap6 k) (a : ι → ι → ℝ)
    (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (P : V) (X : Fin (k + 4) → V) :
    evaluate (d9w r) a low E (Fin.cons P X) =
      (r.2.2.1 : ℝ) * ∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low (r.1 + 1)
            (Fin.cons P (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inl j)))) *
          low r.2.1 (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inr j)))) := by
  dsimp only [evaluate, d9w]
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  rw [vQN r.2.2.2 P X (fun s => E (γ s)),
    vQO r.2.2.2 P X (fun s => E (γ s))]
theorem vQS {ι V : Type*} [Fintype ι] {k : ℕ}
    (r : ap6 k) (a : ι → ι → ℝ)
    (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (P : V) (X : Fin (k + 4) → V) :
    evaluate (d9x r) a low E (Fin.cons P X) =
      (r.2.2.1 : ℝ) * ∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low r.1 (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inl j))) *
          low (r.2.1 + 1)
            (Fin.cons P (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inr j))))) := by
  dsimp only [evaluate, d9x]
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  rw [vQP r.2.2.2 P X (fun s => E (γ s)),
    vQQ r.2.2.2 P X (fun s => E (γ s))]
theorem vQT {ι V : Type*} [Fintype ι] {k : ℕ}
    (r : ap6 k) (a : ι → ι → ℝ)
    (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (P : V) (X : Fin (k + 4) → V) :
    evaluate (d9w r) a low E (Fin.cons P X) +
        evaluate (d9x r) a low E (Fin.cons P X) =
      (r.2.2.1 : ℝ) * ∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low (r.1 + 1)
            (Fin.cons P (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inl j)))) *
            low r.2.1 (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inr j))) +
          low r.1 (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inl j))) *
            low (r.2.1 + 1)
              (Fin.cons P (fun j => Sum.elim X (fun s => E (γ s)) (r.2.2.2 (.inr j))))) := by
  rw [vQR, vQS]
  simp only [mul_add, Finset.sum_add_distrib]
end ap6
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vQU
    {g : RiemannianMetric n M} (D : aO g) (p q : ℕ) (x0 : M) :
    let V := Qb ℝ (Fin n)
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => Qa (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let K := arL D
    let low := fun r (Z : Fin (r + 4) → (y : M) → Qa (𝓡 n) y) y =>
      g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
    ∀ (X : Fin (p + 4) → (y : M) → Qa (𝓡 n) y)
      (Y : Fin (q + 3) → (y : M) → Qa (𝓡 n) y)
      (s : Fin (p + 3)),
      (∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X j)) e.baseSet) →
      (∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Y j)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      low p (Function.update X s.castSucc (K q Y)) x =
        ∑ i, ∑ j, a x i j *
          (low q (Fin.snoc Y (E j)) x *
            low p (Function.update X s.castSucc (E i)) x) := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let V := Qb ℝ (Fin n)
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
    (V →L[ℝ] ℝ) (fun z => Qa (𝓡 n) z →L[ℝ] ℝ)
    x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let K := arL D
  let low := fun r (Z : Fin (r + 4) → (y : M) → Qa (𝓡 n) y) y =>
    g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
  intro X Y s hX hY x hx
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let theta := e.localFrameCoeff (𝓡 n) cb
  let b := g.orthonormalBasis x
  let S := fun W : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ _ i
  have hW : S (K q Y) :=
    cBg D e.open_baseSet q Y hY
  have hframe (W : Qa (𝓡 n) x) :
      W = ∑ i : Fin n, theta i x W • E i x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V W) hx
  have acN (i j : Fin n) :
      a x i j = ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  have hinner (W : Qa (𝓡 n) x) (r) :
      (∑ j : Fin n, theta j x (b r) * g.inner x W (E j x)) = g.inner x W (b r) := by
    nth_rw 2 [hframe (b r)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have horth (W : Qa (𝓡 n) x) :
      (∑ r, g.inner x W (b r) • b r) = W := by
    have hh := b.sum_repr' W
    change (∑ r, g.inner x (b r) W • b r) = W at hh
    simpa only [g.symm x W] using hh
  have hcoeff (i : Fin n) (W : Qa (𝓡 n) x) :
      (∑ j : Fin n, a x i j * g.inner x W (E j x)) = theta i x W := by
    simp only [acN, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, theta i x (b r) *
          (∑ j : Fin n, theta j x (b r) * g.inner x W (E j x)) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ r, theta i x (b r) * g.inner x W (b r) := by simp only [hinner]
      _ = theta i x (∑ r, g.inner x W (b r) • b r) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [horth]
  have hrec (W : Qa (𝓡 n) x) :
      W = ∑ i : Fin n, ∑ j : Fin n,
        (a x i j * g.inner x W (E j x)) • E i x := by
    nth_rw 1 [hframe W]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_smul, hcoeff]
  obtain ⟨T, hT⟩ := cR1 D p x
  let v := fun j : Fin (p + 3) => X j.castSucc x
  let z := X (Fin.last (p + 3)) x
  have heval (W : (y : M) → Qa (𝓡 n) y) (hWs : S W) :
      K p (Function.update (Fin.init X) s W) x = T (Function.update v s (W x)) := by
    have hs : ∀ j, S (Function.update (Fin.init X) s W j) := by
      intro j
      by_cases hj : j = s
      · subst j
        simpa only [Function.update_self] using hWs
      · simpa only [Function.update_of_ne hj, Fin.init] using hX j.castSucc
    have hh := hT e.open_baseSet (Function.update (Fin.init X) s W) hs hx
    have daN : (fun j => Function.update (Fin.init X) s W j x) =
        Function.update v s (W x) := by
      funext j
      by_cases hj : j = s
      · subst j
        simp only [Function.update_self]
      · simp only [Function.update_of_ne hj, v, Fin.init]
    rw [daN] at hh
    exact hh.symm
  have nW (W : (y : M) → Qa (𝓡 n) y) (hWs : S W) :
      low p (Function.update X s.castSucc W) x =
        g.inner x (T (Function.update v s (W x))) z := by
    dsimp only [low]
    rw [Fin.init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last s).symm,
      heval W hWs]
  have vQV (j : Fin n) :
      low q (Fin.snoc Y (E j)) x = g.inner x (K q Y x) (E j x) := by
    simp only [low, Fin.init_snoc, Fin.snoc_last]
  change low p (Function.update X s.castSucc (K q Y)) x =
    ∑ i, ∑ j, a x i j *
      (low q (Fin.snoc Y (E j)) x * low p (Function.update X s.castSucc (E i)) x)
  rw [nW (K q Y) hW]
  calc
    _ = g.inner x (T (Function.update v s
        (∑ i : Fin n, ∑ j : Fin n,
          (a x i j * g.inner x (K q Y x) (E j x)) • E i x))) z :=
      congrArg (fun W => g.inner x (T (Function.update v s W)) z) (hrec (K q Y x))
    _ = ∑ i : Fin n, ∑ j : Fin n,
        a x i j * (g.inner x (K q Y x) (E j x) *
          g.inner x (T (Function.update v s (E i x))) z) := by
      rw [T.map_update_sum]
      simp only [T.map_update_sum, T.map_update_smul, map_sum, map_smul,
        sum_apply, smul_apply, smul_eq_mul, mul_assoc]
    _ = _ := by
      simp only [vQV, nW _ (hE _)]
theorem ap6.o4n
    {g : RiemannianMetric n M} (D : aO g) {k : ℕ}
    (r : ap6 k) (x0 : M) :
    let V := Qb ℝ (Fin n)
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V
      (Qa (𝓡 n)) (V →L[ℝ] ℝ)
      (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let low := fun m (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
      g.inner y (arL D m (Fin.init Z) y)
        (Z (Fin.last (m + 3)) y)
    ∀ (X : Fin (k + 4) → (y : M) → Qa (𝓡 n) y),
      (∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X j)) e.baseSet) →
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => ap6.evaluate r (a y)
          (fun m Z => low m Z y) E X) e.baseSet := by
  classical
  dsimp only
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : ContMDiffMul 𝓘(ℝ, ℝ) ∞ ℝ :=
    { contMDiff_mul := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contDiff_mul.contMDiff }
  let V := Qb ℝ (Fin n)
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V
    (Qa (𝓡 n)) (V →L[ℝ] ℝ)
    (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let low := fun m (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
    g.inner y (arL D m (Fin.init Z) y)
      (Z (Fin.last (m + 3)) y)
  let Q := fun (Z : Fin (k + 4) → (y : M) → Qa (𝓡 n) y) y =>
    ∑ γ : Fin 4 → Fin n, (a y (γ 0) (γ 1) * a y (γ 2) (γ 3)) *
      (low r.1 (fun j => Sum.elim Z (fun s => E (γ s)) (r.2.2.2 (.inl j))) y *
        low r.2.1 (fun j => Sum.elim Z (fun s => E (γ s)) (r.2.2.2 (.inr j))) y)
  intro X hX
  let S := fun W : (y : M) → Qa (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) e.baseSet
  let C := fun f : M → ℝ => Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ _ i
  have nW (m : ℕ) (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) : C (low m Z) :=
    (cBg D e.open_baseSet m
      (Fin.init Z) (fun j => hZ j.castSucc)).inner_bundle (hZ (Fin.last (m + 3)))
  have ha (i j : Fin n) : C (fun y => a y i j) := by
    have hf : RiemannianMetric.ahF (fun _ : ℝ => g) univ :=
      (g.contMDiff.comp contMDiff_snd).contMDiffOn
    have hi := (bI5 hf x0).2.2
    have hs := hi.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
    exact (contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hs.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have aAc (γ : Fin 4 → Fin n) (s : Fin (r.1 + 4) ⊕ Fin (r.2.1 + 4)) :
      S (Sum.elim X (fun j => E (γ j)) (r.2.2.2 s)) := by
    cases r.2.2.2 s with
    | inl i => exact hX i
    | inr j => exact hE (γ j)
  have hQ : C (Q X) := by
    apply contMDiffOn_finsetSum
    intro γ _
    exact ((ha _ _).mul (ha _ _)).mul
      ((nW r.1 _ (fun j => aAc γ (.inl j))).mul
        (nW r.2.1 _ (fun j => aAc γ (.inr j))))
  change C (fun y => (r.2.2.1 : ℝ) * Q X y)
  exact contMDiffOn_const.mul hQ
theorem ap6.vQW
    {g : RiemannianMetric n M} (D : aO g) {k : ℕ}
    (r : ap6 k) (x0 : M) :
    let V := Qb ℝ (Fin n)
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V
      (Qa (𝓡 n)) (V →L[ℝ] ℝ)
      (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y => D.connection Q y (P y)
    let low := fun m (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
      g.inner y (arL D m (Fin.init Z) y)
        (Z (Fin.last (m + 3)) y)
    let ev := fun (m : ℕ) (s : ap6 m)
      (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
      ap6.evaluate s (a y) (fun j W => low j W y) E Z
    ∀ (P : (y : M) → Qa (𝓡 n) y)
      (X : Fin (k + 4) → (y : M) → Qa (𝓡 n) y),
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) e.baseSet →
      (∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X j)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      mvfderiv (𝓡 n) (ev k r X) x (P x) -
          ∑ j, ev k r (Function.update X j (N P (X j))) x =
        ev (k + 1) (ap6.d9w r) (Fin.cons P X) x +
          ev (k + 1) (ap6.d9x r) (Fin.cons P X) x := by
  classical
  dsimp only
  let V := Qb ℝ (Fin n)
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V
    (Qa (𝓡 n)) (V →L[ℝ] ℝ)
    (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y => D.connection Q y (P y)
  let low := fun m (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
    g.inner y (arL D m (Fin.init Z) y)
      (Z (Fin.last (m + 3)) y)
  let Q := fun (Z : Fin (k + 4) → (y : M) → Qa (𝓡 n) y) y =>
    ∑ γ : Fin 4 → Fin n, (a y (γ 0) (γ 1) * a y (γ 2) (γ 3)) *
      (low r.1 (fun j => Sum.elim Z (fun s => E (γ s)) (r.2.2.2 (.inl j))) y *
        low r.2.1 (fun j => Sum.elim Z (fun s => E (γ s)) (r.2.2.2 (.inr j))) y)
  let ev := fun (m : ℕ) (s : ap6 m)
    (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
    ap6.evaluate s (a y) (fun j W => low j W y) E Z
  intro P X hP hX x hx
  change mvfderiv (𝓡 n) (ev k r X) x (P x) -
      ∑ j, ev k r (Function.update X j (N P (X j))) x =
    ev (k + 1) (ap6.d9w r) (Fin.cons P X) x +
      ev (k + 1) (ap6.d9x r) (Fin.cons P X) x
  have hQ : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (Q X) e.baseSet := by
    have hh := ap6.o4n D
      (⟨r.1, r.2.1, 1, r.2.2.2⟩ : ap6 k) x0 X hX
    simpa only [ap6.evaluate, Int.cast_one, one_mul] using hh
  have vQX : Qh (𝓡 n) 𝓘(ℝ, ℝ) (Q X) x :=
    (hQ.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hderiv : mvfderiv (𝓡 n) (ev k r X) x (P x) =
      (r.2.2.1 : ℝ) * mvfderiv (𝓡 n) (Q X) x (P x) := by
    change mvfderiv (𝓡 n) (fun y => (r.2.2.1 : ℝ) * Q X y) x (P x) = _
    have hh := congrArg (fun L : Qa (𝓡 n) x →L[ℝ] ℝ => L (P x))
      (mvfderiv_fun_mul (mdifferentiableAt_const (c := (r.2.2.1 : ℝ))) vQX)
    simpa only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul] using hh
  have z8 := vQD D r.1 r.2.1 r.2.2.2
    x0 P X hP hX hx
  rw [show Classical.decEq (Fin (k + 4)) =
    (inferInstance : DecidableEq (Fin (k + 4))) from Subsingleton.elim _ _] at z8
  change mvfderiv (𝓡 n) (Q X) x (P x) -
    (∑ j, Q (Function.update X j (N P (X j))) x) = _ at z8
  rw [hderiv]
  change (r.2.2.1 : ℝ) * mvfderiv (𝓡 n) (Q X) x (P x) -
    (∑ j, (r.2.2.1 : ℝ) * Q (Function.update X j (N P (X j))) x) = _
  rw [← Finset.mul_sum, ← mul_sub, z8]
  exact (ap6.vQT r (a x)
    (fun m Z => low m Z x) E P X).symm
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem ap6.vPq
    {g : RiemannianMetric n M} (D : aO g) {k : ℕ}
    (ps : List (ap6 k)) (x0 : M) :
    let V := Qb ℝ (Fin n)
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V
      (Qa (𝓡 n)) (V →L[ℝ] ℝ)
      (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y => D.connection Q y (P y)
    let low := fun m (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
      g.inner y (arL D m (Fin.init Z) y)
        (Z (Fin.last (m + 3)) y)
    let ev := fun (m : ℕ) (s : ap6 m)
      (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
      ap6.evaluate s (a y) (fun j W => low j W y) E Z
    let total := fun (m : ℕ) (qs : List (ap6 m))
      (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
      (qs.map (fun s => ev m s Z y)).sum
    let next := ps.flatMap (fun s =>
      [ap6.d9w s,
        ap6.d9x s])
    ∀ (P : (y : M) → Qa (𝓡 n) y)
      (X : Fin (k + 4) → (y : M) → Qa (𝓡 n) y),
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) e.baseSet →
      (∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X j)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      mvfderiv (𝓡 n) (total k ps X) x (P x) -
          ∑ j, total k ps (Function.update X j (N P (X j))) x =
        total (k + 1) next (Fin.cons P X) x := by
  classical
  dsimp only
  let V := Qb ℝ (Fin n)
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V
    (Qa (𝓡 n)) (V →L[ℝ] ℝ)
    (fun z => Qa (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let N := fun (P Q : (y : M) → Qa (𝓡 n) y) y => D.connection Q y (P y)
  let low := fun m (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
    g.inner y (arL D m (Fin.init Z) y)
      (Z (Fin.last (m + 3)) y)
  let ev := fun (m : ℕ) (s : ap6 m)
    (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
    ap6.evaluate s (a y) (fun j W => low j W y) E Z
  let total := fun (m : ℕ) (qs : List (ap6 m))
    (Z : Fin (m + 4) → (y : M) → Qa (𝓡 n) y) y =>
    (qs.map (fun s => ev m s Z y)).sum
  intro P X hP hX x hx
  have hs (r : ap6 k) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ev k r X) e.baseSet :=
    ap6.o4n D r x0 X hX
  have ajC (qs : List (ap6 k)) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (total k qs X) e.baseSet := by
    induction qs with
    | nil => exact contMDiffOn_const
    | cons r rs ih => exact (hs r).add ih
  change mvfderiv (𝓡 n) (total k ps X) x (P x) -
      ∑ j, total k ps (Function.update X j (N P (X j))) x =
    total (k + 1) (ps.flatMap (fun r =>
      [ap6.d9w r,
        ap6.d9x r])) (Fin.cons P X) x
  induction ps with
  | nil => simp [total, mvfderiv_const]
  | cons r rs ih =>
    have hr := ap6.vQW D r x0 P X hP hX hx
    change mvfderiv (𝓡 n) (ev k r X) x (P x) -
        ∑ j, ev k r (Function.update X j (N P (X j))) x =
      ev (k + 1) (ap6.d9w r) (Fin.cons P X) x +
        ev (k + 1) (ap6.d9x r) (Fin.cons P X) x at hr
    have vQY := ((hs r).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
      (by simp)
    have vQZ := ((ajC rs).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
      (by simp)
    change mvfderiv (𝓡 n) (fun y => ev k r X y + total k rs X y) x (P x) -
        ∑ j, (ev k r (Function.update X j (N P (X j))) x +
          total k rs (Function.update X j (N P (X j))) x) =
      ev (k + 1) (ap6.d9w r) (Fin.cons P X) x +
        (ev (k + 1) (ap6.d9x r) (Fin.cons P X) x +
          total (k + 1) (rs.flatMap (fun s =>
            [ap6.d9w s,
              ap6.d9x s])) (Fin.cons P X) x)
    rw [mvfderiv_fun_add vQY vQZ, add_apply, Finset.sum_add_distrib]
    linarith
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 2400000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
theorem vOP
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x0 x : M)
    (hx : x ∈ (trivializationAt (Qb ℝ (Fin n))
      (Qa (𝓡 n)) x0).baseSet)
    (u v w : Qa (𝓡 n) x) :
    let V := Qb ℝ (Fin n)
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let b := g.orthonormalBasis x
    let G := ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => Qa (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let R := D.curvature x
    let P := fun z : Qa (𝓡 n) x => ∑ r, D.e4 x z (b r) • b r
    let L := fun r s : Qa (𝓡 n) x =>
      R (R u v r) s w - (2 : ℝ) • R v r (R s u w) +
        (2 : ℝ) • R r u (R v s w) + D.e4 x (R u v w) r • s -
        D.e4 x u r • R s v w - D.e4 x v r • R u s w -
        D.e4 x w r • R u v s
    (∑ r, (R (R u v (b r)) (b r) w -
        (2 : ℝ) • R v (b r) (R (b r) u w) +
        (2 : ℝ) • R (b r) u (R v (b r) w))) +
      P (R u v w) - R (P u) v w - R u (P v) w - R u v (P w) =
        ∑ i : Fin n, ∑ j : Fin n, a i j • L (E i x) (E j x) := by
  classical
  let V := Qb ℝ (Fin n)
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let b := g.orthonormalBasis x
  let G := ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => Qa (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  obtain ⟨T, hT⟩ := cmH D x
  let Rc (z : Qa (𝓡 n) x) : Qa (𝓡 n) x →L[ℝ] ℝ :=
    ∑ r, g.inner x (T z (b r) (b r))
  have hRc (z q : Qa (𝓡 n) x) : Rc z q = D.e4 x z q := by
    simp only [Rc, sum_apply, hT,
      aO.e4, aO.jW, b]
  let L0 := fun r s : Qa (𝓡 n) x =>
    T (T u v r) s w - (2 : ℝ) • T v r (T s u w) +
      (2 : ℝ) • T r u (T v s w) + Rc (T u v w) r • s -
      Rc u r • T s v w - Rc v r • T u s w - Rc w r • T u v s
  let L : Qa (𝓡 n) x →ₗ[ℝ]
      Qa (𝓡 n) x →ₗ[ℝ] Qa (𝓡 n) x :=
    LinearMap.mk₂ ℝ L0
      (by
        intro r r' s
        simp only [L0, map_add, LinearMap.add_apply, add_smul]
        module)
      (by
        intro c r s
        simp only [L0, map_smul, LinearMap.smul_apply, smul_add, smul_sub,
          smul_smul]
        module)
      (by
        intro r s s'
        simp only [L0, map_add, LinearMap.add_apply, smul_add]
        module)
      (by
        intro c r s
        simp only [L0, map_smul, LinearMap.smul_apply, smul_add, smul_sub,
          smul_smul]
        module)
  have hL (r s : Qa (𝓡 n) x) : L r s = L0 r s := rfl
  have hrec (z : Qa (𝓡 n) x) :
      z = ∑ i : Fin n, theta i x z • E i x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V z) hx
  have lyU (r s : Qa (𝓡 n) x) :
      L r s = ∑ i : Fin n, ∑ j : Fin n,
        (theta i x r * theta j x s) • L (E i x) (E j x) := by
    nth_rw 1 [hrec r]
    rw [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, LinearMap.smul_apply]
    nth_rw 1 [hrec s]
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_smul]
  have htrace (i j : Fin n) : a i j =
      ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  have ate : (∑ r, L (b r) (b r)) =
      ∑ i : Fin n, ∑ j : Fin n, a i j • L (E i x) (E j x) := by
    calc
      _ = ∑ r, ∑ i : Fin n, ∑ j : Fin n,
          (theta i x (b r) * theta j x (b r)) • L (E i x) (E j x) :=
        Finset.sum_congr rfl (fun r _ => lyU (b r) (b r))
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_smul, ← htrace]
  let P := fun z : Qa (𝓡 n) x => ∑ r, D.e4 x z (b r) • b r
  have aQ9 :
      (∑ r, (T (T u v (b r)) (b r) w -
          (2 : ℝ) • T v (b r) (T (b r) u w) +
          (2 : ℝ) • T (b r) u (T v (b r) w))) +
        P (T u v w) - T (P u) v w - T u (P v) w - T u v (P w) =
          ∑ r, L (b r) (b r) := by
    simp only [P, hL, L0, hRc, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only
  simpa only [hL, L0, hRc, hT, P, a, G, b, E, cb, e, V] using
    aQ9.trans ate
set_option maxHeartbeats 4000000 in
theorem lyV
    {n : ℕ}
    (G G' : Qb ℝ (Fin n) →L[ℝ]
      Qb ℝ (Fin n) →L[ℝ] ℝ)
    (hG : G.IsInvertible) (hG' : G'.IsInvertible)
    (R R' : Qb ℝ (Fin n) →L[ℝ]
      Qb ℝ (Fin n) →L[ℝ]
      Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n))
    (u v w : Qb ℝ (Fin n)) :
    let V := Qb ℝ (Fin n)
    letI : Qg (V →L[ℝ] V) := inferInstance
    letI : Qm ℝ (V →L[ℝ] V) := inferInstance
    letI : Qg (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : Qm ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    let ric := fun
      (T : Qb ℝ (Fin n) →L[ℝ]
        Qb ℝ (Fin n) →L[ℝ]
        Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n)) p q =>
      ∑ k, (T (e k) p q) k
    let Q := fun
      (A : (Qb ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] Qb ℝ (Fin n))
      (T : Qb ℝ (Fin n) →L[ℝ]
        Qb ℝ (Fin n) →L[ℝ]
        Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n)) =>
      ∑ i : Fin n, ∑ j : Fin n, (A (EuclideanSpace.proj j)) i •
        (T (T u v (e i)) (e j) w - (2 : ℝ) • T v (e i) (T (e j) u w) +
          (2 : ℝ) • T (e i) u (T v (e j) w) +
          ric T (T u v w) (e i) • e j - ric T u (e i) • T (e j) v w -
          ric T v (e i) • T u (e j) w - ric T w (e i) • T u v (e j))
    ‖Q G.inverse R - Q G'.inverse R'‖ ≤
      (n : ℝ) ^ 2 * (5 + 4 * n) *
        (‖G.inverse‖ * ‖G - G'‖ * ‖G'.inverse‖ * ‖R‖ ^ 2 +
          ‖G'.inverse‖ * (‖R‖ + ‖R'‖) * ‖R - R'‖) * ‖u‖ * ‖v‖ * ‖w‖ := by
  classical
  let V := Qb ℝ (Fin n)
  let : Qg (V →L[ℝ] V) := inferInstance
  let : Qm ℝ (V →L[ℝ] V) := inferInstance
  let : Qg (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : Qm ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : Qg (V →L[ℝ] ℝ) := inferInstance
  let : Qm ℝ (V →L[ℝ] ℝ) := inferInstance
  let : Qg (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  let : Qm ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  dsimp only
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let : Qg FS := inferInstance
  let : Qm ℝ FS := inferInstance
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let rc (T : FS) (p q : V) : ℝ := ∑ k, (EuclideanSpace.proj k) (T (e k) p q)
  let L (T U : FS) (i j : Fin n) : V :=
    T (U u v (e i)) (e j) w - (2 : ℝ) • T v (e i) (U (e j) u w) +
      (2 : ℝ) • T (e i) u (U v (e j) w) + rc U (T u v w) (e i) • e j -
      rc U u (e i) • T (e j) v w - rc U v (e i) • T u (e j) w -
      rc U w (e i) • T u v (e j)
  let B (A : (V →L[ℝ] ℝ) →L[ℝ] V) (T U : FS) : V :=
    ∑ i : Fin n, ∑ j : Fin n, (A (EuclideanSpace.proj j)) i • L T U i j
  change ‖B G.inverse R R - B G'.inverse R' R'‖ ≤ _
  have he (i : Fin n) : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
  have r8 (j : Fin n) : ‖(EuclideanSpace.proj j : V →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖z j‖ ≤ 1 * ‖z‖
    simpa only [one_mul] using (PiLp.norm_apply_le z j)
  have hentry (A : (V →L[ℝ] ℝ) →L[ℝ] V) (i j : Fin n) :
      ‖(A (EuclideanSpace.proj j)) i‖ ≤ ‖A‖ := by
    calc
      _ ≤ ‖A (EuclideanSpace.proj j)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖A‖ * ‖(EuclideanSpace.proj j : V →L[ℝ] ℝ)‖ := A.le_opNorm _
      _ ≤ ‖A‖ := by nlinarith [r8 j, norm_nonneg A]
  have hT (T : FS) (p q r : V) :
      ‖T p q r‖ ≤ ‖T‖ * ‖p‖ * ‖q‖ * ‖r‖ := by
    calc
      _ ≤ ‖T p‖ * ‖q‖ * ‖r‖ := (T p).le_opNorm₂ q r
      _ ≤ (‖T‖ * ‖p‖) * ‖q‖ * ‖r‖ := by
        gcongr
        exact T.le_opNorm p
  have hrc (T : FS) (p q : V) :
      ‖rc T p q‖ ≤ (n : ℝ) * ‖T‖ * ‖p‖ * ‖q‖ := by
    calc
      _ ≤ ∑ k : Fin n, ‖(EuclideanSpace.proj k) (T (e k) p q)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, ‖T‖ * ‖p‖ * ‖q‖ := by
        apply Finset.sum_le_sum
        intro k _
        change ‖(T (e k) p q) k‖ ≤ _
        exact (PiLp.norm_apply_le (T (e k) p q) k).trans
          (by simpa only [he, mul_one] using hT T (e k) p q)
      _ = _ := by simp; ring
  have hL (T U : FS) (i j : Fin n) :
      ‖L T U i j‖ ≤ (5 + 4 * (n : ℝ)) *
        (‖T‖ * ‖U‖ * ‖u‖ * ‖v‖ * ‖w‖) := by
    let Z := ‖T‖ * ‖U‖ * ‖u‖ * ‖v‖ * ‖w‖
    have h1 : ‖T (U u v (e i)) (e j) w‖ ≤ Z := by
      calc
        _ ≤ ‖T‖ * ‖U u v (e i)‖ * ‖e j‖ * ‖w‖ := hT _ _ _ _
        _ ≤ ‖T‖ * (‖U‖ * ‖u‖ * ‖v‖ * ‖e i‖) * ‖e j‖ * ‖w‖ := by
          gcongr
          exact hT _ _ _ _
        _ = Z := by simp only [he]; dsimp [Z]; ring
    have h2a : ‖T v (e i) (U (e j) u w)‖ ≤ Z := by
      calc
        _ ≤ ‖T‖ * ‖v‖ * ‖e i‖ * ‖U (e j) u w‖ := hT _ _ _ _
        _ ≤ ‖T‖ * ‖v‖ * ‖e i‖ * (‖U‖ * ‖e j‖ * ‖u‖ * ‖w‖) := by
          gcongr
          exact hT _ _ _ _
        _ = Z := by simp only [he]; dsimp [Z]; ring
    have h2 : ‖(2 : ℝ) • T v (e i) (U (e j) u w)‖ ≤ 2 * Z := by
      simpa only [norm_smul, Real.norm_ofNat] using
        mul_le_mul_of_nonneg_left h2a (by norm_num : (0 : ℝ) ≤ 2)
    have h3a : ‖T (e i) u (U v (e j) w)‖ ≤ Z := by
      calc
        _ ≤ ‖T‖ * ‖e i‖ * ‖u‖ * ‖U v (e j) w‖ := hT _ _ _ _
        _ ≤ ‖T‖ * ‖e i‖ * ‖u‖ * (‖U‖ * ‖v‖ * ‖e j‖ * ‖w‖) := by
          gcongr
          exact hT _ _ _ _
        _ = Z := by simp only [he]; dsimp [Z]; ring
    have h3 : ‖(2 : ℝ) • T (e i) u (U v (e j) w)‖ ≤ 2 * Z := by
      simpa only [norm_smul, Real.norm_ofNat] using
        mul_le_mul_of_nonneg_left h3a (by norm_num : (0 : ℝ) ≤ 2)
    have h4 : ‖rc U (T u v w) (e i) • e j‖ ≤ (n : ℝ) * Z := by
      rw [norm_smul]
      calc
        _ ≤ ((n : ℝ) * ‖U‖ * ‖T u v w‖ * ‖e i‖) * ‖e j‖ := by
          gcongr
          exact hrc _ _ _
        _ ≤ ((n : ℝ) * ‖U‖ * (‖T‖ * ‖u‖ * ‖v‖ * ‖w‖) * ‖e i‖) * ‖e j‖ := by
          gcongr
          exact hT _ _ _ _
        _ = (n : ℝ) * Z := by simp only [he]; dsimp [Z]; ring
    have h5 : ‖rc U u (e i) • T (e j) v w‖ ≤ (n : ℝ) * Z := by
      rw [norm_smul]
      calc
        _ ≤ ((n : ℝ) * ‖U‖ * ‖u‖ * ‖e i‖) *
            (‖T‖ * ‖e j‖ * ‖v‖ * ‖w‖) := by
          exact mul_le_mul (hrc _ _ _) (hT _ _ _ _) (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * Z := by simp only [he]; dsimp [Z]; ring
    have h6 : ‖rc U v (e i) • T u (e j) w‖ ≤ (n : ℝ) * Z := by
      rw [norm_smul]
      calc
        _ ≤ ((n : ℝ) * ‖U‖ * ‖v‖ * ‖e i‖) *
            (‖T‖ * ‖u‖ * ‖e j‖ * ‖w‖) := by
          exact mul_le_mul (hrc _ _ _) (hT _ _ _ _) (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * Z := by simp only [he]; dsimp [Z]; ring
    have h7 : ‖rc U w (e i) • T u v (e j)‖ ≤ (n : ℝ) * Z := by
      rw [norm_smul]
      calc
        _ ≤ ((n : ℝ) * ‖U‖ * ‖w‖ * ‖e i‖) *
            (‖T‖ * ‖u‖ * ‖v‖ * ‖e j‖) := by
          exact mul_le_mul (hrc _ _ _) (hT _ _ _ _) (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * Z := by simp only [he]; dsimp [Z]; ring
    have hsub {x y : V} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
        ‖x - y‖ ≤ a + b := (norm_sub_le x y).trans (add_le_add hx hy)
    exact (hsub (hsub (hsub (norm_add_le_of_le
      (norm_add_le_of_le (hsub h1 h2) h3) h4) h5) h6) h7).trans_eq (by dsimp [Z]; ring)
  have hB (A : (V →L[ℝ] ℝ) →L[ℝ] V) (T U : FS) :
      ‖B A T U‖ ≤ (n : ℝ) ^ 2 * (5 + 4 * n) * ‖A‖ *
        ‖T‖ * ‖U‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(A (EuclideanSpace.proj j)) i • L T U i j‖ :=
        (norm_sum_le _ _).trans
          (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
          ‖A‖ * ((5 + 4 * (n : ℝ)) * (‖T‖ * ‖U‖ * ‖u‖ * ‖v‖ * ‖w‖)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul]
        exact mul_le_mul (hentry A i j) (hL T U i j) (norm_nonneg _) (norm_nonneg A)
      _ = _ := by simp; ring
  have hBA (A A' : (V →L[ℝ] ℝ) →L[ℝ] V) (T U : FS) :
      B (A - A') T U = B A T U - B A' T U := by
    change (∑ i : Fin n, ∑ j : Fin n,
      ((A (EuclideanSpace.proj j)) i - (A' (EuclideanSpace.proj j)) i) •
        L T U i j) = _
    simp only [B, sub_smul, Finset.sum_sub_distrib]
  have hLT (T T' U : FS) (i j : Fin n) :
      L (T - T') U i j = L T U i j - L T' U i j := by
    simp only [L, rc, ContinuousLinearMap.sub_apply, map_sub,
      Finset.sum_sub_distrib, sub_smul, smul_sub]
    module
  have hLU (T U U' : FS) (i j : Fin n) :
      L T (U - U') i j = L T U i j - L T U' i j := by
    simp only [L, rc, ContinuousLinearMap.sub_apply, map_sub,
      Finset.sum_sub_distrib, sub_smul, smul_sub]
    module
  have hBT (A : (V →L[ℝ] ℝ) →L[ℝ] V) (T T' U : FS) :
      B A (T - T') U = B A T U - B A T' U := by
    simp only [B, hLT, smul_sub, Finset.sum_sub_distrib]
  have hBU (A : (V →L[ℝ] ℝ) →L[ℝ] V) (T U U' : FS) :
      B A T (U - U') = B A T U - B A T U' := by
    simp only [B, hLU, smul_sub, Finset.sum_sub_distrib]
  have bH9 : B G.inverse R R - B G'.inverse R' R' =
      B (G.inverse - G'.inverse) R R + B G'.inverse (R - R') R +
        B G'.inverse R' (R - R') := by
    rw [hBA, hBT, hBU]
    abel
  have hinv : G.inverse - G'.inverse =
      G.inverse.comp ((G' - G).comp G'.inverse) := by
    ext l
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      map_sub, hG'.self_apply_inverse, hG.inverse_apply_self]
  have ae3Z : ‖G.inverse - G'.inverse‖ ≤
      ‖G.inverse‖ * ‖G - G'‖ * ‖G'.inverse‖ := by
    rw [hinv]
    calc
      _ ≤ ‖G.inverse‖ * ‖(G' - G).comp G'.inverse‖ :=
        G.inverse.opNorm_comp_le _
      _ ≤ ‖G.inverse‖ * (‖G' - G‖ * ‖G'.inverse‖) := by
        gcongr
        exact (G' - G).opNorm_comp_le _
      _ = _ := by rw [norm_sub_rev]; ring
  rw [bH9]
  calc
    _ ≤ ((n : ℝ) ^ 2 * (5 + 4 * n) * ‖G.inverse - G'.inverse‖ *
        ‖R‖ * ‖R‖ * ‖u‖ * ‖v‖ * ‖w‖ +
      (n : ℝ) ^ 2 * (5 + 4 * n) * ‖G'.inverse‖ *
        ‖R - R'‖ * ‖R‖ * ‖u‖ * ‖v‖ * ‖w‖) +
      (n : ℝ) ^ 2 * (5 + 4 * n) * ‖G'.inverse‖ *
        ‖R'‖ * ‖R - R'‖ * ‖u‖ * ‖v‖ * ‖w‖ :=
      norm_add_le_of_le (norm_add_le_of_le (hB _ _ _) (hB _ _ _)) (hB _ _ _)
    _ ≤ ((n : ℝ) ^ 2 * (5 + 4 * n) *
        (‖G.inverse‖ * ‖G - G'‖ * ‖G'.inverse‖) *
        ‖R‖ * ‖R‖ * ‖u‖ * ‖v‖ * ‖w‖ +
      (n : ℝ) ^ 2 * (5 + 4 * n) * ‖G'.inverse‖ *
        ‖R - R'‖ * ‖R‖ * ‖u‖ * ‖v‖ * ‖w‖) +
      (n : ℝ) ^ 2 * (5 + 4 * n) * ‖G'.inverse‖ *
        ‖R'‖ * ‖R - R'‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
      gcongr
    _ = _ := by ring
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 4000000 in
theorem vNR
    {n dH dS : ℕ} {M : Type u} [Qc M]
    [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] :
    let V := Qb ℝ (Fin n)
    letI : Qg (V →L[ℝ] V) := inferInstance
    letI : Qm ℝ (V →L[ℝ] V) := inferInstance
    letI : Qg (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : Qm ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FH := V →L[ℝ] V →L[ℝ] ℝ
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BH := fun x : M => Qa (𝓡 n) x →L[ℝ]
      Qa (𝓡 n) x →L[ℝ] ℝ
    let BS := fun x : M => Qa (𝓡 n) x →L[ℝ]
      Qa (𝓡 n) x →L[ℝ] Qa (𝓡 n) x →L[ℝ]
      Qa (𝓡 n) x
    ∀ (qH : FH ≃L[ℝ] Qb ℝ (Fin dH))
      (qS : FS ≃L[ℝ] Qb ℝ (Fin dS))
      (s : Finset M) (Q : M → Set V),
      (∀ a ∈ s, Qy (Q a) ∧ Q a ⊆ (chartAt V a).target) →
      ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J')
        (R R' : (t : ℝ) → (x : M) → BS x),
        (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
        (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
        ∀ (K : Set ℝ), Qy K → K ⊆ J ∩ J' →
          let c := chartAt V
          let eH := trivializationAt FH BH
          let eS := trivializationAt FS BS
          let G := fun a (p : ℝ × V) =>
            ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
              ((F.metric p.1).inner ((c a).symm p.2)))).2
          let G' := fun a (p : ℝ × V) =>
            ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
              ((F'.metric p.1).inner ((c a).symm p.2)))).2
          let bfS := fun a (p : ℝ × V) =>
            ((eS a) (TotalSpace.mk' FS ((c a).symm p.2) (R p.1 ((c a).symm p.2)))).2
          let aPU := fun a (p : ℝ × V) =>
            ((eS a) (TotalSpace.mk' FS ((c a).symm p.2) (R' p.1 ((c a).symm p.2)))).2
          let H := fun t x => (F.metric t).inner x - (F'.metric t).inner x
          let S := fun t x => R t x - R' t x
          let fH := fun a i (p : ℝ × V) => qH
            ((eH a) (TotalSpace.mk' FH ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
          let fS := fun a i (p : ℝ × V) => qS
            ((eS a) (TotalSpace.mk' FS ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
          let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
          let ric := fun (T : FS) p q => ∑ k, (T (e k) p q) k
          let a6G := fun (A : FH) (T : FS) u v w =>
            ∑ i : Fin n, ∑ j : Fin n, (A.inverse (EuclideanSpace.proj j)) i •
              (T (T u v (e i)) (e j) w - (2 : ℝ) • T v (e i) (T (e j) u w) +
                (2 : ℝ) • T (e i) u (T v (e j) w) + ric T (T u v w) (e i) • e j -
                ric T u (e i) • T (e j) v w - ric T v (e i) • T u (e j) w -
                ric T w (e i) • T u v (e j))
          let B := fun l j k m : Fin n => (EuclideanSpace.proj j).smulRight
            ((EuclideanSpace.proj k).smulRight ((EuclideanSpace.proj m).smulRight (e l)))
          let qQ := fun a α p => ∑ l, ∑ j, ∑ k, ∑ m, qS (B l j k m) α *
            ((a6G (G a p) (bfS a p) (e j) (e k) (e m) -
              a6G (G' a p) (aPU a p) (e j) (e k) (e m)) l)
          ∃ CQ : ℝ, 0 ≤ CQ ∧ ∀ a ∈ s, ∀ t ∈ K, ∀ z ∈ Q a,
            (∑ α : Fin dS, 2 * fS a α (t, z) * qQ a α (t, z)) ≤
              CQ * ((∑ i : Fin dH, (fH a i (t, z)) ^ 2) +
                (∑ α : Fin dS, (fS a α (t, z)) ^ 2)) := by
  classical
  let V := Qb ℝ (Fin n)
  let : Qg (V →L[ℝ] V) := inferInstance
  let : Qm ℝ (V →L[ℝ] V) := inferInstance
  let : Qg (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : Qm ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let FH := V →L[ℝ] V →L[ℝ] ℝ
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let : Qg FH := inferInstance
  let : Qm ℝ FH := inferInstance
  let : Qg FS := inferInstance
  let : Qm ℝ FS := inferInstance
  let : Qg ((V →L[ℝ] ℝ) →L[ℝ] V) := inferInstance
  let : Qm ℝ ((V →L[ℝ] ℝ) →L[ℝ] V) := inferInstance
  let BH := fun x : M => Qa (𝓡 n) x →L[ℝ]
    Qa (𝓡 n) x →L[ℝ] ℝ
  let BS := fun x : M => Qa (𝓡 n) x →L[ℝ]
    Qa (𝓡 n) x →L[ℝ] Qa (𝓡 n) x →L[ℝ] Qa (𝓡 n) x
  let : ∀ x, AddCommGroup (BH x) := inferInstance
  let : ∀ x, Module ℝ (BH x) := inferInstance
  let : ∀ x, AddCommGroup (BS x) := inferInstance
  let : ∀ x, Module ℝ (BS x) := inferInstance
  dsimp only
  intro qH qS s Q hQ J J' F F' R R' hR hR' K hK hKJ
  let c := chartAt V (M := M)
  let eH := trivializationAt FH BH
  let eS := trivializationAt FS BS
  let G := fun a (p : ℝ × V) => ((eH a) (TotalSpace.mk' FH
    ((c a).symm p.2) ((F.metric p.1).inner ((c a).symm p.2)))).2
  let G' := fun a (p : ℝ × V) => ((eH a) (TotalSpace.mk' FH
    ((c a).symm p.2) ((F'.metric p.1).inner ((c a).symm p.2)))).2
  have czX (a : M) (p : ℝ × V) : G a p =
      ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
        (V →L[ℝ] ℝ) (fun x => Qa (𝓡 n) x →L[ℝ] ℝ)
        a ((c a).symm p.2) a ((c a).symm p.2)
        ((F.metric p.1).inner ((c a).symm p.2)) := rfl
  have o3Q (a : M) (p : ℝ × V) : G' a p =
      ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
        (V →L[ℝ] ℝ) (fun x => Qa (𝓡 n) x →L[ℝ] ℝ)
        a ((c a).symm p.2) a ((c a).symm p.2)
        ((F'.metric p.1).inner ((c a).symm p.2)) := rfl
  let bfS := fun a (p : ℝ × V) => ((eS a) (TotalSpace.mk' FS
    ((c a).symm p.2) (R p.1 ((c a).symm p.2)))).2
  let aPU := fun a (p : ℝ × V) => ((eS a) (TotalSpace.mk' FS
    ((c a).symm p.2) (R' p.1 ((c a).symm p.2)))).2
  let H := fun t x => (F.metric t).inner x - (F'.metric t).inner x
  let S := fun t x => R t x - R' t x
  let hv := fun a (p : ℝ × V) => qH ((eH a) (TotalSpace.mk' FH
    ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2
  let sv := fun a (p : ℝ × V) => qS ((eS a) (TotalSpace.mk' FS
    ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let ric := fun (T : FS) p q => ∑ k, (T (e k) p q) k
  let a6G := fun (A : FH) (T : FS) u v w =>
    ∑ i : Fin n, ∑ j : Fin n, (A.inverse (EuclideanSpace.proj j)) i •
      (T (T u v (e i)) (e j) w - (2 : ℝ) • T v (e i) (T (e j) u w) +
        (2 : ℝ) • T (e i) u (T v (e j) w) + ric T (T u v w) (e i) • e j -
        ric T u (e i) • T (e j) v w - ric T v (e i) • T u (e j) w -
        ric T w (e i) • T u v (e j))
  let B : Fin n → Fin n → Fin n → Fin n → FS := fun l j k m => (EuclideanSpace.proj j).smulRight
    ((EuclideanSpace.proj k).smulRight ((EuclideanSpace.proj m).smulRight (e l)))
  let qQ := fun a α p => ∑ l, ∑ j, ∑ k, ∑ m, qS (B l j k m) α *
    ((a6G (G a p) (bfS a p) (e j) (e k) (e m) -
      a6G (G' a p) (aPU a p) (e j) (e k) (e m)) l)
  let coeff := fun a p => (n : ℝ) ^ 2 * (5 + 4 * n) *
    (‖(G a p).inverse‖ * ‖(G' a p).inverse‖ * ‖bfS a p‖ ^ 2 *
      ‖qH.symm.toContinuousLinearMap‖ +
      ‖(G' a p).inverse‖ * (‖bfS a p‖ + ‖aPU a p‖) *
        ‖qS.symm.toContinuousLinearMap‖)
  have hcoeff0 (a : M) (p : ℝ × V) : 0 ≤ coeff a p := by dsimp [coeff]; positivity
  have bfD (a : M) : (c a).source ⊆ (eH a).baseSet := by
    simp only [c, eH, V, FH, BH, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, mem_univ x⟩
  have btG (a : M) : (c a).source ⊆ (eS a).baseSet := by
    simp only [c, eS, V, FS, BS, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    exact fun x hx => ⟨hx, hx, hx, hx⟩
  obtain ⟨R0, hR0, b6h⟩ :=
    cRZ F.smooth F.connection
  obtain ⟨R1, hR1, bXj⟩ :=
    cRZ F'.smooth F'.connection
  have bSl : R0 = R := by
    funext t x
    ext u v w
    exact (hR0 t x u v w).trans (hR t x u v w).symm
  have dCQ : R1 = R' := by
    funext t x
    ext u v w
    exact (hR1 t x u v w).trans (hR' t x u v w).symm
  rw [bSl] at b6h
  rw [dCQ] at bXj
  have hlocal : ∀ a : M, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ K ×ˢ Q a, a ∈ s → coeff a p ≤ C := by
    intro a
    by_cases ha : a ∈ s
    · have hbase (z : V) (hz : z ∈ Q a) : (c a).symm z ∈
          (trivializationAt V (Qa (𝓡 n)) a).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet] using
          (c a).map_target ((hQ a ha).2 hz)
      have hi : Qi (fun p => (G a p).inverse) (K ×ˢ Q a) := by
        simp_rw [czX]
        exact
          (bI5 F.smooth a).2.2.continuousOn.comp
            (continuousOn_fst.prodMk (((c a).continuousOn_symm.mono (hQ a ha).2).comp
              continuousOn_snd (fun p hp => hp.2)))
            (fun p hp => ⟨(hKJ hp.1).1, hbase p.2 hp.2⟩)
      have hi' : Qi (fun p => (G' a p).inverse) (K ×ˢ Q a) := by
        simp_rw [o3Q]
        exact
          (bI5 F'.smooth a).2.2.continuousOn.comp
            (continuousOn_fst.prodMk (((c a).continuousOn_symm.mono (hQ a ha).2).comp
              continuousOn_snd (fun p hp => hp.2)))
            (fun p hp => ⟨(hKJ hp.1).2, hbase p.2 hp.2⟩)
      have hr : Qi (bfS a) (K ×ˢ Q a) := by
        have hh := (bvS (E := BS)
          qS R b6h a (btG a)).continuousOn.mono
            (Set.prod_mono (fun t ht => (hKJ ht).1) (hQ a ha).2)
        simpa only [Function.comp_def, bfS, ContinuousLinearEquiv.symm_apply_apply]
          using qS.symm.continuous.comp_continuousOn hh
      have hr' : Qi (aPU a) (K ×ˢ Q a) := by
        have hh := (bvS (E := BS)
          qS R' bXj a (btG a)).continuousOn.mono
            (Set.prod_mono (fun t ht => (hKJ ht).2) (hQ a ha).2)
        simpa only [Function.comp_def, aPU, ContinuousLinearEquiv.symm_apply_apply]
          using qS.symm.continuous.comp_continuousOn hh
      have hc : Qi (coeff a) (K ×ˢ Q a) :=
        continuousOn_const.mul
          ((((hi.norm.mul hi'.norm).mul (hr.norm.pow 2)).mul continuousOn_const).add
            ((hi'.norm.mul (hr.norm.add hr'.norm)).mul continuousOn_const))
      obtain ⟨b, hb⟩ := (hK.prod (hQ a ha).1).bddAbove_image hc
      refine ⟨max b 0, le_max_right _ _, ?_⟩
      intro p hp _
      exact (hb (Set.mem_image_of_mem (coeff a) hp)).trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun _ _ hs => (ha hs).elim⟩
  choose C hC0 hC using hlocal
  let C0 := ∑ a ∈ s, C a
  have vO1 : 0 ≤ C0 := Finset.sum_nonneg (fun a _ => hC0 a)
  have hbound (a : M) (ha : a ∈ s) (p : ℝ × V) (hp : p ∈ K ×ˢ Q a) :
      coeff a p ≤ C0 := (hC a p hp ha).trans
        (Finset.single_le_sum (fun b _ => hC0 b) ha)
  let theta := fun α : Fin dS => ∑ l, ∑ j, ∑ k, ∑ m, |qS (B l j k m) α|
  let T := ∑ α, theta α
  have aWv (α : Fin dS) : 0 ≤ theta α := by dsimp [theta]; positivity
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun α _ => aWv α)
  refine ⟨3 * T * C0, by positivity, ?_⟩
  intro a ha t ht z hz
  let p : ℝ × V := (t, z)
  have hp : p ∈ K ×ˢ Q a := ⟨ht, hz⟩
  have hzt : z ∈ (c a).target := (hQ a ha).2 hz
  have hx : (c a).symm z ∈
      (trivializationAt V (Qa (𝓡 n)) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using (c a).map_target hzt
  have hGi : (G a p).IsInvertible := by
    rw [czX]
    exact
      (bI5 F.smooth a).1 (t, (c a).symm z) hx
  have vO2 : (G' a p).IsInvertible := by
    rw [o3Q]
    exact
      (bI5 F'.smooth a).1 (t, (c a).symm z) hx
  have hh : qH (G a p - G' a p) = hv a p := by
    dsimp only [hv, H]
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eH a) _
      (bfD a ((c a).map_target hzt)), map_sub]
    simp only [map_sub]
    rfl
  have hs : qS (bfS a p - aPU a p) = sv a p := by
    dsimp only [sv, S]
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eS a) _
      (btG a ((c a).map_target hzt)), map_sub]
    simp only [map_sub]
    rfl
  have ae30 : ‖G a p - G' a p‖ ≤
      ‖qH.symm.toContinuousLinearMap‖ * ‖hv a p‖ := by
    have h := qH.symm.toContinuousLinearMap.le_opNorm (hv a p)
    simpa only [← hh, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using h
  have h98 : ‖bfS a p - aPU a p‖ ≤
      ‖qS.symm.toContinuousLinearMap‖ * ‖sv a p‖ := by
    have h := qS.symm.toContinuousLinearMap.le_opNorm (sv a p)
    simpa only [← hs, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using h
  have he (i : Fin n) : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
  have z8 (l j k m : Fin n) :
      |(a6G (G a p) (bfS a p) (e j) (e k) (e m) -
        a6G (G' a p) (aPU a p) (e j) (e k) (e m)) l| ≤
        C0 * (‖hv a p‖ + ‖sv a p‖) := by
    have h := lyV
      (G a p) (G' a p) hGi vO2 (bfS a p) (aPU a p) (e j) (e k) (e m)
    change ‖a6G (G a p) (bfS a p) (e j) (e k) (e m) -
      a6G (G' a p) (aPU a p) (e j) (e k) (e m)‖ ≤ _ at h
    simp only [he, mul_one] at h
    have jU := PiLp.norm_apply_le
      (a6G (G a p) (bfS a p) (e j) (e k) (e m) -
        a6G (G' a p) (aPU a p) (e j) (e k) (e m)) l
    rw [Real.norm_eq_abs] at jU
    refine (jU.trans h).trans ?_
    calc
      _ ≤ (n : ℝ) ^ 2 * (5 + 4 * n) *
          (‖(G a p).inverse‖ * (‖qH.symm.toContinuousLinearMap‖ * ‖hv a p‖) *
              ‖(G' a p).inverse‖ * ‖bfS a p‖ ^ 2 +
            ‖(G' a p).inverse‖ * (‖bfS a p‖ + ‖aPU a p‖) *
              (‖qS.symm.toContinuousLinearMap‖ * ‖sv a p‖)) := by gcongr
      _ ≤ coeff a p * (‖hv a p‖ + ‖sv a p‖) := by
        dsimp only [coeff]
        nlinarith [mul_nonneg
          (show 0 ≤ (n : ℝ)^2 * (5 + 4*n) * ‖(G a p).inverse‖ *
            ‖(G' a p).inverse‖ * ‖bfS a p‖^2 * ‖qH.symm.toContinuousLinearMap‖
            by positivity) (norm_nonneg (sv a p)),
          mul_nonneg (show 0 ≤ (n : ℝ)^2 * (5 + 4*n) * ‖(G' a p).inverse‖ *
            (‖bfS a p‖ + ‖aPU a p‖) * ‖qS.symm.toContinuousLinearMap‖
            by positivity) (norm_nonneg (hv a p))]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound a ha p hp) (by positivity)
  have hq (α : Fin dS) : |qQ a α p| ≤
      theta α * (C0 * (‖hv a p‖ + ‖sv a p‖)) := by
    dsimp only [qQ, theta]
    simp only [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro l _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro m _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (z8 l j k m) (abs_nonneg _)
  have hpoint (α : Fin dS) : 2 * sv a p α * qQ a α p ≤
      2 * ‖sv a p‖ * (theta α * (C0 * (‖hv a p‖ + ‖sv a p‖))) := by
    have gAc : |sv a p α| ≤ ‖sv a p‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (sv a p) α
    calc
      _ ≤ |2 * sv a p α * qQ a α p| := le_abs_self _
      _ = 2 * |sv a p α| * |qQ a α p| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ _ := by gcongr; exact hq α
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun α _ => hpoint α)
  have hright : (∑ α : Fin dS,
      2 * ‖sv a p‖ * (theta α * (C0 * (‖hv a p‖ + ‖sv a p‖)))) =
      T * C0 * (2 * ‖sv a p‖ * (‖hv a p‖ + ‖sv a p‖)) := by
    dsimp only [T]
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    ring
  rw [hright] at hsum
  have aRM : 2 * ‖sv a p‖ * (‖hv a p‖ + ‖sv a p‖) ≤
      3 * (‖hv a p‖ ^ 2 + ‖sv a p‖ ^ 2) := by
    nlinarith [sq_nonneg (‖hv a p‖ - ‖sv a p‖), sq_nonneg ‖hv a p‖]
  have hfinal := hsum.trans
    (mul_le_mul_of_nonneg_left aRM (mul_nonneg hT0 vO1))
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hfinal
  change (∑ α : Fin dS, 2 * sv a p α * qQ a α p) ≤
    3 * T * C0 * ((∑ i : Fin dH, (hv a p i) ^ 2) +
      (∑ α : Fin dS, (sv a p α) ^ 2))
  nlinarith only [hfinal]
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vOz
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x0 x : M)
    (hx : x ∈ (trivializationAt (Qb ℝ (Fin n))
      (Qa (𝓡 n)) x0).baseSet)
    (R0 : Qa (𝓡 n) x →L[ℝ] Qa (𝓡 n) x →L[ℝ]
      Qa (𝓡 n) x →L[ℝ] Qa (𝓡 n) x)
    (hR : ∀ u v w, R0 u v w = D.curvature x u v w)
    (u v w : Qa (𝓡 n) x) :
    let V := Qb ℝ (Fin n)
    letI : Qg (V →L[ℝ] V) := inferInstance
    letI : Qm ℝ (V →L[ℝ] V) := inferInstance
    letI : Qg (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : Qm ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let e := trivializationAt V (Qa (𝓡 n)) x0
    let A := e.linearEquivAt ℝ x hx
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BS := fun y : M => Qa (𝓡 n) y →L[ℝ]
      Qa (𝓡 n) y →L[ℝ] Qa (𝓡 n) y →L[ℝ] Qa (𝓡 n) y
    let T := ((trivializationAt FS BS x0) (TotalSpace.mk' FS x R0)).2
    let G := ContinuousLinearMap.inCoordinates V (Qa (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => Qa (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let R := D.curvature x
    let L := fun r s : Qa (𝓡 n) x =>
      R (R u v r) s w - (2 : ℝ) • R v r (R s u w) +
        (2 : ℝ) • R r u (R v s w) + D.e4 x (R u v w) r • s -
        D.e4 x u r • R s v w - D.e4 x v r • R u s w -
        D.e4 x w r • R u v s
    let e0 := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
    let ric := fun p q : V => ∑ k, (T (e0 k) p q) k
    A (∑ i : Fin n, ∑ j : Fin n, a i j • L (E i x) (E j x)) =
      ∑ i : Fin n, ∑ j : Fin n, a i j •
        (T (T (A u) (A v) (e0 i)) (e0 j) (A w) -
          (2 : ℝ) • T (A v) (e0 i) (T (e0 j) (A u) (A w)) +
          (2 : ℝ) • T (e0 i) (A u) (T (A v) (e0 j) (A w)) +
          ric (T (A u) (A v) (A w)) (e0 i) • e0 j -
          ric (A u) (e0 i) • T (e0 j) (A v) (A w) -
          ric (A v) (e0 i) • T (A u) (e0 j) (A w) -
          ric (A w) (e0 i) • T (A u) (A v) (e0 j)) := by
  classical
  let V := Qb ℝ (Fin n)
  let : Qg (V →L[ℝ] V) := inferInstance
  let : Qm ℝ (V →L[ℝ] V) := inferInstance
  let : Qg (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : Qm ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let e := trivializationAt V (Qa (𝓡 n)) x0
  let A := e.linearEquivAt ℝ x hx
  let b0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b0
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let BS := fun y : M => Qa (𝓡 n) y →L[ℝ]
    Qa (𝓡 n) y →L[ℝ] Qa (𝓡 n) y →L[ℝ] Qa (𝓡 n) y
  let eS := trivializationAt FS BS x0
  let T : FS := (eS (TotalSpace.mk' FS x R0)).2
  let e0 := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have oq (p q r : V) : T p q r = A (R0 (A.symm p) (A.symm q) (A.symm r)) := by
    have dSt : x ∈ (trivializationAt (V →L[ℝ] V)
        (fun y : M => Qa (𝓡 n) y →L[ℝ] Qa (𝓡 n) y) x0).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hx, hx⟩
    dsimp only [T, eS]
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := V →L[ℝ] V)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y)
      hx hx dSt]
    rw [Trivialization.linearMapAt_apply, if_pos dSt, hom_trivializationAt_apply]
    change ContinuousLinearMap.inCoordinates V (Qa (𝓡 n)) V
      (Qa (𝓡 n)) x0 x x0 x (R0 (e.symm x p) (e.symm x q)) r = _
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply]
    rw [Trivialization.symmL_apply (R := ℝ) e hx r, e.linearMapAt_def_of_mem hx]
    rfl
  have kq (p q r : Qa (𝓡 n) x) :
      A (D.curvature x p q r) = T (A p) (A q) (A r) := by
    rw [oq]
    simp only [LinearEquiv.symm_apply_apply, hR]
  have hframe (i : Fin n) : A (E i x) = e0 i := by
    change A (e.localFrame b0 i x) = e0 i
    rw [e.localFrame_apply_of_mem_baseSet b0 (i := i) hx]
    simp only [Trivialization.basisAt, Module.Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply, b0,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact A.apply_symm_apply (e0 i)
  have m5 (p q : Qa (𝓡 n) x) :
      D.e4 x p q = ∑ k : Fin n, (T (e0 k) (A p) (A q)) k := by
    let b := (PiLp.basisFun 2 ℝ (Fin n)).map A.symm
    have azW (z : Qa (𝓡 n) x) (k : Fin n) : b.repr z k = (A z) k := by
      simp [b, Module.Basis.map_repr, PiLp.basisFun_repr]
    have hb (k : Fin n) : A (b k) = e0 k := by
      simp only [b, Module.Basis.map_apply, PiLp.basisFun_apply,
        LinearEquiv.apply_symm_apply, e0]
    rw [cR3 D x p q b]
    simp only [azW, kq, hb]
  dsimp only
  change A (∑ i : Fin n, ∑ j : Fin n, _ • _) = _
  dsimp only [E, b0, e0, e, V] at hframe
  simp only [map_sum, map_smul, map_sub, map_add, kq, m5, hframe]
  rfl
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
open Poincare.Geometry.avP.Operator Poincare.aPh
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private instance afpe (x : M) :
    FiniteDimensional ℝ (Qa (𝓡 n) x) := by
  unfold TangentSpace
  infer_instance
noncomputable def bed (D : aO g) :
    r6 n M 2 :=
  fun x v => (D.aF x / 2) * g.inner x (v 0) (v 1) -
    D.e4 x (v 0) (v 1)
theorem eWC
    (D : aO g) (hD : D.adt) :
    vX D.bed := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hscalar : Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ D.aF := by
    change Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x => ∑ i, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i))
    have hs := (hD.2.1.ak7 (g := g)).2 Set.univ isOpen_univ
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    simpa [contMDiffOn_univ, RiemannianMetric.ak7, aO.aF,
      v9] using hs
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hD.2.1.1 x
    refine ⟨(D.aF x / 2) •
      aei.toMultilinear (aei.bOI (LinearMap.id :
        Qa (𝓡 n) x →ₗ[ℝ] Qa (𝓡 n) x)) - A, ?_⟩
    intro v
    change _ = (D.aF x / 2) * inner ℝ (v 0) (v 1) - A v
    exact congrArg ((D.aF x / 2) * g.inner x (v 0) (v 1) - ·) (hA v)
  · intro U hU X hX
    exact ((hscalar.contMDiffOn.div_const 2).mul
      ((hX 0).inner_bundle (hX 1))).sub (hD.2.1.2 U hU X hX)
noncomputable def a4s (D : aO g)
    (hD : D.adt) (x : M) :
    aei (Qa (𝓡 n) x) 2 :=
  aei.toMultilinear.symm
    (Classical.choose ((D.eWC hD).1 x))
@[simp] theorem cJR (D : aO g)
    (hD : D.adt) (x : M)
    (v : Fin 2 → Qa (𝓡 n) x) :
    D.a4s hD x v = D.bed x v :=
  (Classical.choose_spec
    ((D.eWC hD).1 x) v).symm
theorem pE0 (D : aO g)
    (hD : D.adt) (x : M) (v w : Qa (𝓡 n) x) :
    D.bed x ![v, w] =
      D.bed x ![w, v] := by
  change _ * g.inner x v w - D.e4 x v w =
    _ * g.inner x w v - D.e4 x w v
  rw [g.symm, (hD.2.2.2.1 x v w v w).2.2.2]
end PoincareMT.aO
namespace Poincare.Geometry.avP.Operator
private theorem yUf
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j) (i j : Fin 3) :
    bxm R i j =
      Matrix.trace (bxm R) * (if i = j then 1 else 0) -
        ∑ p, R i p j p := by
  have mhp (i k l) : R i i k l = 0 := by linarith [fO i i k l]
  have mhq (i j k) : R i j k k = 0 := by linarith [hlast i j k k]
  have hswap (i j) : R i j i j = R j i j i := by
    rw [fO, hlast j i i j, neg_neg]
  fin_cases i <;> fin_cases j <;>
    simp [bxm, Matrix.trace, Fin.sum_univ_succ, aFG, aFH,
      mhp, mhq]
  · linarith [hswap 0 2]
  · linarith [fO 0 2 1 2, hpair 2 0 1 2]
  · linarith [hlast 0 1 2 1, hpair 0 1 1 2]
  · linarith [hlast 1 2 0 2, hpair 1 2 2 0]
  · linarith [hswap 1 0]
  · linarith [fO 1 0 2 0, hpair 0 1 2 0]
  · linarith [fO 2 1 0 1, hpair 1 2 0 1]
  · linarith [hlast 2 0 1 0, hpair 2 0 0 1]
  · linarith [hswap 2 1]
end Poincare.Geometry.avP.Operator
namespace PoincareMT.aO
variable {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private instance afpf (x : M) :
    FiniteDimensional ℝ (Qa (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
private theorem qaK (D : aO g)
    (hD : D.adt) (x : M) (u v w z : Qa (𝓡 3) x) :
    D.jW x u v w z = -D.jW x v u w z := by
  rw [(hD.2.2.2.1 x u v w z).2.1, (hD.2.2.2.1 x w z u v).1,
    (hD.2.2.2.1 x w z v u).2.1]
theorem gKQ [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (b : OrthonormalBasis (Fin 3) ℝ (Qa (𝓡 3) x))
      (u v : Qa (𝓡 3) x),
      D.e4 x u v = ∑ p, D.jW x u (b p) v (b p) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b u v
  have hswap (a c : Qa (𝓡 3) x) :
      D.jW x u a v c = D.jW x a u c v := by
    rw [qaK D hD x,
      (hD.2.2.2.1 x a u v c).1, neg_neg]
  simp only [e4, hswap]
  exact bRM
    (D.a3N x u v) (g.orthonormalBasis x) b
theorem fW1 [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (b : OrthonormalBasis (Fin 3) ℝ (Qa (𝓡 3) x)) (i j : Fin 3),
      D.a4s hD x ![b i, b j] =
        bxm (fun i j k l => D.jW x (b i) (b j) (b k) (b l)) i j := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b i j
  rw [cJR]
  change (D.aF x / 2) * inner ℝ (b i) (b j) - D.e4 x (b i) (b j) = _
  rw [b.inner_eq_ite, D.gKQ hD x b,
    D.fW2 hD x b,
    gll]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (yUf _
    (fun i j k l => qaK D hD x (b i) (b j) (b k) (b l))
    (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).1)
    (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1) i j).symm
theorem mcr [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 3) ℝ (Qa (𝓡 3) x),
      D.a4s hD x = aei.transport b.repr.symm 2
        (aei.bOI (bBQ
          (fun i j k l => D.jW x (b i) (b j) (b k) (b l)))) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  apply aei.toMultilinear.injective
  apply Module.Basis.ext_multilinear (fun _ => b.toBasis)
  intro v
  have hv : (fun i => b.toBasis (v i)) = ![b (v 0), b (v 1)] := by
    ext i; fin_cases i <;> rfl
  simp only [aei.toMultilinear_apply, hv]
  rw [D.fW1 hD x b]
  simp [aei.jox, aei.bOI,
    OrthonormalBasis.repr_self, bBQ, Matrix.toLpLin_apply,
    EuclideanSpace.inner_single_left, Matrix.mulVec_single, Matrix.col]
theorem j1x [T2Space M]
    (D : aO g) (hD : D.adt) (x : M)
    (hn : Module.finrank ℝ (Qa (𝓡 3) x) = 3)
    {t : ℝ} (ht : 0 ≤ t) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    D.a4s hD x ∈ ba8 hn t ↔
      (D.aF x / 2, D.agn x) ∈ b2C t := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := (g.orthonormalBasis x).reindex (finCongr hn)
  rw [D.mcr hD x b,
    j1y (by simp) hn b.repr.symm ht,
    mhr]
  exact D.qaL hD x t b
theorem yUg [T2Space M]
    (D : aO g) (hD : D.adt) (x : M)
    (hn : Module.finrank ℝ (Qa (𝓡 3) x) = 3)
    {t : ℝ} (ht : 0 ≤ t)
    (htrace : -6 / (1 + 4 * t) ≤ D.aF x)
    (hlog : 0 < D.agn x →
      2 * D.agn x *
        (Real.log (D.agn x) + Real.log (1 + t) - 3) ≤
          D.aF x) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (1 + t) • D.a4s hD x ∈ ba8 hn 0 := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply (j1z hn ht _).mp
  apply (D.j1x hD x hn ht).mpr
  apply PoincareMT.yUh ht
  · nlinarith [htrace]
  · intro hX
    nlinarith [hlog hX]
theorem yUi [T2Space M]
    (D : aO g) (hD : D.adt) (x : M)
    (hn : Module.finrank ℝ (Qa (𝓡 3) x) = 3)
    {t : ℝ} (ht : 0 ≤ t) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (1 + t) • D.a4s hD x ∈ ba8 hn 0 →
      0 < D.agn x →
        2 * D.agn x *
          (Real.log (D.agn x) + Real.log (1 + t) - 3) ≤
            D.aF x := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro hmem
  let b := (g.orthonormalBasis x).reindex (finCongr hn)
  apply D.yUj hD x ht
    b
  apply (j1A _ ht _).mp
  apply (D.qaL hD x t b).mpr
  exact (D.j1x hD x hn ht).mp
    ((j1z hn ht _).mpr hmem)
end PoincareMT.aO
end
section
set_option autoImplicit true
namespace Poincare.aPh
noncomputable section
open PoincareMT aei
open Set
open scoped ContDiff _root_.Topology NNReal _root_.InnerProductSpace
variable {E : Type*} [Qg E] [Qx ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def byZ (T : aei E 2) : aei E 2 :=
  a7F
    ((bwo (a7F.symm T).toLinearMap).toContinuousLinearMap)
@[simp] theorem iDW (A : E →ₗ[ℝ] E) :
    byZ (bOI A) = bOI (bwo A) := by
  have hA := kVO A.toContinuousLinearMap
  simp only [LinearMap.coe_toContinuousLinearMap] at hA
  simp only [byZ, hA, LinearMap.coe_toContinuousLinearMap,
    fHj]
noncomputable def dVM (t : ℝ) (T : aei E 2) : aei E 2 :=
  (1 + t)⁻¹ • (T + byZ T)
theorem yUq
    {F : Type*} [Qg F] [Qx ℝ F]
    [FiniteDimensional ℝ F] (e : E ≃ₗ[ℝ] F) (A : E →ₗ[ℝ] E) :
    bwo (e.conj A) = e.conj (bwo A) := by
  have hmul : e.conj (A * A) = e.conj A * e.conj A := e.conj_comp A A
  have hone : e.conj (1 : E →ₗ[ℝ] E) = 1 := e.conj_id
  simp only [bwo, map_add, map_sub, map_nsmul, map_smul,
    LinearMap.trace_conj', hone, ← hmul]
theorem iB9
    {F : Type*} [Qg F] [Qx ℝ F]
    [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (T : aei E 2) :
    byZ (transport e 2 T) = transport e 2 (byZ T) := by
  obtain ⟨A, rfl⟩ := (a7F (E := E)).surjective T
  rw [fHj, joy,
    iDW, iDW,
    joy, yUq]
theorem yUr
    {F : Type*} [Qg F] [Qx ℝ F]
    [FiniteDimensional ℝ F] (e : E ≃ₗᵢ[ℝ] F) (t : ℝ) (T : aei E 2) :
    dVM t (transport e 2 T) =
      transport e 2 (dVM t T) := by
  simp only [dVM, iB9, map_smul, map_add]
theorem qaN :
    ContDiff ℝ ∞ (byZ (E := E)) := by
  unfold byZ
  exact (a7F (E := E)).contDiff.comp
    ((mcq (E := E)).comp
      (a7F (E := E)).symm.contDiff)
theorem yzl
    (K : Set (aei E 2)) (hK : Qy K) (hconv : Convex ℝ K) :
    ∃ C : ℝ≥0, Qw C (byZ (E := E)) K := by
  exact qaN.contDiffOn.exists_lipschitzOnWith
    (by simp) hconv hK
theorem yUs (R : ℝ) :
    ∃ C : ℝ≥0, ∀ t : ℝ, 0 ≤ t →
      Qw C (dVM (E := E) t) (Metric.closedBall 0 R) := by
  obtain ⟨C, hC⟩ := (contDiff_id.add (qaN (E := E))).contDiffOn
    |>.exists_lipschitzOnWith (by simp) (convex_closedBall (0 : aei E 2) R)
      (isCompact_closedBall 0 R)
  refine ⟨C, fun t ht => LipschitzOnWith.of_dist_le_mul fun T hT S hS => ?_⟩
  have ht0 : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
  have ht1 : (1 + t)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
  calc
    dist (dVM t T) (dVM t S) =
        (1 + t)⁻¹ * dist (T + byZ T) (S + byZ S) := by
      simp only [dVM, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht0]
    _ ≤ dist (T + byZ T) (S + byZ S) :=
      mul_le_of_le_one_left dist_nonneg ht1
    _ ≤ C * dist T S := hC.dist_le_mul T hT S hS
theorem yUt
    {B : Type*} {V : B → Type*} [∀ x, Qg (V x)]
    [∀ x, Qx ℝ (V x)] [∀ x, FiniteDimensional ℝ (V x)]
    (hn : ∀ x, Module.finrank ℝ (V x) = 3) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ x t, 0 ≤ t →
      Qw C (dVM (E := V x) t) (Metric.closedBall 0 R) := by
  obtain ⟨C, hC⟩ := yUs
    (E := Qb ℝ (Fin 3)) R
  refine ⟨C, fun x t ht => ?_⟩
  let b : OrthonormalBasis (Fin 3) ℝ (V x) :=
    (stdOrthonormalBasis ℝ (V x)).reindex (finCongr (hn x))
  let e := transport b.repr 2
  apply LipschitzOnWith.of_dist_le_mul
  intro T hT S hS
  have hT' : e T ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hT
  have hS' : e S ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hS
  have h := (hC t ht).dist_le_mul (e T) hT' (e S) hS'
  simpa only [e, yUr, LinearIsometryEquiv.dist_map] using h
theorem mcl
    (hn : Module.finrank ℝ E = 3) {t : ℝ} (ht : 0 ≤ t)
    {T : aei E 2} (hT : T ∈ ba8 hn 0)
    (l : (aei E 2) →L[ℝ] ℝ)
    (hsupport : ∀ S ∈ ba8 hn 0, l (S - T) ≤ 0) :
    l ((1 + t)⁻¹ • (T + byZ T)) ≤ 0 := by
  let A : E →L[ℝ] E := a7F.symm T
  let l' : (E →L[ℝ] E) →L[ℝ] ℝ :=
    l.comp (a7F (E := E)).toContinuousLinearMap
  have hA : A ∈ cT2 hn 0 := hT
  have hsupport' : ∀ B ∈ cT2 hn 0, l' (B - A) ≤ 0 := by
    intro B hB
    have hmem : a7F B ∈ ba8 hn 0 := by
      change a7F.symm (a7F B) ∈ cT2 hn 0
      simpa using hB
    change l (a7F (B - A)) ≤ 0
    rw [map_sub]
    simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using
      hsupport (a7F B) hmem
  have h := yUu hn ht hA l' hsupport'
  change l (a7F
    ((1 + t)⁻¹ • (A +
      (bwo A.toLinearMap).toContinuousLinearMap))) ≤ 0 at h
  simpa [byZ, A, l', map_add, map_smul] using h
theorem yUv
    (hn : Module.finrank ℝ E = 3) {t : ℝ} (ht : 0 ≤ t)
    {q : aei E 2 × aei E 2}
    (hq : q ∈ Poincare.acI.bV7 (ba8 hn 0)) :
    ⟪q.2, dVM t q.1⟫_ℝ ≤ 0 := by
  exact mcl hn ht hq.1
    (innerSL ℝ q.2) hq.2.2
end
end Poincare.aPh
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter Metric
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uZf [T2Space M]
    {J : Set ℝ} {a b : ℝ} (hab : a < b) (F : bY n M J)
    (hJ : Icc a b ⊆ J) (f v : ℝ → M → ℝ)
    (hf : Qi (Function.uncurry f) (Icc a b ×ˢ univ))
    (hderiv : ∀ t ∈ Icc a b, ∀ x : M,
      Ja (fun s ↦ f s x) (v t x) (Icc a b) t)
    (hsmooth : ∀ t ∈ Icc a b, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f t))
    (hnonneg : ∀ t ∈ Icc a b, ∀ x : M, 0 ≤ f t x)
    (aoC : ∀ t ∈ Ioc a b, ∀ x : M,
      (F.connection t).laplacian (f t) x ≤ v t x)
    (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → ∀ y ∈ U, ∀ z ∈ U,
        0 < f s y → 0 < f t z := by
  let E := Qb ℝ (Fin n)
  let e := extChartAt (𝓡 n) p
  obtain ⟨rho, jD, htarget⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds (mem_extChartAt_target p))
  let R : ℝ := rho / 4
  have hR : 0 < R := by dsimp [R]; positivity
  have hball : closedBall (e p) (3 * R) ⊆ e.target :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans htarget
  let U : Set M := e.source ∩ e ⁻¹' ball (e p) (R / 4)
  have hU : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) isOpen_ball
  refine ⟨U, hU, ⟨mem_extChartAt_source p, mem_ball_self (by positivity)⟩, ?_⟩
  intro s t has hst htb y hy z hz mo
  have hyS : y ∈ e.source := hy.1
  have hzS : z ∈ e.source := hz.1
  have hyR : dist (e y) (e p) < R / 4 := hy.2
  have hzR : dist (e z) (e p) < R / 4 := hz.2
  have hzy : ‖e z - e y‖ < R / 2 := by
    have h := dist_triangle (e z) (e p) (e y)
    rw [dist_comm (e p) (e y)] at h
    have hd : dist (e z) (e y) < R / 2 := by linarith
    simpa only [dist_eq_norm] using hd
  have uZg : closedBall (e y) R ⊆ e.target :=
    (closedBall_subset_closedBall' (by linarith : R + dist (e y) (e p) ≤ 3 * R)).trans hball
  let C : Set M := e.symm '' closedBall (e y) R
  obtain ⟨hC, hCU, hmem, hinterior⟩ := uZe p (e y) hR uZg
  have hzC : z ∈ C := (hmem z hzS).2 (by linarith)
  have d7B : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hs : s ∈ Icc a b := d7B ⟨le_rfl, hst.le⟩
  let epsilon : ℝ := f s y / 2
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hcont : ContinuousAt (fun w : E ↦ f s (e.symm w)) (e y) :=
    (hsmooth s hs).continuous.continuousAt.comp (continuousAt_extChartAt_symm' hyS)
  have aqD : {w : E | epsilon < f s (e.symm w)} ∈ 𝓝 (e y) := by
    apply hcont.preimage_mem_nhds
    apply Ioi_mem_nhds
    rw [e.left_inv hyS]
    dsimp [epsilon]
    linarith
  obtain ⟨delta, hdelta, ljC⟩ := Metric.mem_nhds_iff.mp aqD
  let r : ℝ := min (R / 4) (delta / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r < R / 2 := by
    have h : r ≤ R / 4 := min_le_left _ _
    linarith
  have jzr : r < delta := by
    have h : r ≤ delta / 2 := min_le_right _ _
    linarith
  have bOk : r ^ 2 < (R / 2) ^ 2 := (sq_lt_sq₀ hr.le (by positivity)).2 hrR
  let q : M → ℝ := fun x ↦ r ^ 2 - ‖e x - e y‖ ^ 2
  let speed : ℝ := ((R / 2) ^ 2 - r ^ 2) / (t - s)
  have oM : 0 < speed := div_pos (sub_pos.mpr bOk) (sub_pos.mpr hst)
  have uZh : speed * (t - s) = (R / 2) ^ 2 - r ^ 2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne')
  have hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q e.source :=
    uZd p (e y) r
  have aFj : ∀ tau ∈ Icc s t, ∀ x ∈ C,
      q x + speed * (tau - s) = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x ≠ 0 := by
    intro tau kB x hx hzero
    apply ljA p (e y) r (hCU hx)
    intro heq
    change e x = e y at heq
    have hqx : q x = r ^ 2 := by simp [q, heq]
    rw [hqx] at hzero
    have hmul : 0 ≤ speed * (tau - s) := mul_nonneg oM.le (sub_nonneg.mpr kB.1)
    nlinarith [sq_pos_of_pos hr]
  have fq : ∀ tau ∈ Icc s t, ∀ x ∈ C \ interior C,
      q x + speed * (tau - s) ≤ 0 := by
    intro tau kB x hx
    have hnorm : ‖e x - e y‖ = R := le_antisymm ((hmem x (hCU hx.1)).mp hx.1)
      (le_of_not_gt (fun hlt ↦ hx.2 (hinterior x (hCU hx.1) hlt)))
    have hmul : speed * (tau - s) ≤ speed * (t - s) :=
      mul_le_mul_of_nonneg_left (by linarith [kB.2]) oM.le
    change r ^ 2 - ‖e x - e y‖ ^ 2 + speed * (tau - s) ≤ 0
    rw [hnorm]
    nlinarith [sq_nonneg R]
  have oC : ∀ x ∈ C, epsilon * expNegInvGlue (q x) ≤ f s x := by
    intro x hx
    by_cases hqx : q x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hqx, mul_zero]
      exact hnonneg s hs x
    · have hpos : 0 < q x := lt_of_not_ge hqx
      have hsq : ‖e x - e y‖ ^ 2 < r ^ 2 := by
        dsimp [q] at hpos
        linarith
      have hnorm : ‖e x - e y‖ < r := (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hsq
      have ljD : epsilon ≤ f s x := by
        have h := ljC (mem_ball_iff_norm.mpr (hnorm.trans jzr))
        change epsilon < f s (e.symm (e x)) at h
        rw [e.left_inv (hCU hx)] at h
        exact h.le
      have aDT : expNegInvGlue (q x) ≤ 1 := by
        rw [expNegInvGlue, if_neg hqx]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hpos.le))
      calc
        epsilon * expNegInvGlue (q x) ≤ epsilon * 1 :=
          mul_le_mul_of_nonneg_left aDT hepsilon.le
        _ = epsilon := mul_one _
        _ ≤ f s x := ljD
  obtain ⟨A, _, hbar⟩ := uZi hst F (d7B.trans hJ)
    (isOpen_extChartAt_source p) hC hCU hq aFj f v
    (hf.mono (prod_mono d7B (subset_univ C)))
    (fun tau kB x _ ↦ (hderiv tau (d7B kB) x).mono d7B)
    (fun tau kB ↦ (hsmooth tau (d7B kB)).contMDiffOn)
    (fun tau kB x _ ↦ hnonneg tau (d7B kB) x)
    (fun tau kB x _ ↦ aoC tau ⟨has.trans_lt kB.1, kB.2.trans htb⟩ x)
    fq
  have mK := hbar epsilon hepsilon.le oC t ⟨hst.le, le_rfl⟩ z hzC
  have ljE : 0 < q z + speed * (t - s) := by
    have hsq : ‖e z - e y‖ ^ 2 < (R / 2) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).2 hzy
    dsimp [q]
    linarith
  exact (mul_pos (mul_pos hepsilon (Real.exp_pos _))
    (expNegInvGlue.pos_of_pos ljE)).trans_le mK
theorem ljt [T2Space M] [Qo M]
    {J : Set ℝ} {a b : ℝ} (hab : a < b) (F : bY n M J)
    (hJ : Icc a b ⊆ J) (f v : ℝ → M → ℝ)
    (hf : Qi (Function.uncurry f) (Icc a b ×ˢ univ))
    (hderiv : ∀ t ∈ Icc a b, ∀ x : M,
      Ja (fun s ↦ f s x) (v t x) (Icc a b) t)
    (hsmooth : ∀ t ∈ Icc a b, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f t))
    (hnonneg : ∀ t ∈ Icc a b, ∀ x : M, 0 ≤ f t x)
    (aoC : ∀ t ∈ Ioc a b, ∀ x : M,
      (F.connection t).laplacian (f t) x ≤ v t x)
    (p : M) (hp : 0 < f a p) : ∀ x : M, 0 < f b x := by
  exact ljB hab f
    (fun t ht ↦ (hsmooth t ht).continuous)
    (uZf hab F hJ f v hf hderiv hsmooth hnonneg aoC) p hp
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral NNReal
namespace PoincareMT.acL
theorem yYv {X : Type*} [Qq X]
    [CompleteSpace X] {a b : ℝ} (hab : a < b) (f : ℝ → X) {L : ℝ≥0}
    (hf : Qw L f (Ioc a b)) :
    ∃ g : ℝ → X, Qi g (Icc a b) ∧ EqOn g f (Ioc a b) ∧
      Qw L g (Icc a b) := by
  have hclosure : closure (Ioc a b) = Icc a b := closure_Ioc hab.ne
  have hlim (x : ℝ) (hx : x ∈ Icc a b) : ∃ y, Tendsto f (𝓝[Ioc a b] x) (𝓝 y) := by
    have hx' : x ∈ closure (Ioc a b) := by rwa [hclosure]
    haveI : NeBot (𝓝[Ioc a b] x) := mem_closure_iff_nhdsWithin_neBot.mp hx'
    apply cauchy_map_iff_exists_tendsto.mp
    exact (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hf.uniformContinuousOn
      inf_le_right
  let g := extendFrom (Ioc a b) f
  have hgc : Qi g (Icc a b) :=
    continuousOn_extendFrom (by rw [hclosure]) hlim
  have hgeq : EqOn g f (Ioc a b) := extendFrom_extends hf.continuousOn
  refine ⟨g, hgc, hgeq, ?_⟩
  have zO : Qw L g (Ioc a b) := by
    intro x hx y hy
    rw [hgeq hx, hgeq hy]
    exact hf hx hy
  rw [← hclosure] at hgc ⊢
  exact zO.closure hgc
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem yYu [Qo M] [T3Space M]
    (g : RiemannianMetric n M) {a b L : ℝ} (hL : 0 ≤ L) {U : Set ℝ}
    (hU : IsOpen U) (hIU : Ioc a b ⊆ U) (α : ℝ → M)
    (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α U)
    (hbound : ∀ s ∈ Ioc a b, apu g α s ≤ L) :
    letI : Qq M := byY g
    Qw ⟨Real.sqrt L, Real.sqrt_nonneg _⟩ α (Ioc a b) := by
  letI : Qq M := byY g
  have aj4 (s : ℝ) (hs : s ∈ Ioc a b) (t : ℝ) (ht : t ∈ Ioc a b)
      (hst : s ≤ t) : dist (α s) (α t) ≤ Real.sqrt L * (t - s) := by
    rcases hst.eq_or_lt with heq | hst
    · subst t
      simp only [dist_self, sub_self, mul_zero, le_refl]
    have hsub : Icc s t ⊆ Ioc a b := fun r hr ↦ ⟨hs.1.trans_le hr.1, hr.2.trans ht.2⟩
    have ecB := hsub.trans hIU
    have hqc := (drd g hU hα).mono ecB
    have hE : Qt (apu g α) volume s t :=
      hqc.intervalIntegrable_of_Icc hst.le
    have zQ : (∫ r in s..t, apu g α r) ≤ L * (t - s) := by
      calc
        _ ≤ ∫ _r in s..t, L := intervalIntegral.integral_mono_on hst.le hE
          intervalIntegrable_const (fun r hr ↦ hbound r (hsub hr))
        _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h := qa9 g hst (hα.continuousOn.mono ecB)
      (hα.mono (Ioo_subset_Icc_self.trans ecB)) hE zQ
      s ⟨le_rfl, hst.le⟩ t ⟨hst.le, le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hst.le), Real.sqrt_mul hL, mul_assoc,
      ← pow_two, Real.sq_sqrt (sub_nonneg.mpr hst.le)] at h
    exact h
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  change dist (α s) (α t) ≤ Real.sqrt L * dist s t
  rcases le_total s t with hst | hts
  · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using
      aj4 s hs t ht hst
  · simpa only [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] using
      aj4 t ht s hs hts
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
theorem lvm {f : ℝ → ℝ} {x q : ℝ}
    (hmin : IsLocalMin f x) (hc : ContinuousAt f x)
    (hd : Qs (deriv f) q x) : 0 ≤ q := by
  by_contra hq
  have hneg : q < 0 := lt_of_not_ge hq
  have hmax : IsLocalMax f x := isLocalMax_of_deriv_deriv_neg
    (by rw [hd.deriv]; exact hneg) hmin.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] fun _ ↦ f x := by
    filter_upwards [hmin, hmax] with y hy hy'
    exact le_antisymm hy' hy
  have hzero : deriv (deriv f) x = 0 := by
    rw [heq.deriv.deriv_eq]
    simp
  have : q = 0 := hd.deriv.symm.trans hzero
  linarith
theorem jEO {B C : ℝ}
    (h : ∀ c : ℝ, 0 ≤ 2 * c * B + c ^ 2 * C) : B = 0 := by
  have hmin : IsLocalMin (fun c : ℝ ↦ 2 * c * B + c ^ 2 * C) 0 := by
    apply Filter.Eventually.of_forall
    intro c
    simpa only [mul_zero, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add]
      using h c
  have hd : Qs (fun c : ℝ ↦ 2 * c * B + c ^ 2 * C) (2 * B) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const B).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const C) using 1 <;>
      first | rfl | norm_num
  have hz := hmin.hasDerivAt_eq_zero hd
  linarith
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem iEk {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    {p : adA F T τ₁ τ₂}
    (hmin : aEx F T τ₁ τ₂ p)
    (V : dey F T τ₁ τ₂ p) {q : ℝ}
    (hd : Qs (fun u ↦ deriv (brw V.toaqx) u) q 0) :
    0 ≤ q := by
  have hc := (mh5 jo V.toaqx
    (show (0 : ℝ) ∈ V.toaqx.afZ from
      ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩)).continuousAt
  exact lvm (yWI hmin V) hc hd
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle intervalIntegral Topology ENNReal
open MeasureTheory Set Filter
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [ed5 : Qc M]
  [ed6 : Qe (Qb ℝ (Fin n)) M]
  [ed7 : Qf (𝓡 n) ∞ M] [ed8 : Qo M] [mT3 : T3Space M]
theorem yX2 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u}) (hT : T ∈ J)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE) (p₁ p₂ : M) :
    letI : Qq M := byY (F.metric T)
    ∃ (p : ℕ → adA F T τ₁ τ₂) (γ : ℝ → M),
      (∀ k, (p k).curve τ₁ = p₁ ∧ (p k).curve τ₂ = p₂) ∧
      Antitone (fun k ↦ ag4 F T τ₁ τ₂ (p k).curve) ∧
      Tendsto (fun k ↦ ag4 F T τ₁ τ₂ (p k).curve)
        atTop (𝓝 (sInf (cvE F T τ₁ τ₂ p₁ p₂))) ∧
      Continuous γ ∧ γ (Real.sqrt τ₁) = p₁ ∧ γ (Real.sqrt τ₂) = p₂ ∧
      TendstoUniformlyOn (fun k ↦ aB2 (p k).curve) γ atTop
        (abF τ₁ τ₂) := by
  letI : Qq M := byY (F.metric T)
  have aaJ : 0 ≤ iE := hτ₁.trans (aj4.le.trans hτ₂)
  letI : CompleteSpace M := mhF (F.metric T)
    (acn.1 T ⟨sub_le_self T aaJ, le_rfl⟩)
  letI : Qj M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 n)
  obtain ⟨p, hp, hanti, hmin⟩ := yX3
    jo hT ko acn hτ₁ aj4 hτ₂ p₁ p₂
  obtain ⟨K, hK, hRm⟩ := acn.2
  let a := Real.sqrt τ₁
  let b := Real.sqrt τ₂
  have hab : a < b := Real.sqrt_lt_sqrt hτ₁ aj4
  let C := 2 * (Real.exp (2 * (n : ℝ) * K * iE) *
    (ag4 F T τ₁ τ₂ (p 0).curve +
      (Real.sqrt τ₂ * (n : ℝ) ^ 2 * K) * (τ₂ - τ₁)))
  have hE (k : ℕ) :
      Qt
        (apu (F.metric T) (aB2 (p k).curve)) volume a b ∧
      (∫ s in a..b,
        apu (F.metric T) (aB2 (p k).curve) s) ≤ C := by
    have href := mhI jo ko hK hRm (p k) hτ₂
    have aek := f1j (p k) (F.metric T) href.1
    refine ⟨aek.1, ?_⟩
    rw [aek.2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply href.2.trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact add_le_add (hanti (Nat.zero_le k)) le_rfl
  let f : ℕ → Icc a b → M := fun k s ↦ aB2 (p k).curve s
  have hmod (s t : Icc a b) (k : ℕ) :
      dist (f k s) (f k t) ≤ Real.sqrt C * Real.sqrt (dist s t) := by
    have h := qa9 (F.metric T) hab
      (cug (p k)) (j1H (p k))
      (hE k).1 (hE k).2 s s.2 t t.2
    simpa only [f, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using h
  have hf : Equicontinuous f := by
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_of_continuity_modulus
      (fun r ↦ Real.sqrt C * Real.sqrt r) _ f hmod
    simpa only [Real.sqrt_zero, mul_zero] using
      (tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto (0 : ℝ)))
  let left : Icc a b := ⟨a, le_rfl, hab.le⟩
  let right : Icc a b := ⟨b, hab.le, le_rfl⟩
  have hleft (k : ℕ) : f k left = p₁ := by
    simpa only [f, left, a, aB2, Real.sq_sqrt hτ₁] using (hp k).1
  have hright (k : ℕ) : f k right = p₂ := by
    simpa only [f, right, b, aB2,
      Real.sq_sqrt (hτ₁.trans aj4.le)] using (hp k).2
  letI : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_Icc
  obtain ⟨g, φ, hφ, hlim⟩ := yV0 f hf left p₁ hleft
  let γ : ℝ → M := fun s ↦ g (projIcc a b hab.le s)
  have hγ : Continuous γ := g.continuous.comp continuous_projIcc
  have igp : γ a = p₁ := by
    have h := hlim.tendsto_at left
    simp only [hleft] at h
    have hg := tendsto_nhds_unique h tendsto_const_nhds
    simpa [γ, left] using hg
  have igq : γ b = p₂ := by
    have h := hlim.tendsto_at right
    simp only [hright] at h
    have hg := tendsto_nhds_unique h tendsto_const_nhds
    simpa [γ, right] using hg
  refine ⟨fun k ↦ p (φ k), γ, fun k ↦ hp (φ k), hanti.comp_monotone hφ.monotone,
    hmin.comp hφ.tendsto_atTop, hγ, igp, igq, ?_⟩
  change TendstoUniformlyOn (fun k ↦ aB2 (p (φ k)).curve)
    γ atTop (Icc a b)
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  have bqd : (fun s : Icc a b ↦ γ s) = g := by
    funext s
    change g (projIcc a b hab.le s) = g s
    rw [projIcc_of_mem _ s.2]
  simpa only [f, Function.comp_def, bqd] using hlim
theorem j19 {ι : Type*} [Fintype ι]
    (g : RiemannianMetric n M) (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (x : ι → M) (K : ι → Set M) (hK : ∀ i, Qy (K i))
    (hsrc : ∀ i, K i ⊆ (chartAt (Qb ℝ (Fin n)) (x i)).source)
    (α : ℕ → ℝ → M) (γ : ℝ → M)
    (hα : ∀ i k, Qi (α k) (Icc (a i) (b i)))
    (hreg : ∀ i k, Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 (α k) (Ioo (a i) (b i)))
    (hαK : ∀ i k, MapsTo (α k) (Icc (a i) (b i)) (K i))
    (hγK : ∀ i, MapsTo γ (Icc (a i) (b i)) (K i))
    (hpoint : ∀ i s, s ∈ Icc (a i) (b i) →
      Tendsto (fun k ↦ α k s) atTop (𝓝 (γ s)))
    (hE : ∀ i k, Qt (apu g (α k)) volume (a i) (b i))
    (C : ι → ℝ) (hbound : ∀ i k, (∫ s in a i..b i, apu g (α k) s) ≤ C i) :
    ∃ (v : ∀ i, ℕ → axc (Qb ℝ (Fin n)) (a i) (b i))
      (w : ∀ i, axc (Qb ℝ (Fin n)) (a i) (b i))
      (B : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i k, ‖v i k‖ ≤ B i ∧
        (v i k : ℝ → Qb ℝ (Fin n)) =ᵐ[volume.restrict (Icc (a i) (b i))]
          deriv ((extChartAt (𝓡 n) (x i)) ∘ α k)) ∧
      (∀ i, ∀ s ∈ Icc (a i) (b i),
        extChartAt (𝓡 n) (x i) (γ s) = extChartAt (𝓡 n) (x i) (γ (a i)) +
          ∫ r in a i..s, w i r) ∧
      ∀ i, ∀ l : axc (Qb ℝ (Fin n)) (a i) (b i) →L[ℝ] ℝ,
        Tendsto (fun k ↦ l (v i (φ k))) atTop (𝓝 (l (w i))) := by
  classical
  choose c hc dzW using fun i ↦ iD4 g (x i) (hK i) (hsrc i)
  choose hLp ckJ using fun i k ↦
    dzW i (hab i) (α k) (hreg i k) (hαK i k) (hE i k) (hbound i k)
  let v : ∀ i, ℕ → axc (Qb ℝ (Fin n)) (a i) (b i) :=
    fun i k ↦ (hLp i k).toLp (deriv ((extChartAt (𝓡 n) (x i)) ∘ α k))
  letI : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  letI (i : ι) : TopologicalSpace.SeparableSpace
      (axc (Qb ℝ (Fin n)) (a i) (b i)) := inferInstance
  obtain ⟨φ, hφ, w, aaj⟩ := iBf v
    (fun i ↦ Real.sqrt ((c i)⁻¹ * C i)) ckJ
  refine ⟨v, w, (fun i ↦ Real.sqrt ((c i)⁻¹ * C i)), φ, hφ,
    (fun i k ↦ ⟨ckJ i k, (hLp i k).coeFn_toLp⟩), ?_, fun i ↦ (aaj i).2⟩
  intro i s hs
  apply l97
    (fun k ↦ (extChartAt (𝓡 n) (x i)) ∘ α (φ k))
    ((extChartAt (𝓡 n) (x i)) ∘ γ) (fun k ↦ v i (φ k)) (w i) _ _ (aaj i).2 hs
  · intro k r hr
    have iEC : ∀ t ∈ Icc (a i) (b i),
        α (φ k) t ∈ (chartAt (Qb ℝ (Fin n)) (x i)).source := by
      intro t ht
      exact (hsrc i) (hαK i (φ k) ht)
    apply jYL
      ((continuousOn_extChartAt (I := 𝓡 n) (x i)).comp (hα i (φ k))
        (fun t ht ↦ by simpa only [extChartAt_source] using iEC t ht)) _
      (hLp i (φ k)) hr
    intro t ht
    have hm := ((hreg i (φ k) t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt
      (by norm_num)
    exact ((mdifferentiableAt_extChartAt
      (iEC t (Ioo_subset_Icc_self ht))).comp t hm).differentiableAt.hasDerivAt
  · intro t ht
    have aG9 : γ t ∈ (extChartAt (𝓡 n) (x i)).source := by
      simpa only [extChartAt_source] using hsrc i (hγK i ht)
    exact ((continuousAt_extChartAt' aG9).tendsto.comp
      (hpoint i t ht)).comp hφ.tendsto_atTop
set_option synthInstance.maxHeartbeats 800000 in
theorem j2a {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) (x : ι → M)
    (K : ι → Set M) (hK : ∀ i, Qy (K i))
    (hsrc : ∀ i, K i ⊆ (chartAt (Qb ℝ (Fin n)) (x i)).source)
    (htime : ∀ i s, s ∈ Icc (a i) (b i) → T - s ^ 2 ∈ J)
    (α : ℕ → ℝ → M) (γ : ℝ → M)
    (hα : ∀ i k, Qi (α k) (Icc (a i) (b i)))
    (hγ : ∀ i, Qi γ (Icc (a i) (b i)))
    (hαK : ∀ i k, MapsTo (α k) (Icc (a i) (b i)) (K i))
    (hγK : ∀ i, MapsTo γ (Icc (a i) (b i)) (K i))
    (hlim : letI : Qq M := byY (F.metric T)
      ∀ i, TendstoUniformlyOn α γ atTop (Icc (a i) (b i)))
    (v : ∀ i, ℕ → axc (Qb ℝ (Fin n)) (a i) (b i))
    (w : ∀ i, axc (Qb ℝ (Fin n)) (a i) (b i))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hbound : ∀ i k, ‖v i k‖ ≤ C i)
    (aaj : ∀ i, ∀ l : axc (Qb ℝ (Fin n)) (a i) (b i) →L[ℝ] ℝ,
      Tendsto (fun k ↦ l (v i k)) atTop (𝓝 (l (w i))))
    (action : ℕ → ℝ) (L : ℝ) (afT : Tendsto action atTop (𝓝 L))
    (zQ : ∀ k,
      (∑ i : ι, ((∫ s in a i..b i, a4H F T (x i) (s, α k s)
          (v i k s) (v i k s)) +
        ∫ s in a i..b i, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α k s)))
        ≤ action k) :
    (∑ i : ι, ((∫ s in a i..b i, a4H F T (x i) (s, γ s)
        (w i s) (w i s)) +
      ∫ s in a i..b i, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s))) ≤ L := by
  classical
  letI : Qq M := byY (F.metric T)
  let B i k s := a4H F T (x i) (s, α k s)
  let D i s := a4H F T (x i) (s, γ s)
  have bka (i : ι) (k : ℕ) : Qi (B i k) (Icc (a i) (b i)) :=
    (cT4 F T (x i) (htime i) (hsrc i)).comp
      (continuousOn_id.prodMk (hα i k)) (fun s hs ↦ ⟨hs, hαK i k hs⟩)
  have dOL (i : ι) : Qi (D i) (Icc (a i) (b i)) :=
    (cT4 F T (x i) (htime i) (hsrc i)).comp
      (continuousOn_id.prodMk (hγ i)) (fun s hs ↦ ⟨hs, hγK i hs⟩)
  have hB (i : ι) (k : ℕ) :
      MemLp (B i k) ∞ (volume.restrict (Icc (a i) (b i))) :=
    bJE (f := B i k) (a := a i) (b := b i) (bka i k)
  have hD (i : ι) :
      MemLp (D i) ∞ (volume.restrict (Icc (a i) (b i))) :=
    bJE (f := D i) (a := a i) (b := b i) (dOL i)
  let Qk i k := ben _ ((hB i k).toLp (B i k))
  let Q i := ben _ ((hD i).toLp (D i))
  have hQ (i : ι) : Tendsto (fun k ↦ ‖Qk i k - Q i‖) atTop (𝓝 (0 : ℝ)) := by
    apply eWl (B i) (D i) (hB i) (hD i)
    exact dd8 (hK i) _
      (cT4 F T (x i) (htime i) (hsrc i)) α γ
      (Eventually.of_forall (hαK i)) (hγK i) (hlim i)
  have a3W (i : ι) (z : axc (Qb ℝ (Fin n)) (a i) (b i)) :
      0 ≤ Q i z z := by
    apply iBh (hD i) _ z
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact miU F T (x i) s (hsrc i (hγK i hs))
  have aoW (i : ι) (z : axc (Qb ℝ (Fin n)) (a i) (b i)) :
      Q i z z = ∫ s in a i..b i, D i s (z s) (z s) := by
    rw [intervalIntegral.integral_of_le (hab i), ← integral_Icc_eq_integral_Ioc]
    rw [c3n]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (E := Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
      (f := D i) (hD i)] with s hs
    rw [hs]
  have eWm (i : ι) (k : ℕ) :
      Qk i k (v i k) (v i k) = ∫ s in a i..b i, B i k s (v i k s) (v i k s) := by
    rw [intervalIntegral.integral_of_le (hab i), ← integral_Icc_eq_integral_Ioc]
    rw [c3n]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (E := Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ)
      (f := B i k) (hB i k)] with s hs
    rw [hs]
  let V : ι → ℝ × M → ℝ := fun _ z ↦
    2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2
  have hV (i : ι) : Qi (V i) (Icc (a i) (b i) ×ˢ K i) :=
    eed F jo T (htime i)
  have aoS (i : ι) : Tendsto (fun k ↦ ∫ s in a i..b i, V i (s, α k s)) atTop
      (𝓝 (∫ s in a i..b i, V i (s, γ s))) := by
    apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    · apply Eventually.of_forall
      intro k
      rw [uIcc_of_le (hab i)]
      exact (hV i).comp (continuousOn_id.prodMk (hα i k))
        (fun s hs ↦ ⟨hs, hαK i k hs⟩)
    · rw [uIcc_of_le (hab i)]
      exact dd8 (hK i) (V i) (hV i) α γ
        (Eventually.of_forall (hαK i)) (hγK i) (hlim i)
  have ajC := iBi v w C hC hbound aaj Q Qk a3W hQ
    (fun k ↦ ∑ i, ∫ s in a i..b i, V i (s, α k s)) action
    (∑ i, ∫ s in a i..b i, V i (s, γ s)) L
    (tendsto_finsetSum Finset.univ (fun i _ ↦ aoS i)) afT
    (fun k ↦ by simpa only [eWm, ← Finset.sum_add_distrib, B, V] using zQ k)
  simpa only [aoW, ← Finset.sum_add_distrib, D, V] using ajC
theorem eWB {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x : M) (α : ℝ → M) (hα : Qi α (Icc a b))
    (hreg : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b))
    (hsrc : MapsTo α (Icc a b) (chartAt (Qb ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hint : Qt (axb F T α) volume a b)
    (v : axc (Qb ℝ (Fin n)) a b)
    (hv : (v : ℝ → Qb ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)]
      deriv ((extChartAt (𝓡 n) x) ∘ α)) :
    (∫ s in a..b, a4H F T x (s, α s) (v s) (v s)) +
      (∫ s in a..b, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s)) =
      ∫ s in a..b, axb F T α s := by
  let V := fun s ↦ 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s)
  have cZq : Qi V (Icc a b) :=
    (eed F jo T (K := univ) htime).comp
      (continuousOn_id.prodMk hα) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hV : Qt V volume a b := by
    apply cZq.intervalIntegrable_of_Icc hab
  have aOh : (∫ s in a..b, a4H F T x (s, α s) (v s) (v s)) =
      ∫ s in a..b, axb F T α s - V s := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    have hmem : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hv, hmem] with s hs hsI
    rw [hs]
    have hdiff := ((hreg s hsI).contMDiffAt (isOpen_Ioo.mem_nhds hsI)).mdifferentiableAt
      (by norm_num)
    change (1 / 2 : ℝ) * bBb (F.metric (T - s ^ 2)) x (α s)
      (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (deriv ((extChartAt (𝓡 n) x) ∘ α) s) = _
    rw [f1z _ (hsrc (Ioo_subset_Icc_self hsI)) hdiff]
    simp only [axb, apu, V, add_sub_cancel_left]
  rw [aOh, intervalIntegral.integral_sub hint hV, sub_add_cancel]
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral ENNReal
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qo M] [T3Space M]
theorem yVU (g : RiemannianMetric n M) (x y : M)
    (R : ℝ) (hR : 0 ≤ R) :
    letI : Qq M := byY g
    dist x y ≤ R → ∃ β : Icc (0 : ℝ) 1 → M,
      β ⟨0, le_rfl, zero_le_one⟩ = x ∧ β ⟨1, zero_le_one, le_rfl⟩ = y ∧
      ∀ s t, dist (β s) (β t) ≤ (R + 2) * dist s t := by
  letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qz (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  letI : Qq M := EMetricSpace.toMetricSpace (j1G g)
  intro hxy
  have hed : Manifold.riemannianEDist (𝓡 n) x y < ENNReal.ofReal (R + 1) := by
    change edist x y < ENNReal.ofReal (R + 1)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < R + 1)]
    linarith
  obtain ⟨α, hα0, hα1, hα, hlen, _, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hed
      (zero_lt_one : (0 : ℝ) < 1)
  let v := fun r ↦ Real.sqrt (apu g α r)
  have hv : Continuous v := Real.continuous_sqrt.comp
    (continuousOn_univ.mp (drd g isOpen_univ hα.contMDiffOn))
  have hn (r : ℝ) : 0 ≤ v r := Real.sqrt_nonneg _
  have uj (s t : ℝ) (hst : s ≤ t) :
      Manifold.pathELength (𝓡 n) α s t = ENNReal.ofReal (∫ r in s..t, v r) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hv.continuousOn.integrableOn_Icc
        (ae_of_all _ hn)]
    apply lintegral_congr
    intro r
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hinc (s : ℝ) (_hs : s ∈ Icc 0 1) (t : ℝ) (_ht : t ∈ Icc 0 1) (hst : s ≤ t) :
      dist (α s) (α t) ≤ ∫ r in s..t, v r := by
    apply (edist_le_ofReal (intervalIntegral.integral_nonneg_of_forall hst hn)).mp
    change Manifold.riemannianEDist (𝓡 n) (α s) (α t) ≤ _
    rw [← uj s t hst]
    exact Manifold.riemannianEDist_le_pathELength hα.contMDiffOn rfl rfl hst
  have hL : (∫ r in (0 : ℝ)..1, v r) < R + 1 := by
    rw [uj 0 1 zero_le_one,
      ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < R + 1)] at hlen
    exact hlen
  obtain ⟨β, hβ0, hβ1, hβ⟩ := yVT α v
    hv.continuousOn (fun r _ ↦ hn r) hinc
  refine ⟨β, hβ0.trans hα0, hβ1.trans hα1, ?_⟩
  intro s t
  exact (hβ s t).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
theorem yVV (g : RiemannianMetric n M) (hg : mC g) :
    letI : Qq M := byY g
    ProperSpace M := by
  letI : Qq M := byY g
  letI : CompleteSpace M := mhF g hg
  letI : Qj M := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 n)
  refine ⟨fun x R ↦ ?_⟩
  by_cases hR : 0 ≤ R
  · have arf (y : Metric.closedBall x R) : ∃ β : Icc (0 : ℝ) 1 → M,
        β ⟨0, le_rfl, zero_le_one⟩ = x ∧ β ⟨1, zero_le_one, le_rfl⟩ = y ∧
        ∀ s t, dist (β s) (β t) ≤ (R + 2) * dist s t :=
      yVU g x y R hR (by
        simpa only [Metric.mem_closedBall, dist_comm] using y.2)
    choose f hleft hright hbound using arf
    have hf : Equicontinuous f := by
      apply UniformEquicontinuous.equicontinuous
      apply Metric.uniformEquicontinuous_of_continuity_modulus (fun r ↦ (R + 2) * r)
        _ f (fun s t y ↦ hbound y s t)
      simpa only [mul_zero, id_eq] using (tendsto_const_nhds.mul (tendsto_id : Tendsto (fun r : ℝ ↦ r) (𝓝 0) (𝓝 0)))
    letI : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    obtain ⟨K, hK, hKf⟩ := qbh f hf
      ⟨0, le_rfl, zero_le_one⟩ x hleft
    apply hK.of_isClosed_subset Metric.isClosed_closedBall
    intro y hy
    have h := hKf ⟨y, hy⟩ ⟨1, zero_le_one, le_rfl⟩
    rwa [hright] at h
  · rw [Metric.closedBall_of_neg (lt_of_not_ge hR)]
    exact isCompact_empty
theorem yVW (g : RiemannianMetric n M) (hg : mC g)
    (x : M) {r : ℝ} (hr : 0 < r) : Qy (closure (g.ball x r)) := by
  letI : Qq M := byY g
  letI : ProperSpace M := yVV g hg
  apply (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  change g.edist x y < ENNReal.ofReal r at hy
  change edist x y < ENNReal.ofReal r at hy
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr] at hy
  exact Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hy.le)
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
theorem gzP {C : Set ℝ} (hC : Qy C)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hzero : C ×ˢ {(0 : ℝ)} ⊆ Ω)
    {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ C ×ˢ Ioo (-r) r ⊆ Ω := by
  obtain ⟨U, V, _, hV, hCU, aNU, hUV⟩ :=
    generalized_tube_lemma hC isCompact_singleton hΩ hzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (aNU (mem_singleton (0 : ℝ))))
  refine ⟨min R ε, lt_min hR hε, min_le_left _ _, ?_⟩
  rintro ⟨s, v⟩ ⟨hs, hv⟩
  apply hUV ⟨hCU hs, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right R ε)) hv.1,
    hv.2.trans_le (min_le_right R ε)⟩
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem yWU {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T τ₁ τ₂ : ℝ}
    (p : adA F T τ₁ τ₂) {U : Set ℝ} (hU : IsOpen U)
    (hCU : abF τ₁ τ₂ ⊆ U) (α : ℝ → M)
    (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U) :
    Qt (axb F T α) volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := by
  let C := abF τ₁ τ₂
  have hαC : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α C := hα.mono hCU
  have hA := (drB hU α hα (1 : ℝ)).mono hCU
  have ht : Qd (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ ↦ T - s ^ 2) C :=
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
  have hmem : MapsTo (fun s : ℝ ↦ T - s ^ 2) C J :=
    fun s hs ↦ p.agF (s ^ 2) (deC p hs)
  have hg := (drA F (fun s : ℝ ↦ T - s ^ 2) α
    (jV (n := n) α) (jV (n := n) α) ht hαC hA hA hmem).contDiffOn
  have hscalar := ((jo.azp n M J F).comp (ht.prodMk hαC)
    (fun s hs ↦ ⟨hmem hs, mem_univ _⟩)).contDiffOn
  have hdensity : ContDiffOn ℝ ∞ (axb F T α) C :=
    ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hscalar).add
      (contDiffOn_const.mul hg)
  exact hdensity.continuousOn.intervalIntegrable_of_Icc (Real.sqrt_le_sqrt p.ordered.le)
def doH {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) (H : ℝ × ℝ → M)
    (τ v : ℝ) : M := by
  classical
  exact if τ ∈ Icc τ₁ τ₂ then H (Real.sqrt τ, v) else p.curve τ
theorem dCE {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) (H : ℝ × ℝ → M)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ₂) (v : ℝ) :
    doH p H τ v = H (Real.sqrt τ, v) := by
  simp only [doH, if_pos hτ]
theorem yWV {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {α β : ℝ → M} {τ : ℝ} (h : α =ᶠ[𝓝 τ] β) :
    aBX F T α τ = aBX F T β τ := by
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  simp only [aBX, jV, hd, h.eq_of_nhds]
  congr 2
  exact congrArg (fun x : M ↦ (F.metric (T - τ)).inner x
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) β τ) 1)
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) β τ) 1)) h.eq_of_nhds
def gzQ {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T τ₁ τ₂ : ℝ}
    (p : adA F T τ₁ τ₂) (H : ℝ × ℝ → M)
    (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω) (r : ℝ) (hr : 0 < r)
    (hCr : abF τ₁ τ₂ ×ˢ Ioo (-r) r ⊆ Ω)
    (hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H Ω)
    (hzero : ∀ s ∈ abF τ₁ τ₂, H (s, 0) = p.curve (s ^ 2)) :
    aqx F T τ₁ τ₂ p where
  family := doH p H
  at_zero := by
    intro τ
    by_cases hτ : τ ∈ Icc τ₁ τ₂
    · rw [dCE p H hτ, hzero _ (mig hτ),
        Real.sq_sqrt (p.nonnegative.trans hτ.1)]
    · simp only [doH, if_neg hτ]
  radius := r
  radius_pos := hr
  wJ := fun s v ↦ H (s, v)
  awH := Ω
  aKW := hΩ
  aA2 := hCr
  azM := hH
  azL := by
    intro s hs v _
    rw [dCE p H (deC p hs),
      Real.sqrt_sq ((Real.sqrt_nonneg τ₁).trans hs.1)]
  a1G := by
    intro v hv
    let U := (fun s : ℝ ↦ (s, v)) ⁻¹' Ω
    let α := fun s : ℝ ↦ H (s, v)
    have hU : IsOpen U := hΩ.preimage (continuous_id.prodMk continuous_const)
    have hCU : abF τ₁ τ₂ ⊆ U := fun s hs ↦ hCr ⟨hs, hv⟩
    have hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U :=
      hH.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
    have hreg : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α
        (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :=
      (hα.of_le (by simp)).mono (Ioo_subset_Icc_self.trans hCU)
    have hint := gAr p.nonnegative p.ordered.le
      (yWU jo p hU hCU α hα)
      (fun s hs ↦ gMg F T p.nonnegative α hreg hs)
    apply hint.congr_uIoo
    intro τ hτ
    rw [uIoo_of_le p.ordered.le] at hτ
    apply yWV
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
    exact (dCE p H (Ioo_subset_Icc_self ht) v).symm
def yWP {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T τ₁ τ₂ : ℝ}
    (p : adA F T τ₁ τ₂) (H : ℝ × ℝ → M)
    (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω) (r : ℝ) (hr : 0 < r)
    (hCr : abF τ₁ τ₂ ×ˢ Ioo (-r) r ⊆ Ω)
    (hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H Ω)
    (hzero : ∀ s ∈ abF τ₁ τ₂, H (s, 0) = p.curve (s ^ 2))
    (hleft : ∀ v ∈ Ioo (-r) r, H (Real.sqrt τ₁, v) = p.curve τ₁)
    (hright : ∀ v ∈ Ioo (-r) r, H (Real.sqrt τ₂, v) = p.curve τ₂) :
    dey F T τ₁ τ₂ p where
  toaqx := gzQ jo p H Ω hΩ r hr hCr hH hzero
  cPC v hv := (dCE p H ⟨le_rfl, p.ordered.le⟩ v).trans
    (hleft v hv)
  gqv v hv := (dCE p H ⟨p.ordered.le, le_rfl⟩ v).trans
    (hright v hv)
end PoincareMT.acL
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem qdS (G : alj F T iE p)
    (hmax : 0 < iE) (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (Z : Qa (𝓡 n) p) :
    Tendsto (fun s : ℝ ↦ G.toapa.action Z (s ^ 2) / (2 * s))
      (𝓝[>] (0 : ℝ)) (𝓝 ((F.metric T).inner p Z Z)) := by
  let R := fun s : ℝ ↦ (F.connection (T - s ^ 2)).aF (G.gamma Z (s ^ 2))
  let H' := fun s : ℝ ↦ 2 * s ^ 2 * R s + iE8 G Z s / 2
  have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).pow 2
  have evz : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨hsq, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sq_pos_of_pos (show (0 : ℝ) < s from hs)
  have cQ : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (Real.sqrt iE) :=
    Ioo_mem_nhdsGT (Real.sqrt_pos.2 hmax)
  obtain ⟨C, _, hC⟩ := iq9 F acn
  have hbound : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (norm ∘ R) := by
    apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [cQ] with s hs
    have aJh : s ^ 2 < iE := by nlinarith [Real.sq_sqrt hmax.le, hs.1, hs.2]
    have ht : T - s ^ 2 ∈ Icc (T - iE) T := by
      constructor <;> nlinarith [sq_nonneg s]
    simpa only [Function.comp_def, Real.norm_eq_abs, R] using hC (T - s ^ 2) ht _
  have hR : Tendsto (fun s : ℝ ↦ s ^ 2 * R s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply] using!
      NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hsq hbound
  have hK := y2J G hmax hT ko Z
  have hratio : Tendsto (fun s : ℝ ↦ H' s / 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((F.metric T).inner p Z Z)) := by
    convert hR.add (hK.div_const 4) using 1
    · funext s
      dsimp only [H']
      ring
    · congr 1
      ring
  have lC : ∀ᶠ s in 𝓝[>] (0 : ℝ), G.wJ Z s ∈
      (chartAt (Qb ℝ (Fin n)) p).source :=
    ((mjR G hmax Z).mono_left nhdsWithin_le_nhds)
      ((chartAt (Qb ℝ (Fin n)) p).open_source.mem_nhds (mem_chart_source _ _))
  have hH : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Qs (fun r : ℝ ↦ G.toapa.action Z (r ^ 2)) (H' s) s := by
    filter_upwards [cQ, lC] with s hs hq
    rw [G.azL Z s ⟨hs.1.le, hs.2⟩] at hq
    exact y2I G hmax Z hs hq
  have hg : ∀ᶠ s in 𝓝[>] (0 : ℝ), Qs (fun r : ℝ ↦ 2 * r) 2 s :=
    Filter.Eventually.of_forall (fun s ↦ by simpa using (hasDerivAt_id s).const_mul 2)
  have aLD : Tendsto (fun s : ℝ ↦ 2 * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).const_mul 2
  exact HasDerivAt.lhopital_zero_nhdsGT hH hg (Filter.Eventually.of_forall (by norm_num))
    ((y2L G hmax Z).comp evz) aLD hratio
theorem y2M (G : alj F T iE p)
    (hmax : 0 < iE) (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (x : Qb ℝ (Fin n)) :
    Tendsto (fun τ : ℝ ↦ G.toapa.action
      (apY (F.metric T) p x) τ / (2 * Real.sqrt τ))
      (𝓝[>] (0 : ℝ)) (𝓝 (‖x‖ ^ 2)) := by
  have yT : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.sqrt_pos.2 hs
  have h := (qdS G hmax hT ko acn
    (apY (F.metric T) p x)).comp yT
  rw [f0S, real_inner_self_eq_norm_sq] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_def, Real.sq_sqrt hs.le]
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qo M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y2A
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (G : alj F T iE p) (x : Qb ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS)
    (C : Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n)) :
    let q := G.gamma (apY (F.metric T) p x) τ
    let V := fun i : Fin n ↦ G.toapa.aGm
      (apY (F.metric T) p x) τ
      (apY (F.metric T) p (C (EuclideanSpace.basisFun (Fin n) ℝ i)))
    ∃ D : Matrix (Fin n) (Fin n) ℝ,
      Qs (fun s ↦ (fun i j : Fin n ↦
        axQ (F.metric (T - s)) (aym G s) x
          (C (EuclideanSpace.basisFun (Fin n) ℝ i))
          (C (EuclideanSpace.basisFun (Fin n) ℝ j)))) D τ ∧
      ∀ i, D i i = 2 * (F.connection (T - τ)).e4 q (V i) (V i) +
        2 * (F.connection (T - τ)).k8 (fun y ↦ aat F T p y τ) q (V i) (V i) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := apY (F.metric T) p
  let z := (β x, τ)
  let q := G.gamma z.1 z.2
  let E := aY9 G q
  let B := bGw F T q
  let W := fun i : Fin n ↦ β (C (EuclideanSpace.basisFun (Fin n) ℝ i))
  let A := fun s ↦ (fun i j : Fin n ↦
    axQ (F.metric (T - s)) (aym G s) x
      (C (EuclideanSpace.basisFun (Fin n) ℝ i))
      (C (EuclideanSpace.basisFun (Fin n) ℝ j)))
  obtain ⟨hτ, hmax, _, _⟩ := hreg.1
  have hz : z ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hq : G.gamma z.1 z.2 ∈ (chartAt (Qb ℝ (Fin n)) q).source :=
    mem_chart_source _ _
  have hE : ContDiffAt ℝ 2 E z :=
    (eXz G q z hz hq).of_le (by decide)
  have hB : Jb ℝ B (E z, τ) :=
    (f1M ko q hτ hmax).differentiableAt (by simp)
  have hγ := G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
  have hc : ContinuousAt (fun s ↦ G.gamma (β x) s) τ :=
    hγ.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have aae (i j : Fin n) : (fun s ↦ A s i j) =ᶠ[𝓝 τ]
      (fun s ↦ B (E (z.1, s), s)
        (fderiv ℝ E (z.1, s) (W i, 0)) (fderiv ℝ E (z.1, s) (W j, 0))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hτ, hmax⟩,
      hc ((chartAt (Qb ℝ (Fin n)) q).open_source.mem_nhds hq)]
      with s hs hqs
    exact mjP G hs.1 hs.2 x q hqs
      (C (EuclideanSpace.basisFun (Fin n) ℝ i)) (C (EuclideanSpace.basisFun (Fin n) ℝ j))
  have hdiff (i j : Fin n) : Jb ℝ (fun s ↦ A s i j) τ :=
    ((qdN hE hB (W i) (W j)).congr_of_eventuallyEq
      (aae i j)).differentiableAt
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ deriv (fun s ↦ A s i j) τ
  refine ⟨D, hasDerivAt_pi.mpr (fun i ↦ hasDerivAt_pi.mpr (fun j ↦
    (hdiff i j).hasDerivAt)), ?_⟩
  intro i
  have hd := (qdL ko hL G z hreg (W i)).congr_of_eventuallyEq
    (aae i i)
  have hv : fderiv ℝ E z (W i, 0) = G.toapa.aGm z.1 τ (W i) := by
    rw [f1R G q z hz hq,
      TangentBundle.continuousLinearMapAt_trivializationAt hq, mfderiv_extChartAt_self]
    rfl
  have hd' : deriv (fun s ↦ A s i i) τ =
      2 * (F.connection (T - τ)).e4 q (fderiv ℝ E z (W i, 0)) (fderiv ℝ E z (W i, 0)) +
      2 * (F.connection (T - τ)).k8 (fun y ↦ aat F T p y τ) q
        (fderiv ℝ E z (W i, 0)) (fderiv ℝ E z (W i, 0)) := hd.deriv
  rw [hv] at hd'
  exact hd'
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qo M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y2B
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (G : alj F T iE p) (x v : Qb ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS) :
    let q := G.gamma (apY (F.metric T) p x) τ
    let V := G.toapa.aGm (apY (F.metric T) p x) τ
      (apY (F.metric T) p v)
    Qs (fun s ↦
      axQ (F.metric (T - s)) (aym G s) x v v)
      (2 * (F.connection (T - τ)).e4 q V V +
        2 * (F.connection (T - τ)).k8 (fun y ↦ aat F T p y τ) q V V) τ := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := apY (F.metric T) p
  let z := (β x, τ)
  let q := G.gamma z.1 z.2
  let E := aY9 G q
  let B := bGw F T q
  obtain ⟨hτ, hmax, _, _⟩ := hreg.1
  have hz : z ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hq : G.gamma z.1 z.2 ∈ (chartAt (Qb ℝ (Fin n)) q).source :=
    mem_chart_source _ _
  have hγ := G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
  have hc : ContinuousAt (fun s ↦ G.gamma (β x) s) τ :=
    hγ.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have aae : (fun s ↦
      axQ (F.metric (T - s)) (aym G s) x v v) =ᶠ[𝓝 τ]
      (fun s ↦ B (E (z.1, s), s)
        (fderiv ℝ E (z.1, s) (β v, 0)) (fderiv ℝ E (z.1, s) (β v, 0))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hτ, hmax⟩,
      hc ((chartAt (Qb ℝ (Fin n)) q).open_source.mem_nhds hq)]
      with s hs hqs
    exact mjP G hs.1 hs.2 x q hqs v v
  have hd := (qdL ko hL G z hreg (β v)).congr_of_eventuallyEq
    aae
  have hv : fderiv ℝ E z (β v, 0) = G.toapa.aGm z.1 τ (β v) := by
    rw [f1R G q z hz hq,
      TangentBundle.continuousLinearMapAt_trivializationAt hq, mfderiv_extChartAt_self]
    rfl
  change Qs _
    (2 * (F.connection (T - τ)).e4 q (fderiv ℝ E z (β v, 0)) (fderiv ℝ E z (β v, 0)) +
      2 * (F.connection (T - τ)).k8 (fun y ↦ aat F T p y τ) q
        (fderiv ℝ E z (β v, 0)) (fderiv ℝ E z (β v, 0))) τ at hd
  rw [hv] at hd
  exact hd
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qu M] [BorelSpace M]
theorem j0y (g : RiemannianMetric n M)
    (e : Qv (Qb ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {A : Set (Qb ℝ (Fin n))} (hA : Qr A)
    (bo3 : A ⊆ e.source) :
    m7 g (e '' A) =
      (volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))) A := by
  let μ := m7 g
  let pulled := (μ.restrict e.target).map e.symm
  let ν := volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))
  let r : ℕ → ℝ≥0 := fun k ↦ 1 + 1 / ((k : ℝ≥0) + 1)
  have hr : ∀ k, (1 : ℝ) < r k := by
    intro k
    have h : (1 : ℝ≥0) < r k := lt_add_of_pos_right _ (by positivity)
    exact_mod_cast h
  have hrt : Tendsto r atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ≥0))).add tendsto_one_div_add_atTop_nhds_zero_nat
  let c : ℕ → ℝ≥0∞ := fun k ↦ (r k : ℝ≥0∞) ^ (n + 1)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [c, Function.comp_apply, ENNReal.coe_one, one_pow] using
      ENNReal.Tendsto.pow (n := n + 1)
        ((ENNReal.continuous_coe.tendsto (1 : ℝ≥0)).comp hrt)
  have hlocal : ∀ k, ∀ x ∈ e.source,
      ∃ V : Set (Qb ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧
        ∀ B : Set (Qb ℝ (Fin n)), Qr B → B ⊆ V →
          pulled B ≤ c k * ν B ∧ ν B ≤ c k * pulled B := by
    intro k x hx
    obtain ⟨V, hVo, hxV, b54, hbound⟩ :=
      meL g e he hei hx (hr k)
    refine ⟨V, hVo, hxV, ?_⟩
    intro B hB hBV
    have hmap : pulled B = μ (e '' B) :=
      dbT e μ hB (hBV.trans b54)
    rw [hmap]
    exact hbound B hB hBV
  have yI : ∀ k, ∀ x ∈ e.source,
      ∃ V : Set (Qb ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧
        ∀ B : Set (Qb ℝ (Fin n)), Qr B → B ⊆ V →
          pulled B ≤ c k * ν B := by
    intro k x hx
    obtain ⟨V, hVo, hxV, hbound⟩ := hlocal k x hx
    exact ⟨V, hVo, hxV, fun B hB hBV ↦ (hbound B hB hBV).1⟩
  have ano : ∀ k, ∀ x ∈ e.source,
      ∃ V : Set (Qb ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧
        ∀ B : Set (Qb ℝ (Fin n)), Qr B → B ⊆ V →
          ν B ≤ c k * pulled B := by
    intro k x hx
    obtain ⟨V, hVo, hxV, hbound⟩ := hlocal k x hx
    exact ⟨V, hVo, hxV, fun B hB hBV ↦ (hbound B hB hBV).2⟩
  have h := ijx c hc yI ano hA bo3
  rwa [dbT e μ hA bo3] at h
theorem cBa (g : RiemannianMetric n M)
    (e : Qv (Qb ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {A : Set (Qb ℝ (Fin n))} (hA : Qr A)
    (bo3 : A ⊆ e.source) :
    m7 g (e '' A) =
      ∫⁻ y in A, ENNReal.ofReal (asc g e y) := by
  rw [j0y g e he hei hA bo3,
    withDensity_apply _ hA]
end PoincareMT.abG
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem gBb (g : RiemannianMetric n M) (q₀ : M)
    {y : Qb ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (v w : Qb ℝ (Fin n)) :
    axQ g (extChartAt (𝓡 n) q₀).symm y v w =
      g.inner ((extChartAt (𝓡 n) q₀).symm y)
        (FiberBundle.extend (Qb ℝ (Fin n)) (E := Qa (𝓡 n)) (x := q₀) v
          ((extChartAt (𝓡 n) q₀).symm y))
        (FiberBundle.extend (Qb ℝ (Fin n)) (E := Qa (𝓡 n)) (x := q₀) w
          ((extChartAt (𝓡 n) q₀).symm y)) := by
  have hq : (extChartAt (𝓡 n) q₀).symm y ∈
      (chartAt (Qb ℝ (Fin n)) q₀).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 n) q₀).map_target hy
  rw [f1N q₀ v hq,
    f1N q₀ w hq,
    (extChartAt (𝓡 n) q₀).right_inv hy]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem euD (g : RiemannianMetric n M) (q₀ : M) :
    ContDiffOn ℝ ∞ (axQ g (extChartAt (𝓡 n) q₀).symm)
      (extChartAt (𝓡 n) q₀).target := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w y hy
  let e := extChartAt (𝓡 n) q₀
  have hq : e.symm y ∈ (chartAt (Qb ℝ (Fin n)) q₀).source := by
    simpa only [e, extChartAt_source] using e.map_target hy
  have hp := (eXx q₀ v hq).inner_bundle
    (eXx q₀ w hq)
  have hi : Ql (𝓡 n) (𝓡 n) ∞ e.symm y :=
    (contMDiffOn_extChartAt_symm q₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy)
  have hc := (hp.comp y hi).contDiffAt
  apply ContDiffAt.contDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy] with z hz
  exact gBb g q₀ hz v w
set_option backward.isDefEq.respectTransparency false in
theorem gMt (q₀ : M)
    {y : Qb ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q₀).target) :
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q₀).symm y).IsInvertible := by
  simpa only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using
    isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hy
set_option backward.isDefEq.respectTransparency false in
theorem gMu (g : RiemannianMetric n M) (q₀ : M)
    {y : Qb ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    {v : Qb ℝ (Fin n)} (hv : v ≠ 0) :
    0 < axQ g (extChartAt (𝓡 n) q₀).symm y v v := by
  obtain ⟨L, hL⟩ := gMt q₀ hy
  apply g.pos
  rw [← hL]
  change L v ≠ 0
  simpa only [map_zero] using L.injective.ne hv
end PoincareMT.abG
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y1b (q₀ : M)
    (v w : Qa (𝓡 n) q₀) {q : M}
    (hq : q ∈ (chartAt (Qb ℝ (Fin n)) q₀).source) :
    VectorField.mlieBracket (𝓡 n)
      (FiberBundle.extend (Qb ℝ (Fin n)) v)
      (FiberBundle.extend (Qb ℝ (Fin n)) w) q = 0 := by
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) 2 M)
  let e := extChartAt (𝓡 n) q₀
  have hqe : q ∈ e.source := by simpa only [e, extChartAt_source] using hq
  have hy : e q ∈ e.target := e.map_source hqe
  have hg (a : Qa (𝓡 n) q₀) :
      VectorField.mpullback (𝓡 n) (𝓡 n) e.symm
        (FiberBundle.extend (Qb ℝ (Fin n)) a) =ᶠ[𝓝 (e q)]
          (fun _ ↦ a) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy] with y hy'
    simpa only [VectorField.mpullbackWithin_univ] using qdk q₀ a hy'
  have hv := (eXx q₀ v hq).mdifferentiableAt (by simp)
  have hw := (eXx q₀ w hq).mdifferentiableAt (by simp)
  have hi : Ql (𝓡 n) (𝓡 n) ∞ e.symm (e q) :=
    (contMDiffOn_extChartAt_symm q₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy)
  have hb := VectorField.mpullback_mlieBracket (f := e.symm) (x₀ := e q)
    (V := FiberBundle.extend (Qb ℝ (Fin n)) v)
    (W := FiberBundle.extend (Qb ℝ (Fin n)) w)
    (by simpa only [e.left_inv hqe] using hv)
    (by simpa only [e.left_inv hqe] using hw) hi
    (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hzero : VectorField.mlieBracket (𝓡 n)
      (VectorField.mpullback (𝓡 n) (𝓡 n) e.symm
        (FiberBundle.extend (Qb ℝ (Fin n)) v))
      (VectorField.mpullback (𝓡 n) (𝓡 n) e.symm
        (FiberBundle.extend (Qb ℝ (Fin n)) w)) (e q) = 0 := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ,
      (hg v).lieBracket_vectorField_eq (hg w)]
    simp [VectorField.lieBracket]
  rw [hzero, VectorField.mpullback_apply] at hb
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hy
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hinv
  have hz := hinv.inverse_apply_eq.mp hb
  change VectorField.mlieBracket (𝓡 n)
    (FiberBundle.extend (Qb ℝ (Fin n)) v)
    (FiberBundle.extend (Qb ℝ (Fin n)) w) (e.symm (e q)) = _ at hz
  rw [e.left_inv hqe] at hz
  simpa only [map_zero] using hz
set_option backward.isDefEq.respectTransparency false in
theorem qdl (g : RiemannianMetric n M) (D : aO g)
    (q₀ : M) (v w : Qa (𝓡 n) q₀) {q : M}
    (hq : q ∈ (chartAt (Qb ℝ (Fin n)) q₀).source) :
    let X := FiberBundle.extend (Qb ℝ (Fin n)) v
    let Y := FiberBundle.extend (Qb ℝ (Fin n)) w
    2 * g.inner q (D.connection X q (X q)) (Y q) =
      2 * mvfderiv (𝓡 n) (fun x ↦ g.inner x (X x) (Y x)) q (X q) -
        mvfderiv (𝓡 n) (fun x ↦ g.inner x (X x) (X x)) q (Y q) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let X := FiberBundle.extend (Qb ℝ (Fin n)) v
  let Y := FiberBundle.extend (Qb ℝ (Fin n)) w
  have hv := (eXx q₀ v hq).mdifferentiableAt (by simp)
  have hw := (eXx q₀ w hq).mdifferentiableAt (by simp)
  have h₁ := D.a7t.mvfderiv_inner_eq X hv hw
  have h₂ := D.a7t.mvfderiv_inner_eq Y hv hv
  have ht := (D.connection.torsion_eq_zero_iff.mp D.aTg) hv hw
  rw [y1b q₀ v w hq] at ht
  have hconn := sub_eq_zero.mp ht
  change mvfderiv (𝓡 n) (fun x ↦ g.inner x (X x) (Y x)) q (X q) =
    g.inner q (D.connection X q (X q)) (Y q) +
      g.inner q (X q) (D.connection Y q (X q)) at h₁
  change mvfderiv (𝓡 n) (fun x ↦ g.inner x (X x) (X x)) q (Y q) =
    g.inner q (D.connection X q (Y q)) (X q) +
      g.inner q (X q) (D.connection X q (Y q)) at h₂
  rw [g.symm q _ (X q)] at h₂
  change D.connection Y q (X q) = D.connection X q (Y q) at hconn
  rw [hconn] at h₁
  dsimp only
  change 2 * g.inner q (D.connection X q (X q)) (Y q) = _
  linarith
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y3P (G : alj F T iE p)
    (Z : Qa (𝓡 n) p) (s : ℝ) : 0 ≤ eek G Z s := by
  by_cases hv : jV (n := n) (G.wJ Z) s = 0
  · simp [eek, hv]
  · exact ((F.metric T).pos _ _ hv).le
theorem y3K
    (G : alj F T iE p) (Z : Qa (𝓡 n) p)
    {τ K : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (zQ : (∫ s in 0..Real.sqrt τ, eek G Z s) ≤ K)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.sqrt τ) :
    (F.metric T).edist (G.wJ Z a) (G.wJ Z b) ≤
      ENNReal.ofReal (Real.sqrt (K * (b - a))) := by
  have hU : IsOpen {s : ℝ | (Z, s) ∈ G.awH} :=
    G.aKW.preimage (continuous_const.prodMk continuous_id)
  have hI : Icc a b ⊆ {s : ℝ | (Z, s) ∈ G.awH} := by
    intro s hs
    apply G.aA2
    exact ⟨mem_univ _, ha.trans hs.1,
      (hs.2.trans hb).trans_lt (Real.sqrt_lt_sqrt hτ.le hmax)⟩
  have hd := y2m (F.metric T) hU
    ((qec G Z).of_le (by decide)) hab hI
  change (F.metric T).edist _ _ ≤ ENNReal.ofReal
    (Real.sqrt ((b - a) * ∫ s in a..b, eek G Z s)) at hd
  apply hd.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hint := intervalIntegral.integral_mono_interval (μ := volume) ha hab hb
    (Eventually.of_forall (y3P G Z))
    ((qee G Z hτ hmax).intervalIntegrable_of_Icc
      (Real.sqrt_nonneg τ))
  simpa only [mul_comm K] using
    mul_le_mul_of_nonneg_left (hint.trans zQ) (sub_nonneg.mpr hab)
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qo M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem y0G
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (p : M)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    letI : Qz (Qb ℝ (Fin n))
        (Qa (𝓡 n) : M → Type _) :=
      ⟨⟨(F.metric T).inner, (F.metric T).toContinuousRiemannianMetric.continuous,
        fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    LocallyLipschitz (fun q ↦ aat F T p q τ) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : Qz (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨(F.metric T).inner, (F.metric T).toContinuousRiemannianMetric.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have kL := qdh hL akk ko p
  change LocallyLipschitzOn (univ ×ˢ Ioo 0 iE)
    (fun z : M × ℝ ↦ aat F T p z.1 z.2) at kL
  intro q
  obtain ⟨K, U, hU, zO⟩ := kL (x := (q, τ)) ⟨mem_univ _, hτ, hmax⟩
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (q, τ) ∈ (univ : Set M) ×ˢ Ioo 0 iE from ⟨mem_univ _, hτ, hmax⟩))] at hU
  refine ⟨K, (fun x : M ↦ (x, τ)) ⁻¹' U,
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hU, ?_⟩
  simpa only [mul_one, Function.comp_def] using
    zO.comp (LipschitzWith.prodMk_right τ).lipschitzOnWith (mapsTo_preimage _ _)
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [SecondCountableTopology M] [Qu M]
  {g : RiemannianMetric n M}
theorem y3k (D : aO g) (μ : Measure M) (u H : M → ℝ)
    (hlocal : ∀ q : M, ∃ U : Set M, IsOpen U ∧ q ∈ U ∧
      ∀ ψ : M → ℝ, Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ U → (∀ x, 0 ≤ ψ x) →
        Integrable (fun x ↦ ψ x * H x - u x * D.laplacian ψ x) μ ∧
        0 ≤ ∫ x, ψ x * H x - u x * D.laplacian ψ x ∂μ)
    (φ : M → ℝ) (hφ : Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ φ)
    (hc : HasCompactSupport φ) (hpos : ∀ x, 0 ≤ φ x) :
    Integrable (fun x ↦ φ x * H x - u x * D.laplacian φ x) μ ∧
      0 ≤ ∫ x, φ x * H x - u x * D.laplacian φ x ∂μ := by
  classical
  let : Qj M := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  choose U hU hq aaj using hlocal
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hU
    (fun q _ ↦ mem_iUnion.mpr ⟨q, hq q⟩)
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n)
    (isClosed_tsupport φ) (fun i : s ↦ U i) (fun i ↦ hU i) (by
      intro q hq
      obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp (hs hq)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hqi⟩)
  let ψ : s → M → ℝ := fun i x ↦ θ i x * φ x
  have hψ (i : s) : Qn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (ψ i) :=
    (θ i).contMDiff.mul hφ
  have af3 (i : s) := aaj i (ψ i) (hψ i) (show HasCompactSupport (ψ i) from hc.mul_left)
    (tsupport_mul_subset_left.trans (hθ i)) (fun x ↦ mul_nonneg (θ.nonneg i x) (hpos x))
  have hsum (x : M) : (∑ i : s, ψ i x) = φ x := by
    by_cases hx : x ∈ tsupport φ
    · simp only [ψ, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, θ.sum_eq_one hx, one_mul]
    · simp only [ψ, image_eq_zero_of_notMem_tsupport hx, mul_zero, Finset.sum_const_zero]
  have hfun : (fun x ↦ ∑ i : s, ψ i x) = φ := funext hsum
  have ab7 (x : M) : D.laplacian φ x = ∑ i : s, D.laplacian (ψ i) x := by
    rw [← hfun]
    exact y1t D Finset.univ ψ
      (fun i _ ↦ (hψ i).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)) x
  have heq (x : M) : φ x * H x - u x * D.laplacian φ x =
      ∑ i : s, (ψ i x * H x - u x * D.laplacian (ψ i) x) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, ab7]
  constructor
  · simpa only [← heq] using integrable_finsetSum Finset.univ (fun i _ ↦ (af3 i).1)
  · simp_rw [heq]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ (af3 i).1)]
    exact Finset.sum_nonneg (fun i _ ↦ (af3 i).2)
end PoincareMT.abG
end
