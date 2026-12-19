/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.LocalAtTarget
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Order.Interval.Set.OrdConnectedLinear
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Connected.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import PoincareCore.Part049
import PoincareCore.Part048
import PoincareCore.Part047
import PoincareCore.Part050
import PoincareCore.Part051
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
def anJ : ℝ := 100000000000000
theorem cf6 : 0 < anJ := by
  unfold anJ; norm_num
theorem gIN : 2 ≤ anJ := by
  unfold anJ; norm_num
structure a5T (F : uO.{u}) (T : ℝ)
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] where
  kQ : ℝ
  fYL : kQ ∈ F.interval
  ag9 : kQ < T
  bwm : Set.Ico kQ T ⊆ F.interval
  flow : bY 3 M (Set.Ico kQ T)
  forward : ∀ t : ℝ, t ∈ Set.Ico kQ T → M → (F.slice t).carrier
  inverse : ∀ t : ℝ, t ∈ Set.Ico kQ T → (F.slice t).carrier → M
  az5 : ∀ t ht, Topology.IsOpenEmbedding (forward t ht)
  aa6 : ∀ t ht, ContMDiff (𝓡 3) (𝓡 3) ∞ (forward t ht)
  yF : ∀ t ht, ContMDiff (𝓡 3) (𝓡 3) ∞ (inverse t ht)
  xRq : ∀ t ht, Function.Surjective (forward t ht)
  tA : ∀ t ht, Function.LeftInverse (inverse t ht) (forward t ht)
  z7 : ∀ t ht, Function.RightInverse (inverse t ht) (forward t ht)
  amg : ∀ t ht x v w,
    (F.metric t).inner (forward t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (forward t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (forward t ht) x w) =
      (flow.metric t).inner x v w
  aBH : ∀ t ht x,
    (F.connection t).aF (forward t ht x) =
      (flow.connection t).aF x
  btZ : Set.Ico kQ T × M → F.point
  fnO : ∀ p, (btZ p).1 = (p.1 : ℝ)
  l2z : ∀ p,
    HEq (btZ p).2 (forward (p.1 : ℝ) p.1.property p.2)
  jVv : Topology.IsEmbedding btZ
  iyn :
    Set.range btZ = {p : F.point | p.1 ∈ Set.Ico kQ T}
  aAZ : ∀ t (_ht : t ∈ Set.Ico kQ T) x,
    ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s hs, |s - t| < δ → ∃ hb : s ∈ (F.box b).interval,
        forward s hs x = (F.box b).forward s hb y
noncomputable def a5T.scalar
    {F : uO.{u}} {T : ℝ}
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    (R : a5T F T M) (t : ℝ) (x : M) : ℝ :=
  (R.flow.connection t).aF x
def a5T.anV
    {F : uO.{u}} {T : ℝ}
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    (R : a5T F T M) : Set M :=
  {x | ∃ B : ℝ, ∀ t₀ : ℝ, t₀ < T →
    ∃ t : ℝ, t₀ < t ∧ t ∈ Set.Ico R.kQ T ∧ R.scalar t x ≤ B}
noncomputable def ea7
    {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (B : r6 3 X 2) (q : X) (a b : Fin 3)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let c := extChartAt (𝓡 3) q
  let A := mfderiv (𝓡 3) (𝓡 3) c.symm p
  B (c.symm p) ![A (EuclideanSpace.basisFun (Fin 3) ℝ a),
    A (EuclideanSpace.basisFun (Fin 3) ℝ b)]
noncomputable def bmZ
    {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (q : X) (a b : Fin 3)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ea7 (fun x v ↦ g.inner x (v 0) (v 1)) q a b p
def ecP
    {F : uO.{u}} {T : ℝ}
    {M X : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (R : a5T F T M) (gT : RiemannianMetric 3 X) (i : X → M) :
    Prop :=
  ∀ q : X, ∀ a b : Fin 3, ∀ r : ℕ,
    ∀ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact C → C ⊆ (extChartAt (𝓡 3) q).target →
      ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, R.kQ ≤ t₀ ∧ t₀ < T ∧
        ∀ t, t₀ < t → t < T → ∀ p ∈ C,
          ‖iteratedFDeriv ℝ r
              (ea7 (bax (R.flow.metric t) i)
                q a b) p -
            iteratedFDeriv ℝ r (bmZ gT q a b) p‖ < ε
structure zX
    (F : uO.{u}) (T : ℝ)
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] where
  reference : a5T F T M
  dU2 : F.interval ⊆ Set.Ici 0
  dFp : F.interval ⊆ Set.Ico 0 T
  dFq : Set.Ico 0 T ⊆ F.interval
  eVx : T ∉ F.interval
  chU : Set ℝ
  pOM : T ∈ chU
  jVw : ∀ s ∈ chU, ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ chU, t ≠ s → δ ≤ |t - s|
  jVx : ∀ t ∈ F.interval,
    t ∉ chU → IsCompact (Set.univ : Set (F.slice t).carrier)
  l2A : ∀ p : F.point, p.1 ∈ F.interval →
    0 ≤ F.scalar p + 6 / (1 + 4 * p.1)
  jVy : ∀ p : F.point, p.1 ∈ F.interval →
    0 < (F.connection p.1).agn p.2 →
      F.scalar p ≥ 2 * (F.connection p.1).agn p.2 *
        (Real.log ((F.connection p.1).agn p.2) +
          Real.log (1 + p.1) - 3)
  pON : ∃ L : ℝ, ∀ p : F.point, p.1 ∈ F.interval → L ≤ F.scalar p
  r₀ : ℝ
  cnQ : 0 < r₀
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  xRr : epsilon < 1 / 4
  l2B : anJ * epsilon ≤ 1 / 200
  constant : ℝ
  an2 : 0 < constant
  awW : ℝ
  bGd : 0 < awW
  dp1 : ∀ b t, t ∈ (F.box b).interval →
    ∀ x : (F.box b).carrier.carrier,
      r₀⁻¹ ^ 2 ≤ ((F.box b).flow.connection t).aF x →
      ∃ d : ℝ, HasDerivWithinAt
        (fun s : ℝ => ((F.box b).flow.connection s).aF x) d
        (F.box b).interval t ∧
          |d| ≤ awW * ((F.box b).flow.connection t).aF x ^ 2
  lM6_bound : ∀ t ∈ F.interval, ∀ x : (F.slice t).carrier,
    r₀⁻¹ ^ 2 ≤ (F.connection t).aF x →
      ∀ v : TangentSpace (𝓡 3) x, (F.metric t).inner x v v = 1 →
        |mvfderiv (𝓡 3) (F.connection t).aF x v| ≤
          awW * (F.connection t).aF x ^ (3 / 2 : ℝ)
  dpF : ∀ t ∈ F.interval, (t = 0 ∨ t ∉ chU) →
    ∀ x : (F.slice t).carrier,
      r₀⁻¹ ^ 2 ≤ F.scalar ⟨t, x⟩ → aRg t x epsilon constant
structure awo
    (F : uO.{u}) (T : ℝ) where
  extended : uO.{u}
  eVy : extended.interval ⊆ F.interval ∪ {T}
  bhC : F.interval ⊆ extended.interval
  forward : ∀ t : ℝ, t ∈ F.interval → (F.slice t).carrier → (extended.slice t).carrier
  inverse : ∀ t : ℝ, t ∈ F.interval → (extended.slice t).carrier → (F.slice t).carrier
  aa6 : ∀ t ht, ContMDiff (𝓡 3) (𝓡 3) ∞ (forward t ht)
  yF : ∀ t ht, ContMDiff (𝓡 3) (𝓡 3) ∞ (inverse t ht)
  tA : ∀ t ht, Function.LeftInverse (inverse t ht) (forward t ht)
  z7 : ∀ t ht, Function.RightInverse (inverse t ht) (forward t ht)
  amg : ∀ t ht x v w,
    (extended.metric t).inner (forward t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (forward t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (forward t ht) x w) = (F.metric t).inner x v w
  aBH : ∀ t ht x,
    (extended.connection t).aF (forward t ht x) =
      (F.connection t).aF x
  btZ : F.point → extended.point
  fnO : ∀ p, (btZ p).1 = p.1
  cKa : ∀ t ht x,
    btZ (⟨t, x⟩ : F.point) = (⟨t, forward t ht x⟩ : extended.point)
  iyo : Topology.IsOpenEmbedding btZ
  iyn : Set.range btZ =
    {p : extended.point | p.1 ∈ F.interval}
  aAZ : ∀ b t (_ht : t ∈ (F.box b).interval)
    (x : (F.box b).carrier.carrier),
    ∃ c, ∃ y : (extended.box c).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s (hs : s ∈ (F.box b).interval), |s - t| < δ →
        ∃ hc : s ∈ (extended.box c).interval,
          btZ (⟨s, (F.box b).forward s hs x⟩ : F.point) =
            (⟨s, (extended.box c).forward s hc y⟩ : extended.point)
abbrev aIR
    {F : uO.{u}} {T : ℝ}
    (E : awo F T) (epsilon : ℝ) :=
  zS E.extended T epsilon
structure apt
    {F : uO.{u}} {T : ℝ}
    (E : awo F T) (epsilon : ℝ) where
  carrier : Set (E.extended.slice T).carrier
  coordinate : (aZ × Set.Ico (0 : ℝ) 1) ≃ₜ carrier
  parameterization : e8 → (E.extended.slice T).carrier
  aLn : ∀ z : aZ × Set.Ico (0 : ℝ) 1,
    coordinate z = parameterization (z.1, (z.2 : ℝ))
  collar : ℝ
  bm3 : 0 < collar
  chV : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    parameterization (Set.univ ×ˢ Set.Ioo (-collar) 1)
  ecQ : ∀ z : e8, z.2 ∈ Set.Ico (0 : ℝ) 1 →
    Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) parameterization z)
  proper : ∀ K : Set (E.extended.slice T).carrier, IsCompact K →
    IsCompact {z : aZ × Set.Ico (0 : ℝ) 1 |
      parameterization (z.1, (z.2 : ℝ)) ∈ K}
  aa4 : Set (E.extended.slice T).carrier
  cKb : aa4 =
    parameterization '' (Set.univ ×ˢ ({0} : Set ℝ))
  tZ : ∃ N : aIR E epsilon,
    N.lK = aa4
  cKc : ∀ x ∈ carrier,
    ∃ N : aIR E epsilon, N.center = x
structure fYM
    {F : uO.{u}} {T : ℝ}
    (E : awo F T) (epsilon : ℝ) where
  basepoint : (E.extended.slice T).carrier
  carrier : Set (E.extended.slice T).carrier
  arX : carrier = connectedComponent basepoint
  coordinate : e8 ≃ₜ carrier
  parameterization : e8 → (E.extended.slice T).carrier
  aLn : ∀ z, coordinate z = parameterization z
  chV : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ parameterization
  ecQ : ∀ z,
    Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) parameterization z)
  cKc : ∀ x ∈ carrier,
    ∃ N : aIR E epsilon, N.center = x
structure aRs
    {F : uO.{u}} {T : ℝ}
    (E : awo F T) where
  basepoint : (E.extended.slice T).carrier
  component : Set (E.extended.slice T).carrier
  arX : component = connectedComponent basepoint
  xRs : ∀ x ∈ component,
    ∃ γ : Path basepoint x, Set.range γ ⊆ component
structure av6
    {F : uO.{u}} {T : ℝ}
    {E : awo F T} (K : aRs E) where
  exhaustion : CompactExhaustion K.component
  tail : ℕ → Set K.component
  gIO : ∀ n, ∃ x : K.component, x ∉ exhaustion n ∧
    tail n = connectedComponentIn (exhaustion n)ᶜ x
  nested : Antitone tail
  chb : ∀ n, ∀ L : Set K.component, IsCompact L → ¬ tail n ⊆ L
abbrev jVz
    {F : uO.{u}} {T : ℝ}
    (E : awo F T)
    (x : (E.extended.slice T).carrier) (epsilon C : ℝ) :=
  aRg (F := E.extended) T x epsilon C
theorem xRt : 4 < anJ := by
  unfold anJ; norm_num
theorem xRu :
    (32 : ℝ) + 6 * (2000000000004 : ℝ) ^ 2 < anJ ^ 2 := by
  unfold anJ; norm_num
structure arM
    {F : uO.{u}} {T : ℝ}
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M] [SecondCountableTopology M]
    (H : zX F T M) where
  jVA : IsOpen H.reference.anV
  pOO : ∀ x ∈ H.reference.anV,
    ∃ B : ℝ, ∃ t₀ : ℝ, H.reference.kQ ≤ t₀ ∧ t₀ < T ∧
      ∀ t, t₀ < t → t < T → |H.reference.scalar t x| ≤ B
  extension : awo F T
  bek : (extension.extended.slice T).carrier → M
  eVz : Set.range bek = H.reference.anV
  gIP : Topology.IsOpenEmbedding bek
  iyp : ContMDiff (𝓡 3) (𝓡 3) ∞ bek
  l2C : ∀ x,
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) bek x)
  pOP : T ∈ extension.extended.interval ↔ H.reference.anV.Nonempty
  eVA : RiemannianMetric 3 (extension.extended.slice T).carrier
  l2D : eVA = extension.extended.metric T
  arD : (extension.extended.slice T).carrier → ℝ
  bcI : arD = (extension.extended.connection T).aF
  dBA : ∃ L : ℝ, ∀ x, L ≤ arD x
  fYN : ∀ K : Set ℝ, IsCompact K → IsCompact (arD ⁻¹' K)
  l2E :
    ecP H.reference eVA bek
  cCz : Set.Ioc H.reference.kQ T ×
    (extension.extended.slice T).carrier → extension.extended.point
  pOQ : ∀ p, (cCz p).1 = p.1.1
  iyq : ∀ t (ht : t ∈ Set.Ioc H.reference.kQ T) (hlt : t < T) x,
    cCz (⟨t, ht⟩, x) = extension.btZ
      (⟨t, H.reference.forward t ⟨le_of_lt ht.1, hlt⟩ (bek x)⟩ : F.point)
  jVB : ∀ x,
    cCz (⟨T, ⟨H.reference.ag9, le_rfl⟩⟩, x) =
      (⟨T, x⟩ : extension.extended.point)
  jVC : Topology.IsOpenEmbedding cCz
  pOR : Set.range extension.btZ ∪ Set.range cCz = Set.univ
  l2F : ∀ t (_ht : t ∈ Set.Ioc H.reference.kQ T) x,
    ∃ b, ∃ y : (extension.extended.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s hs, |s - t| < δ → ∃ hb : s ∈ (extension.extended.box b).interval,
        cCz (⟨s, hs⟩, x) =
          (⟨s, (extension.extended.box b).forward s hb y⟩ : extension.extended.point)
  l2G : ∀ x : (extension.extended.slice T).carrier,
    ∃ P : aRs extension, P.basepoint = x
  l2H : ∀ K : aRs extension, ∀ e : av6 K,
    ∃ Hn : apt extension (anJ * H.epsilon),
      Hn.carrier ⊆ K.component ∧ ∃ n,
        Subtype.val '' e.tail n ⊆ Hn.carrier
  iyr : ∀ x : (extension.extended.slice T).carrier,
    H.r₀⁻¹ ^ 2 < arD x →
      jVz extension x (anJ * H.epsilon)
        (2 * H.constant)
def cJ9
    {F : uO.{u}} {T epsilon : ℝ}
    {E : awo F T} (H : apt E epsilon) (rho : ℝ) : Prop :=
  ∀ x ∈ H.aa4, (E.extended.connection T).aF x ≤ rho⁻¹ ^ 2
structure bcK
    {F : uO.{u}} {T epsilon delta : ℝ}
    {E : awo F T} (H : apt E epsilon)
    (N : aIR E delta) (rho : ℝ) where
  point : (E.extended.slice T).carrier
  bTh : point ∈ H.carrier \ N.lK
  carrier : Set (E.extended.slice T).carrier
  arX : carrier = connectedComponentIn (H.carrier \ N.lK) point
  cTz : ℝ
  ecR : 0 ≤ cTz
  dU3 : cTz < 1
  dU4 : H.parameterization '' (Set.univ ×ˢ Set.Ioo cTz 1) ⊆ carrier
  chb : ∀ K : Set (E.extended.slice T).carrier,
    IsCompact K → ¬ carrier ⊆ K
  ddK : Disjoint carrier
    {x | (E.extended.connection T).aF x ≤ rho⁻¹ ^ 2}
structure fnN
    {F : uO.{u}} {T : ℝ}
    (E : awo F T) (epsilon C rho delta : ℝ)
    (H : apt E epsilon) (h : ℝ) where
  h_pos : 0 < h
  ecS : h ≤ min (rho * delta) (rho / (2 * C))
  gIQ : ∀ x ∈ H.carrier,
    h⁻¹ ^ 2 ≤ (E.extended.connection T).aF x →
      ∃ N : aIR E delta, N.center = x ∧ N.carrier ⊆ H.carrier
  gIR : ∃ N : aIR E delta,
    N.center ∈ H.carrier ∧ N.carrier ⊆ H.carrier ∧
      (E.extended.connection T).aF N.center = h⁻¹ ^ 2 ∧
        Nonempty (bcK H N rho)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
def isq (e : ahQ g) (L : ℝ) : Set cZ :=
  e.coordinate '' (univ ×ˢ Ici L)
def bjs (e : ahQ g) (L : ℝ) : Set cZ :=
  (isq e L)ᶜ
def dUh (e : ahQ g) (L : ℝ) : Set cZ :=
  (e.coordinate '' (univ ×ˢ Ioi L))ᶜ
theorem pwX (e : ahQ g) : IsClosed e.carrier := by
  let : MetricSpace cZ := Proofs.M09.btR g
  rw [e.aCZ, ← compl_eq_univ_sdiff]
  apply IsOpen.isClosed_compl
  let : PseudoEMetricSpace cZ :=
    (Proofs.M09.btR g).toPseudoEMetricSpace
  let : EDist cZ := (Proofs.M09.btR g).toEDist
  change IsOpen {x : cZ | edist 0 x < ENNReal.ofReal e.radius}
  exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
theorem lQv (e : ahQ g) {L : ℝ} (hL : 0 ≤ L) :
    isq e L = e.carrier ∩ (fun x => (e.inverse x).2) ⁻¹' Ici L := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨gFU e (hL.trans hz.2), ?_⟩
    change L ≤ (e.inverse (e.coordinate z)).2
    rw [e.aZ1 ⟨mem_univ _, hL.trans hz.2⟩]
    exact hz.2
  · rintro ⟨hx, ju⟩
    exact ⟨e.inverse x, ⟨mem_univ _, ju⟩, e.aZ2 hx⟩
theorem w0w (e : ahQ g)
    {L : ℝ} (hL : 0 ≤ L) : IsClosed (isq e L) := by
  rw [lQv e hL]
  exact e.yF.continuousOn.snd.preimage_isClosed_of_isClosed
    (pwX e) isClosed_Ici
theorem bMA (e : ahQ g)
    {L : ℝ} (hL : 0 ≤ L) : IsOpen (bjs e L) :=
  (w0w e hL).isOpen_compl
theorem lQw (e : ahQ g)
    {L R : ℝ} (hLR : L ≤ R) : bjs e L ⊆ bjs e R := by
  apply compl_subset_compl.mpr
  exact image_mono (prod_mono_right (Ici_subset_Ici.mpr hLR))
theorem fVN (e : ahQ g)
    {L : ℝ} (hL : 0 ≤ L) {z : amy} (hz : 0 ≤ z.2) :
    e.coordinate z ∈ bjs e L ↔ z.2 < L := by
  change e.coordinate z ∉ isq e L ↔ _
  rw [lQv e hL]
  simp only [mem_inter_iff, gFU e hz, true_and,
    mem_preimage, mem_Ici, e.aZ1 ⟨mem_univ _, hz⟩, not_le]
theorem w0x (e : ahQ g)
    {L : ℝ} (hL : 0 ≤ L) {z : amy} (hz : 0 ≤ z.2) :
    e.coordinate z ∈ dUh e L ↔ z.2 ≤ L := by
  constructor
  · intro hx
    by_contra h
    exact hx ⟨z, ⟨mem_univ _, lt_of_not_ge h⟩, rfl⟩
  · rintro ju ⟨a, ha, heq⟩
    have haz : a = z := by
      have hi := congrArg e.inverse heq
      rwa [e.aZ1 ⟨mem_univ _, hL.trans ha.2.le⟩,
        e.aZ1 ⟨mem_univ _, hz⟩] at hi
    rw [haz] at ha
    exact (not_lt_of_ge ju) ha.2
theorem jP2 (e : ahQ g)
    {L : ℝ} (hL : 0 ≤ L) : IsCompact (dUh e L) := by
  have hclosed : IsClosed (dUh e L) :=
    (ebD e (isOpen_univ.prod isOpen_Ioi)
      (fun z hz => hL.trans_lt hz.2)).isClosed_compl
  have aa9 : IsCompact (e.coordinate '' (univ ×ˢ Icc (0 : ℝ) L)) := by
    apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    apply e.av5.continuousOn.mono
    intro z hz
    exact ⟨mem_univ _, by
      change -e.collar < z.2
      linarith [hz.2.1, e.bm3]⟩
  apply (e.b6I.union aa9).of_isClosed_subset hclosed
  intro x hx
  by_cases lP : x ∈ e.vQ
  · exact Or.inl lP
  have o7 : x ∈ e.carrier := by
    rw [e.aCZ]
    refine ⟨mem_univ _, fun hb => lP ?_⟩
    rw [e.dD9]
    exact (show g.edist 0 x < ENNReal.ofReal e.radius from hb).le
  have ju : (e.inverse x).2 ≤ L := by
    by_contra h
    exact hx ⟨e.inverse x, ⟨mem_univ _, lt_of_not_ge h⟩, e.aZ2 o7⟩
  exact Or.inr ⟨e.inverse x,
    ⟨mem_univ _, e.inverse_domain x o7, ju⟩, e.aZ2 o7⟩
theorem w0y (e : ahQ g)
    {L R : ℝ} (hLR : L < R) : dUh e L ⊆ bjs e R := by
  intro x hx htail
  obtain ⟨z, hz, rfl⟩ := htail
  exact hx ⟨z, ⟨mem_univ _, hLR.trans_le hz.2⟩, rfl⟩
theorem pwY (e : ahQ g)
    {K : Set cZ} (hK : IsCompact K) :
    ∃ L : ℝ, 1 < L ∧ K ⊆ bjs e L := by
  have hKC := hK.inter_right (pwX e)
  have hc : ContinuousOn (fun x => (e.inverse x).2) (K ∩ e.carrier) :=
    e.yF.continuousOn.snd.mono inter_subset_right
  obtain ⟨C, hC⟩ := (hKC.image_of_continuousOn hc).bddAbove
  let L := max 1 C + 1
  have hL : 1 < L := by dsimp [L]; linarith [le_max_left (1 : ℝ) C]
  refine ⟨L, hL, ?_⟩
  intro x hx htail
  rw [lQv e (by linarith)] at htail
  have hb := hC (mem_image_of_mem (fun y : cZ => (e.inverse y).2) ⟨hx, htail.1⟩)
  have hh : L ≤ (e.inverse x).2 := htail.2
  dsimp [L] at hh
  linarith [le_max_right (1 : ℝ) C]
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g0 : k5} (F : ao0 g0)
theorem iss (P : kD.{0})
    {t K : ℝ} (ht : t ∈ Ico 0 F.lifetime) (hK : 0 ≤ K)
    (kL : ∀ s ∈ Icc 0 t, ∀ x : cZ,
      (F.flow.connection s).iQ x ≤ K) (x v : cZ) :
    Real.exp (-6 * K * t) * g0.metric.inner x v v ≤ (F.flow.metric t).inner x v v ∧
      (F.flow.metric t).inner x v v ≤ Real.exp (6 * K * t) * g0.metric.inner x v v := by
  have h := P.aj0 3 cZ (Ico 0 F.lifetime) F.flow
    0 t K ⟨le_rfl, F.ayl⟩ ht ht.1 hK kL x v
  rw [F.aPW] at h
  norm_num at h ⊢
  exact h
theorem pwT (P : kD.{0})
    {t K : ℝ} (ht : t ∈ Ico 0 F.lifetime) (hK : 0 ≤ K)
    (kL : ∀ s ∈ Icc 0 t, ∀ x : cZ,
      (F.flow.connection s).iQ x ≤ K) (x v : cZ) :
    g0.metric.cV x v ≤ Real.exp (3 * K * t) * (F.flow.metric t).cV x v := by
  have h := mul_le_mul_of_nonneg_left (iss F P ht hK kL x v).1
    (Real.exp_nonneg (6 * K * t))
  have hcancel : Real.exp (6 * K * t) * Real.exp (-6 * K * t) = 1 := by
    rw [← Real.exp_add, show 6 * K * t + -6 * K * t = 0 by ring, Real.exp_zero]
  have d7 : g0.metric.inner x v v ≤
      Real.exp (6 * K * t) * (F.flow.metric t).inner x v v := by
    simpa only [← mul_assoc, hcancel, one_mul] using h
  have hexp : Real.exp (6 * K * t) = Real.exp (3 * K * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have yT := Real.sqrt_le_sqrt d7
  rw [hexp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at yT
  exact yT
theorem eTQ (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 F.lifetime) : mC (F.flow.metric t) := by
  obtain ⟨K, hK, hbound⟩ := F.bf1 t ht.1 ht.2
  exact RiemannianMetric.jPT
    g0.metric (F.flow.metric t) 0 g0.complete (Real.exp_pos _)
    (pwT F P ht hK
      (fun s hs x => (le_abs_self _).trans (hbound s hs x)))
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wZK {g0 : k5}
    (E0 : aHV g0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ x : cZ,
      g0.connection.aah j x ≤ C := by
  induction k with
  | zero =>
      obtain ⟨C, hC, hb⟩ := E0.fUt 0
      refine ⟨C, hC, fun j hj x => ?_⟩
      have : j = 0 := by omega
      subst j
      exact hb x
  | succ k ih =>
      obtain ⟨C, hC, hb⟩ := ih
      obtain ⟨A, _hA, ha⟩ := E0.fUt (k + 1)
      refine ⟨max C A, hC.trans (le_max_left _ _), fun j hj x => ?_⟩
      by_cases hjk : j ≤ k
      · exact (hb j hjk x).trans (le_max_left _ _)
      · have : j = k + 1 := by omega
        subst j
        exact (ha x).trans (le_max_right _ _)
theorem pwI (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).aah k x ≤ C := by
  obtain ⟨A, _hA, hA⟩ := wZK E0 k
  obtain ⟨C, hC, hest⟩ := wSu P 3 k
    (hB.trans_le (le_max_left B A)) hS
  have hpair : (⟨F.flow.metric 0, F.flow.connection 0⟩ :
      Σ g : RiemannianMetric 3 cZ, aO g) =
        ⟨g0.metric, g0.connection⟩ :=
    Sigma.mk.inj_iff.mpr ⟨F.aPW, F.b6J⟩
  have oC (j : ℕ) (hj : j ≤ k) (x : cZ) :
      (F.flow.connection 0).aah j x ≤ A := by
    have heq := congrArg (fun p : Σ g : RiemannianMetric 3 cZ,
      aO g => p.2.aah j x) hpair
    exact heq.le.trans (hA j hj x)
  refine ⟨C, hC, fun t ht x => ?_⟩
  let T := (t + S) / 2
  have hT : 0 < T := by dsimp [T]; linarith [ht.1]
  have htT : t ≤ T := by dsimp [T]; linarith [ht.2]
  have hTS : T < S := by dsimp [T]; linarith [ht.2]
  have hsub : Icc 0 T ⊆ Ico 0 F.lifetime :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt (hTS.trans_le hSF)⟩
  have hne : (Icc 0 T).Nontrivial :=
    ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, ne_of_lt hT⟩
  let G := Poincare.Geometry.bY.ad8.asr F.flow hsub ordConnected_Icc hne
  apply hest cZ T hT hTS.le G
  · change mC (F.flow.metric 0)
    rw [F.aPW]
    exact g0.complete
  · exact fun s hs y => (kL s ⟨hs.1, hs.2.trans_lt hTS⟩ y).trans (le_max_left _ _)
  · exact fun j hj y => (oC j hj y).trans (le_max_right _ _)
  · exact ⟨ht.1, htT⟩
end PoincareMT.nD
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.nD
theorem w0l {g0 : k5}
    {c : Set (ao0 g0)} (hc : IsChain eUd c)
    (hne : c.Nonempty) (hbdd : BddAbove ((fun F => F.lifetime) '' c)) :
    ∃ G : ao0 g0, G.lifetime = sSup ((fun F => F.lifetime) '' c) ∧
      ∀ F ∈ c, eUd F G := by
  classical
  let L := (fun F : ao0 g0 => F.lifetime) '' c
  let S := sSup L
  obtain ⟨F0, hF0⟩ := hne
  have dEB : L.Nonempty := ⟨F0.lifetime, F0, hF0, rfl⟩
  have hle (F : c) : F.val.lifetime ≤ S := le_csSup hbdd ⟨F.val, F.property, rfl⟩
  have hS : 0 < S := F0.ayl.trans_le (hle ⟨F0, hF0⟩)
  have hcover : ∀ t ∈ Ico 0 S, ∃ F : c, t ∈ Ico 0 F.val.lifetime := by
    intro t ht
    obtain ⟨T, ⟨F, hF, rfl⟩, htF⟩ := exists_lt_of_lt_csSup dEB ht.2
    exact ⟨⟨F, hF⟩, ht.1, htF⟩
  let index : ℝ → c := fun t =>
    if h : ∃ F : c, t ∈ Ico 0 F.val.lifetime then h.choose else ⟨F0, hF0⟩
  have hindex {t : ℝ} (ht : t ∈ Ico 0 S) :
      t ∈ Ico 0 (index t).val.lifetime := by
    dsimp [index]
    rw [dif_pos (hcover t ht)]
    exact (hcover t ht).choose_spec
  let data := fun t => gF6 (index t).val t
  have hmatch (F : c) {t : ℝ} (ht : t ∈ Ico 0 S)
      (htF : t ∈ Ico 0 F.val.lifetime) : data t = gF6 F.val t :=
    wZS hc (index t).property F.property (hindex ht) htF
  let g := fun t => (data t).1
  let D := fun t => (data t).2
  have hnontrivial : (Ico 0 S).Nontrivial := by
    refine ⟨0, ⟨le_rfl, hS⟩, S / 2, ⟨by linarith, by linarith⟩, ?_⟩
    linarith
  have hloc : ∀ t ∈ Ico 0 S, ∃ K : Set ℝ, ∃ F : bY 3 cZ K,
      t ∈ K ∧ K ∈ 𝓝[Ico 0 S] t ∧ g =ᶠ[𝓝[Ico 0 S] t] F.metric := by
    intro t ht
    obtain ⟨F, htF⟩ := hcover t ht
    have hK : Ico 0 F.val.lifetime ∈ 𝓝[Ico 0 S] t := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htF.2)] with s hs hs'
      exact ⟨hs.1, hs'⟩
    refine ⟨Ico 0 F.val.lifetime, F.val.flow, htF, hK, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hK] with s hs hsF
    exact congrArg Sigma.fst (hmatch F hs hsF)
  let G := ptl (Ico 0 S) g D ordConnected_Ico hnontrivial hloc
  have hzero := Sigma.mk.inj_iff.mp (hmatch ⟨F0, hF0⟩
    ⟨le_rfl, hS⟩ ⟨le_rfl, F0.ayl⟩)
  let U : ao0 g0 := {
    lifetime := S
    ayl := hS
    flow := G
    aPW := hzero.1.trans F0.aPW
    b6J := hzero.2.trans F0.b6J
    bf1 := by
      intro T0 hT0 eUg
      obtain ⟨F, htF⟩ := hcover T0 ⟨hT0, eUg⟩
      obtain ⟨K, hK, hbound⟩ := F.val.bf1 T0 hT0 htF.2
      refine ⟨K, hK, fun t ht x => ?_⟩
      have heq := congrArg Sigma.fst (hmatch F
        ⟨ht.1, ht.2.trans_lt eUg⟩ ⟨ht.1, ht.2.trans_lt htF.2⟩)
      have hnorm := irR heq
        (G.connection t) (F.val.flow.connection t) x
      exact (congrArg abs hnorm).le.trans (hbound t ht x) }
  refine ⟨U, rfl, fun F hF => ⟨hle ⟨F, hF⟩, fun t ht => ?_⟩⟩
  exact (hmatch ⟨F, hF⟩ ⟨ht.1, ht.2.trans_le (hle ⟨F, hF⟩)⟩ ht).symm
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.abI
theorem wR9
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U)
    (hU : IsOpen U) (h0 : 0 ∈ I) (jg : 0 < scale)
    (g : RiemannianMetric 3 C.carrier) {o : C.carrier} (ho : o ∈ U)
    {p : F.point} (hp : e.aaF 0 h0 o = p) {a : ℝ}
    (hcover : ∀ x ∈ (F.metric p.1).ball p.2 (a / Real.sqrt scale),
      ∃ y ∈ U, e.aaF 0 h0 y = (⟨p.1, x⟩ : F.point))
    (hbound : ∀ x ∈ U, g.edist o x ≤ ENNReal.ofReal (2 * a) →
      ∀ v : TangentSpace (𝓡 3) x,
        (1 / 2 : ℝ) * g.inner x v v ≤ e.abL 0 h0 x v v) :
    ∀ x ∈ (F.metric p.1).ball p.2 (a / Real.sqrt scale),
      ∃ y ∈ g.ball o (2 * a) ∩ U,
        e.aaF 0 h0 y = (⟨p.1, x⟩ : F.point) := by
  subst p
  let : T3Space C.carrier := C.t3Space
  let f := e.fVa hU 0 h0
  let h := F.metric (origin + 0 / scale)
  have hq : 0 < Real.sqrt scale := Real.sqrt_pos.mpr jg
  have hr : (2 * Real.sqrt scale) * (a / Real.sqrt scale) = 2 * a := by
    field_simp
  have himage : h.ball (f o) (a / Real.sqrt scale) ⊆ f.target := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hcover x hx
    have he' : e.forward 0 h0 y = x := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    exact ⟨y, hy, he'⟩
  have hlocal := g.jPF h f
    ((e.wOX hU 0 h0).of_le (by simp))
    ((e.wOY hU 0 h0).of_le (by simp))
    ho (mul_pos two_pos hq) himage (fun x hx hd v => by
      apply g.lNp h v _ jg.le
      exact hbound x hx (by simpa only [hr] using hd) v)
  rw [hr] at hlocal
  intro x hx
  obtain ⟨y, hy, he⟩ := hlocal hx
  refine ⟨y, hy, ?_⟩
  exact congrArg (fun z : (F.slice (origin + 0 / scale)).carrier =>
    (⟨origin + 0 / scale, z⟩ : F.point)) he
end PoincareMT.abI
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.nD
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
  [T3Space M] [T3Space N] [MeasurableSpace M] [MeasurableSpace N]
  [BorelSpace M] [BorelSpace N]
theorem wRZ
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : M → N) (A : Set M) {C : ℝ≥0}
    (hbound : ∀ x ∈ A, ∀ y ∈ A,
      h.edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y) :
    m7 h (f '' A) ≤
      (C : ℝ≥0∞) ^ n * m7 g A := by
  let : EMetricSpace M := g.fVz
  let : EMetricSpace N := h.fVz
  have zO : LipschitzOnWith C f A := hbound
  have hH := zO.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at hH
  change aO1 n * _ ≤
    (C : ℝ≥0∞) ^ n * (aO1 n * _)
  calc
    _ ≤ aO1 n * ((C : ℝ≥0∞) ^ n * _) := mul_le_mul_right hH _
    _ = _ := by ac_rfl
theorem dEt
    [SecondCountableTopology M]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : OpenPartialHomeomorph M N)
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) 1 e e.source) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ e.source, ∀ v : TangentSpace (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v)
    {A : Set M} (hA : MeasurableSet A) (bo3 : A ⊆ e.source) :
    m7 h (e '' A) ≤
      ENNReal.ofReal C ^ n * m7 g A := by
  let μ := m7 h
  let pulled := (μ.restrict e.target).map e.symm
  have hlocal : ∀ x ∈ e.source, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ B : Set M, MeasurableSet B → B ⊆ V →
        pulled B ≤ ENNReal.ofReal C ^ n * m7 g B := by
    intro x hx
    obtain ⟨V, hVo, hxV, hVU, hV⟩ :=
      g.wR0 h e e.open_source hf hC hbound hx
    refine ⟨V, hVo, hxV, fun B hB hBV => ?_⟩
    rw [M10.dbT e μ hB (hBV.trans hVU)]
    have hb := wRZ g h e B
      (C := Real.toNNReal C) (fun y hy z hz => hV y (hBV hy) z (hBV hz))
    simpa only [ENNReal.ofNNReal_toNNReal] using hb
  have hb := M10.ebz hlocal hA bo3
  rwa [M10.dbT e μ hA bo3] at hb
theorem irX
    [SecondCountableTopology N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : OpenPartialHomeomorph M N)
    (hf : ContMDiffOn (𝓡 n) (𝓡 n) 1 e e.source)
    (hi : ContMDiffOn (𝓡 n) (𝓡 n) 1 e.symm e.target) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ e.source, ∀ v : TangentSpace (𝓡 n) x,
      g.cV x v ≤ C * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v))
    {A : Set M} (hA : MeasurableSet A) (bo3 : A ⊆ e.source) :
    m7 g A ≤ ENNReal.ofReal C ^ n * m7 h (e '' A) := by
  have a5l : MeasurableSet (e '' A) := by
    rw [e.image_eq_target_inter_inv_preimage bo3]
    have hpre : MeasurableSet ((fun y : e.target => e.symm y) ⁻¹' A) :=
      (continuousOn_iff_continuous_domRestrict.mp e.symm.continuousOn).measurable hA
    convert (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr
      hpre using 1
    ext y
    simp [and_comm]
  have htarget : e '' A ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (bo3 hx)
  have hb := dEt h g e.symm hi hC
    (fun y hy v => g.flU h e hf hi hy
      (hbound (e.symm y) (e.map_target hy)) v) a5l htarget
  have wL : e.symm '' (e '' A) = A := e.symm_image_image_of_subset_source bo3
  rwa [wL] at hb
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wUS (F : bY n M J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → M} {τ : E → ℝ} {A : Set E} {p : E} (hp : τ p ∈ J)
    (hA : MapsTo τ A J) (hτ : ContDiffAt ℝ ∞ τ p)
    (hf : ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ f p) (v w : E) :
    ContDiffWithinAt ℝ ∞ (fun z => (F.metric (τ z)).inner (f z)
      (mfderiv 𝓘(ℝ, E) (𝓡 n) f z v)
      (mfderiv 𝓘(ℝ, E) (𝓡 n) f z w)) A p := by
  have hmap : MapsTo (fun z => (τ z, f z)) A (J ×ˢ (univ : Set M)) :=
    fun z hz => ⟨hA hz, mem_univ _⟩
  have hg := (F.smooth (τ p, f p) ⟨hp, mem_univ _⟩).comp p
    (hτ.contMDiffAt.prodMk hf).contMDiffWithinAt hmap
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (RiemannianMetric.ceO hf v).contMDiffWithinAt
    (RiemannianMetric.ceO hf w).contMDiffWithinAt
  have hh := (Bundle.contMDiffWithinAt_totalSpace.mp h).2
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] at hh
  convert! contMDiffWithinAt_iff_contDiffWithinAt.mp hh using 1
theorem lNC (F : bY n M J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → M} {U : Set E} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ φ U)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {K : Set ℝ} (hK : MapsTo τ K J)
    (v w : E) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => (F.metric (τ z.1)).inner (φ z.2)
      (mfderiv 𝓘(ℝ, E) (𝓡 n) φ z.2 v)
      (mfderiv 𝓘(ℝ, E) (𝓡 n) φ z.2 w)) (K ×ˢ U) := by
  let f : ℝ × E → M := fun z => φ z.2
  have hf {z : ℝ × E} (hz : z.2 ∈ U) :
      ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ f z :=
    ((hφ z.2 hz).contMDiffAt (hU.mem_nhds hz)).comp z contDiffAt_snd.contMDiffAt
  intro p hp
  apply (F.wUS (τ := fun z : ℝ × E => τ z.1)
    (f := f) (p := p) (hK hp.1)
    (fun _ hz => hK hz.1) (hτ.contDiffAt.comp p contDiffAt_fst)
    (hf hp.2) (0, v) (0, w)).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [Filter.mem_of_superset self_mem_nhdsWithin (fun z hz => hz.2)]
    with z hz
  have ha := RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp)) v
  have hb := RiemannianMetric.dNd ((hf hz).mdifferentiableAt (by simp)) w
  rw [← ha, ← hb]
theorem dSp (F : bY n M J) (q : M) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
      (F.metric z.1).inner ((extChartAt (𝓡 n) q).symm z.2)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z.2
          (EuclideanSpace.basisFun (Fin n) ℝ a))
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z.2
          (EuclideanSpace.basisFun (Fin n) ℝ b)))
      (J ×ˢ (extChartAt (𝓡 n) q).target) := by
  exact F.lNC (isOpen_extChartAt_target q)
    (contMDiffOn_extChartAt_symm q) contDiff_id (fun _ hz => hz)
    (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wRe {k : ℕ}
    (D : aO g) {T : r6 n M k}
    (hT : vX T) (hpar : D.j7 T = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (a b : TangentSpace (𝓡 n) x) (v : Fin k → TangentSpace (𝓡 n) x) :
    D.j7
      (fun y (w : Fin (k + 1) → TangentSpace (𝓡 n) y) =>
        mvfderiv (𝓡 n) f y (w 0) * T y (fun i => w i.succ)) x
      (Fin.cons a (Fin.cons b v)) = D.k8 f x a b * T x v := by
  let E := EuclideanSpace ℝ (Fin n)
  let Y := FiberBundle.extend E b
  let Z := fun i => FiberBundle.extend E (v i)
  let p := fun y => mvfderiv (𝓡 n) f y (Y y)
  let q := fun y => T y (fun i => Z i y)
  have hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) x :=
    FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) E b
  have hp := (M04.cON (hf x) hY).mdifferentiableAt (by simp)
  have hq := (hT.ptu x v).mdifferentiableAt (by simp)
  have hprod := mvfderiv_fun_mul hp hq
  have ptv := congrFun (congrFun hpar x) (Fin.cons a v)
  have cyx : mvfderiv (𝓡 n) q x a =
      ∑ i, T x (Function.update v i (D.connection (Z i) x a)) := by
    change mvfderiv (𝓡 n) q x a -
      ∑ i, T x (Function.update v i (D.connection (Z i) x a)) = 0 at ptv
    exact sub_eq_zero.mp ptv
  simp only [j7, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, Fin.update_cons_zero, ← Fin.cons_update]
  change mvfderiv (𝓡 n) (fun y => p y * q y) x a -
    (mvfderiv (𝓡 n) f x (D.connection Y x a) * T x v +
      ∑ i, mvfderiv (𝓡 n) f x b *
        T x (Function.update v i (D.connection (Z i) x a))) = _
  rw [hprod]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change p x * mvfderiv (𝓡 n) q x a + q x * mvfderiv (𝓡 n) p x a - _ = _
  rw [cyx, ← Finset.mul_sum]
  simp only [p, q, Y, Z, FiberBundle.extend_apply_self]
  simp only [k8, axg, FiberBundle.extend_apply_self]
  ring
theorem wRf {k : ℕ}
    (D : aO g) {T : r6 n M k}
    (hT : vX T) (hpar : D.j7 T = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (v : Fin k → TangentSpace (𝓡 n) x) :
    D.agS (fun y w => f y * T y w) x v = D.laplacian f x * T x v := by
  have fO : D.j7 (fun y w => f y * T y w) =
      fun y w => mvfderiv (𝓡 n) f y (w 0) * T y (fun i => w i.succ) := by
    funext y w
    rw [D.wRg hT hf, hpar]
    simp
  simp only [agS, aaC, fO,
    D.wRe hT hpar hf,
    laplacian, Finset.sum_mul]
end PoincareMT.aO
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ab9
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : TopologicalSpace C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
local instance : IsManifold (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
theorem jPe
    {K : Set C.limit.rS.carrier} (hK : IsCompact K) :
    let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
      fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
    ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧
      ∀ x ∈ K, ∀ v : TangentSpace (𝓡 3) x,
        (1 / 2 : ℝ) * (C.limit.flow.metric 0).inner x v v ≤
          (C.embedding k).abL 0 (h0 k) x v v ∧
        (C.embedding k).abL 0 (h0 k) x v v ≤
          2 * (C.limit.flow.metric 0).inner x v v := by
  classical
  let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  have hlocal (q : C.limit.rS.carrier) :
      ∃ V : Set C.limit.rS.carrier, V ∈ 𝓝 q ∧
        ∀ᶠ k : ℕ in atTop, ∀ x ∈ V, ∀ v : TangentSpace (𝓡 3) x,
          (1 / 2 : ℝ) * (C.limit.flow.metric 0).inner x v v ≤
            (C.embedding k).abL 0 (h0 k) x v v ∧
          (C.embedding k).abL 0 (h0 k) x v v ≤
            2 * (C.limit.flow.metric 0).inner x v v := by
    let c := extChartAt (𝓡 3) q
    obtain ⟨H, hH, hqH, hHt⟩ := exists_compact_subset
      (isOpen_extChartAt_target (I := 𝓡 3) q) (mem_extChartAt_target (I := 𝓡 3) q)
    let V := c.source ∩ c ⁻¹' H
    have hV : V ∈ 𝓝 q := inter_mem
      (extChartAt_source_mem_nhds (I := 𝓡 3) q)
      ((continuousAt_extChartAt (I := 𝓡 3) q).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp hqH))
    refine ⟨V, hV, ?_⟩
    filter_upwards [C.wUq q hH hHt]
      with k hk x hx v
    have aIa : x ∈ c.symm '' H := ⟨c x, hx.2, c.left_inv hx.1⟩
    obtain ⟨y, hy, rfl⟩ := aIa
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (hHt hy)
    obtain ⟨w, rfl⟩ := hi.surjective v
    exact hk.2 y hy w
  choose V hV hbound using hlocal
  obtain ⟨s, _, hcover⟩ := hK.elim_nhds_subcover V (fun q _ => hV q)
  obtain ⟨j, hj⟩ := C.aoZ hK
  filter_upwards [s.eventually_all.mpr (fun q _ => hbound q), eventually_ge_atTop j]
    with k hk hjk
  refine ⟨hj.trans (C.exhaustion.avu hjk), ?_⟩
  intro x hx v
  obtain ⟨q, hqs, hxq⟩ : ∃ q ∈ s, x ∈ V q := by
    simpa only [mem_iUnion, exists_prop] using hcover hx
  exact hk q hqs x hxq v
end PoincareMT.ab9
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (dp5)
end PoincareMT.Proofs.M09
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (d7Z)
end PoincareMT.M10
namespace PoincareMT.M10
export PoincareMT.abG (eO1)
end PoincareMT.M10
namespace PoincareMT.M10
export PoincareMT.abG (fNM)
end PoincareMT.M10
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (aUf)
end PoincareMT.M10
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (eQ0)
end PoincareMT.M10
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
def bk9 (s : ℝ) (z : amy) : amy :=
  (z.1, z.2 + s)
theorem flL (s : ℝ) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (bk9 s) :=
  contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
set_option backward.isDefEq.respectTransparency false in
theorem jPc (s : ℝ) (z : amy)
    (v : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (bk9 s) z v = v := by
  have hs : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : amy => q.2 + s) z :=
    mdifferentiableAt_snd.add mdifferentiableAt_const
  have hd : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : amy => q.2 + s) z =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd z := by
    change mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun q : amy => q.2 + s) z =
        mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) Prod.snd z
    rw [mvfderiv_fun_add mdifferentiableAt_snd mdifferentiableAt_const,
      mvfderiv_const, add_zero]
  erw [bk9, mfderiv_prodMk mdifferentiableAt_fst hs,
    hd, mfderiv_fst, mfderiv_snd]
  rfl
variable {g : RiemannianMetric 3 cZ}
def amH (e : ahQ g) (s : ℝ)
    (x : cZ) : cZ :=
  e.coordinate (bk9 s (e.inverse x))
theorem bPY (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 ≤ z.2) :
    amH e s (e.coordinate z) = e.coordinate (z.1, z.2 + s) := by
  rw [amH, e.aZ1 ⟨mem_univ _, hz⟩]
  rfl
theorem flZ (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 < z.2) (hsz : 0 < z.2 + s) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (amH e s) (e.coordinate z) := by
  have hleft : e.inverse (e.coordinate z) = z :=
    e.aZ1 ⟨mem_univ _, hz.le⟩
  have hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e.coordinate
      (bk9 s (e.inverse (e.coordinate z))) := by
    rw [hleft]
    exact dp6 e hsz
  have ht : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (bk9 s) (e.inverse (e.coordinate z)) :=
    (flL s).contMDiffAt
  exact hc.comp (e.coordinate z) (ht.comp (e.coordinate z) (fVO e hz))
set_option backward.isDefEq.respectTransparency false in
theorem jP7 (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 < z.2) (hsz : 0 < z.2 + s)
    (u : TangentSpace (𝓡 3) (e.coordinate z)) :
    mfderiv (𝓡 3) (𝓡 3) (amH e s) (e.coordinate z) u =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate (z.1, z.2 + s)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u) := by
  have hleft : e.inverse (e.coordinate z) = z :=
    e.aZ1 ⟨mem_univ _, hz.le⟩
  have hi := (fVO e hz).mdifferentiableAt (by simp)
  have hs := (flL s).mdifferentiable (by simp)
  have hc : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate
      (bk9 s (e.inverse (e.coordinate z))) := by
    rw [hleft]
    exact (dp6 e hsz).mdifferentiableAt (by simp)
  change mfderiv (𝓡 3) (𝓡 3)
    (e.coordinate ∘ (bk9 s ∘ e.inverse)) (e.coordinate z) u = _
  have ht : MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (bk9 s ∘ e.inverse) (e.coordinate z) :=
    (hs (e.inverse (e.coordinate z))).comp (e.coordinate z) hi
  erw [mfderiv_comp (e.coordinate z) hc ht,
    mfderiv_comp (e.coordinate z) (hs (e.inverse (e.coordinate z))) hi]
  change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate
    (bk9 s (e.inverse (e.coordinate z)))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (bk9 s) (e.inverse (e.coordinate z))
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u)) = _
  erw [jPc]
  congr 2
  exact congrArg (bk9 s) hleft
set_option backward.isDefEq.respectTransparency false in
theorem jP1 (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 < z.2) (hsz : 0 < z.2 + s)
    (u v : TangentSpace (𝓡 3) (e.coordinate z)) :
    g.inner (e.coordinate z) u v =
      g.inner (amH e s (e.coordinate z))
        (mfderiv (𝓡 3) (𝓡 3) (amH e s) (e.coordinate z) u)
        (mfderiv (𝓡 3) (𝓡 3) (amH e s) (e.coordinate z) v) := by
  erw [bPY e s hz.le,
    jP7 e s hz hsz, jP7 e s hz hsz,
    e.amg _ hsz.le, pw1 e hz]
  rfl
theorem pxl (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 < z.2) (hsz : 0 < z.2 + s) :
    ∃ U : Set cZ, IsOpen U ∧ e.coordinate z ∈ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (amH e s) U ∧
      ∀ x ∈ U, ∀ u v : TangentSpace (𝓡 3) x,
        g.inner x u v = g.inner (amH e s x)
          (mfderiv (𝓡 3) (𝓡 3) (amH e s) x u)
          (mfderiv (𝓡 3) (𝓡 3) (amH e s) x v) := by
  let V : Set amy := univ ×ˢ Ioi (max 0 (-s))
  have hpos : ∀ w ∈ V, 0 < w.2 := fun _ hw => (le_max_left _ _).trans_lt hw.2
  have hshift : ∀ w ∈ V, 0 < w.2 + s := by
    intro w hw
    have h := (le_max_right 0 (-s)).trans_lt hw.2
    linarith
  refine ⟨e.coordinate '' V,
    ebD e (isOpen_univ.prod isOpen_Ioi) hpos,
    ⟨z, ⟨mem_univ _, max_lt_iff.mpr ⟨hz, by linarith⟩⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h := flZ e s (hpos w hw) (hshift w hw)
    exact h.contMDiffWithinAt
  · rintro _ ⟨w, hw, rfl⟩ u v
    exact jP1 e s (hpos w hw) (hshift w hw) u v
end PoincareMT.nD
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.nD
theorem pvW {a r : ℝ} (ha : 0 ≤ a) (hr : r ≤ a) :
    blc a r = eT8 (r ^ 2) := by
  by_cases h : r = 0
  · simp only [h, blc, if_true, zero_pow (by decide : 2 ≠ 0),
      wWH]
  · rw [blc, if_neg h, jQg ha hr, pvO h]
    have hc := Real.cos_two_mul (r / 2)
    rw [show 2 * (r / 2) = r by ring] at hc
    have hs := Real.sin_sq_add_cos_sq (r / 2)
    field_simp
    nlinarith
theorem wW2 {a r : ℝ} (ha : 0 ≤ a) (hr : r ≤ a) :
    bP2 a r = fVQ (r ^ 2) := by
  by_cases h : r = 0
  · simp only [h, bP2, if_true, zero_pow (by decide : 2 ≠ 0),
      wWI]
  · rw [bP2, if_neg h, pvW ha hr,
      wWO h]
theorem lPA (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (blc a) r := by
  apply (((lPB a).contDiffAt.div contDiffAt_id hr).pow 2).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hr] with s hs
  exact if_neg hs
theorem pvX (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (bP2 a) r := by
  apply (((contDiffAt_const (c := (1 : ℝ))).sub (lPA a hr)).div
    (contDiffAt_id.pow 2) (pow_ne_zero 2 hr)).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hr] with s hs
  exact if_neg hs
theorem wW3 {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (fun x : cZ => blc a ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hs : ContDiffAt ℝ ∞ eT8 (‖(0 : cZ)‖ ^ 2) := by
      simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        wWL.contDiffAt                     (n := ∞)
    apply (hs.comp 0 (contDiffAt_id.norm_sq ℝ)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : cZ) ha] with y hy
    exact pvW ha.le
      (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hy))
  · exact (lPA a (norm_ne_zero_iff.mpr hx)).comp x
      (contDiffAt_norm ℝ hx)
theorem wW4 {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (fun x : cZ => bP2 a ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hs : ContDiffAt ℝ ∞ fVQ (‖(0 : cZ)‖ ^ 2) := by
      simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        wWM.contDiffAt                     (n := ∞)
    apply (hs.comp 0 (contDiffAt_id.norm_sq ℝ)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : cZ) ha] with y hy
    exact wW2 ha.le
      (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hy))
  · exact (pvX a (norm_ne_zero_iff.mpr hx)).comp x
      (contDiffAt_norm ℝ hx)
theorem pvU {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (aXt a) := by
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ := innerSL ℝ
  have : IsBoundedSMul ℝ (cZ →L[ℝ] cZ →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := cZ →L[ℝ] cZ →L[ℝ] ℝ)
  exact ((wW3 ha).smul (contDiff_const (c := B))).add
    ((wW4 ha).smul (B.contDiff.smulRight B.contDiff))
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
theorem wNk
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [PseudoMetricSpace Y]
    {f : ℝ × X → Y} {U : Set X} (hU : IsOpen U)
    (sO : ContinuousOn (fun x => f (0, x)) U)
    (hlim : ∀ K : Set X, IsCompact K → K ⊆ U → ∀ eta : ℝ, 0 < eta →
      ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d →
        ∀ x ∈ K, dist (f (t, x)) (f (0, x)) < eta)
    {x : X} (hx : x ∈ U) :
    ContinuousWithinAt f (Ici 0 ×ˢ U) (0, x) := by
  have hleft : ContinuousWithinAt (fun p : ℝ × X => f (-p.1, p.2))
      (Iic 0 ×ˢ U) (0, x) := by
    apply Poincare.po8 hU
      (by simpa only [neg_zero] using sO) ?_ hx
    intro K hK hKU eta jh
    obtain ⟨d, hd, hbound⟩ := hlim K hK hKU eta jh
    refine ⟨d, hd, fun t ht ht0 y hy => ?_⟩
    simpa only [neg_zero] using hbound (-t) (by linarith) (by linarith) y hy
  have bmt : Continuous (fun p : ℝ × X => (-p.1, p.2)) :=
    continuous_fst.neg.prodMk continuous_snd
  have hmap : MapsTo (fun p : ℝ × X => (-p.1, p.2)) (Ici 0 ×ˢ U) (Iic 0 ×ˢ U) := by
    intro p hp
    change -p.1 ≤ 0 ∧ p.2 ∈ U
    exact ⟨neg_nonpos.mpr hp.1, hp.2⟩
  have bxs : ContinuousWithinAt (fun p : ℝ × X => f (-p.1, p.2))
      (Iic 0 ×ˢ U) (-0, x) := by simpa only [neg_zero] using hleft
  simpa only [Function.comp_def, neg_neg] using
    bxs.comp (f := fun p : ℝ × X => (-p.1, p.2)) (x := (0, x))
      bmt.continuousWithinAt hmap
theorem wNd
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {fseq : ℕ → ℝ × E → V} {f : ℝ × E → V} {U : Set E}
    {T : ℝ} (hT : 0 < T) (hU : IsOpen U)
    (sO : ContinuousOn (fun x => f (0, x)) U)
    (ahL : ∀ x ∈ U, Tendsto (fun k => fseq k (0, x)) atTop (𝓝 (f (0, x))))
    (hinterior : ∀ t ∈ Ioo 0 T, ∀ x ∈ U,
      Tendsto (fun k => fseq k (t, x)) atTop (𝓝 (f (t, x))))
    (aYI : ∀ K : Set E, IsCompact K → K ⊆ U → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ioo 0 T, ∀ x ∈ K, ∀ᶠ k in atTop,
        ‖fseq k (t, x) - fseq k (0, x)‖ ≤ L * t)
    {x : E} (hx : x ∈ U) :
    ContinuousWithinAt f (Ici 0 ×ˢ U) (0, x) := by
  apply wNk hU sO ?_ hx
  intro K hK hKU eta jh
  obtain ⟨L, hL, hbound⟩ := aYI K hK hKU
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨min T (eta / (L + 1)), lt_min hT (div_pos jh hL1), ?_⟩
  intro t ht0 htd y hy
  have ht : t ∈ Ioo 0 T := ⟨ht0, htd.trans_le (min_le_left _ _)⟩
  have abE : ‖f (t, y) - f (0, y)‖ ≤ L * t :=
    le_of_tendsto (((hinterior t ht y (hKU hy)).sub (ahL y (hKU hy))).norm)
      (hbound t ht y hy)
  rw [dist_eq_norm]
  calc
    ‖f (t, y) - f (0, y)‖ ≤ L * t := abE
    _ ≤ (L + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    _ < eta := by
      have cQ := htd.trans_le (min_le_right T (eta / (L + 1)))
      nlinarith [(lt_div_iff₀ hL1).mp cQ]
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure cuK
    (g₀ : k5)
    (E : agj g₀) where
  aNY : E.flow.base.lifetime = 1
  complete : ∀ t ∈ Set.Ico 0 E.flow.base.lifetime,
    mC (E.flow.metric t)
  pn8 : ∀ G : anL g₀,
    E.flow.base.lifetime = G.base.lifetime
  pn9 : ∀ G : anL g₀,
    ∀ t ∈ Set.Ico 0 E.flow.base.lifetime ∩ Set.Ico 0 G.base.lifetime,
      E.flow.metric t = G.metric t
  poa : ∀ G : ao0 g₀,
    ∀ t ∈ Set.Ico 0 E.flow.base.lifetime ∩ Set.Ico 0 G.lifetime,
      E.flow.metric t = G.flow.metric t
  clO : ∃ c : ℝ, 0 < c ∧
    ∀ t ∈ Set.Ico 0 E.flow.base.lifetime, ∀ x : cZ,
      c / (1 - t) ≤ (E.flow.connection t).aF x
  canonical : ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ico 0 E.flow.base.lifetime,
      ∀ x : cZ,
        c2u E.atlas E.flow t x epsilon C
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
open Set
def translate
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {J K : Set ℝ}
    (F : bY n M J) (s : ℝ) (hKJ : (fun t : ℝ ↦ t + s) '' K ⊆ J)
    (hK : K.OrdConnected) (hne : K.Nontrivial) : bY n M K where
  metric := fun t ↦ F.metric (t + s)
  connection := fun t ↦ F.connection (t + s)
  interval := hK
  nontrivial := hne
  smooth := by
    apply F.smooth.comp ((contMDiffOn_fst.add contMDiffOn_const).prodMk
      contMDiffOn_snd)
    intro p hp
    exact ⟨hKJ ⟨p.1, hp.1, rfl⟩, hp.2⟩
  equation := by
    intro t ht x u v
    have hmap : Set.MapsTo (fun z : ℝ ↦ z + s) K J := by
      intro z hz
      exact hKJ ⟨z, hz, rfl⟩
    have o9 := F.equation (t + s) (hmap ht) x u v
    have hinner : HasDerivWithinAt (fun z : ℝ ↦ z + s) 1 K t := by
      simpa only [id_eq] using (hasDerivAt_id t).add_const s |>.hasDerivWithinAt
    have hcomp := o9.comp t hinner hmap
    simpa only [Function.comp_def, mul_one] using hcomp
theorem ffB
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {J K : Set ℝ}
    (F : bY n M J) (s : ℝ) (hKJ : (fun t : ℝ ↦ t + s) '' K ⊆ J)
    (hK : K.OrdConnected) (hne : K.Nontrivial) (t : ℝ) :
    (F.translate s hKJ hK hne).metric t = F.metric (t + s) := rfl
end PoincareMT.bY
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T3Space M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
set_option backward.isDefEq.respectTransparency false in
theorem me3
    (g : RiemannianMetric n M) (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Y)
    {f : EuclideanSpace ℝ (Fin n) → M} {S A : Set (EuclideanSpace ℝ (Fin n))}
    {C : ℝ≥0} (hAS : A ⊆ S)
    (hf :
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      LipschitzOnWith C (f ∘ L.symm) (L '' S)) :
    m7 g (f '' A) ≤
      (C : ℝ≥0∞) ^ n * ENNReal.ofReal L.toLinearMap.normDet * volume A := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change LipschitzOnWith C (f ∘ L.symm) (L '' S) at hf
  have hH := (hf.mono (image_mono hAS)).hausdorffMeasure_image_le
    (d := (n : ℝ)) (by positivity)
  have himage : (f ∘ L.symm) '' (L '' A) = f '' A := by
    rw [image_image]
    congr 1
    ext x
    simp only [Function.comp_apply, L.symm_apply_apply]
  have hL := L.toLinearMap.hausdorffMeasure_image A
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hL
  change Measure.hausdorffMeasure (n : ℝ) (L '' A) =
    ENNReal.ofReal L.toLinearMap.normDet * Measure.hausdorffMeasure (n : ℝ) A at hL
  rw [himage, ENNReal.rpow_natCast, hL] at hH
  have atI : aO1 n * Measure.hausdorffMeasure (n : ℝ) A =
      volume A := by
    simpa only [Measure.smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ A)
        (euclideanVolumeCalibration_smul_hausdorff n)
  change aO1 n * Measure.hausdorffMeasure (n : ℝ) (f '' A) ≤ _
  calc
    _ ≤ aO1 n *
        ((C : ℝ≥0∞) ^ n * (ENNReal.ofReal L.toLinearMap.normDet *
          Measure.hausdorffMeasure (n : ℝ) A)) := mul_le_mul_right hH _
    _ = (C : ℝ≥0∞) ^ n * ENNReal.ofReal L.toLinearMap.normDet *
        (aO1 n * Measure.hausdorffMeasure (n : ℝ) A) := by ac_rfl
    _ = _ := by rw [atI]
set_option backward.isDefEq.respectTransparency false in
theorem me4
    (g : RiemannianMetric n M) (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Y)
    {f : EuclideanSpace ℝ (Fin n) → M} {k : M → Y}
    {S A : Set (EuclideanSpace ℝ (Fin n))} {C : ℝ≥0} (hAS : A ⊆ S)
    (hleft : ∀ x ∈ S, k (f x) = L x)
    (hk :
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      LipschitzOnWith C k (f '' S)) :
    ENNReal.ofReal L.toLinearMap.normDet * volume A ≤
      (C : ℝ≥0∞) ^ n * m7 g (f '' A) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change LipschitzOnWith C k (f '' S) at hk
  have hH := (hk.mono (image_mono hAS)).hausdorffMeasure_image_le
    (d := (n : ℝ)) (by positivity)
  have himage : k '' (f '' A) = L '' A := by
    rw [image_image]
    exact image_congr fun x hx ↦ hleft x (hAS hx)
  have hL := L.toLinearMap.hausdorffMeasure_image A
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hL
  change Measure.hausdorffMeasure (n : ℝ) (L '' A) =
    ENNReal.ofReal L.toLinearMap.normDet * Measure.hausdorffMeasure (n : ℝ) A at hL
  rw [himage, ENNReal.rpow_natCast, hL] at hH
  have atI : aO1 n * Measure.hausdorffMeasure (n : ℝ) A =
      volume A := by
    simpa only [Measure.smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ A)
        (euclideanVolumeCalibration_smul_hausdorff n)
  calc
    _ = aO1 n *
        (ENNReal.ofReal L.toLinearMap.normDet * Measure.hausdorffMeasure (n : ℝ) A) := by
      rw [← atI]
      ac_rfl
    _ ≤ aO1 n *
        ((C : ℝ≥0∞) ^ n * Measure.hausdorffMeasure (n : ℝ) (f '' A)) :=
      mul_le_mul_right hH _
    _ = _ := by
      change _ = (C : ℝ≥0∞) ^ n *
        (aO1 n * Measure.hausdorffMeasure (n : ℝ) (f '' A))
      ac_rfl
end PoincareMT.ahq.Measure
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
noncomputable def asc (g : RiemannianMetric n M)
    (f : EuclideanSpace ℝ (Fin n) → M) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin n ↦ axQ g f x
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)))
set_option backward.isDefEq.respectTransparency false in
theorem fpB (g : RiemannianMetric n M)
    (f : EuclideanSpace ℝ (Fin n) → M) (x : EuclideanSpace ℝ (Fin n)) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    asc g f x = LinearMap.normDet
      (U := EuclideanSpace ℝ (Fin n)) (V := TangentSpace (𝓡 n) (f x))
      (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] TangentSpace (𝓡 n) (f x) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  have hsq := D.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [RCLike.ofReal_real_eq_id, id_eq] at hsq
  change Real.sqrt (Matrix.gram ℝ (fun i ↦ D (EuclideanSpace.basisFun (Fin n) ℝ i))).det =
    D.normDet
  rw [← hsq, Real.sqrt_sq D.normDet_nonneg]
theorem d9h (g : RiemannianMetric n M)
    (f : EuclideanSpace ℝ (Fin n) → M) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ asc g f x := Real.sqrt_nonneg _
set_option backward.isDefEq.respectTransparency false in
theorem evZ (g : RiemannianMetric n M)
    {f : EuclideanSpace ℝ (Fin n) → M} {x : EuclideanSpace ℝ (Fin n)}
    (hD : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    0 < asc g f x := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [fpB]
  let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] TangentSpace (𝓡 n) (f x) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  change 0 < D.normDet
  refine lt_of_le_of_ne D.normDet_nonneg ?_
  exact Ne.symm (fun h ↦ LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h
    (LinearMap.ker_eq_bot.mpr hD))
theorem dbU (g : RiemannianMetric n M)
    {f : EuclideanSpace ℝ (Fin n) → M} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) 1 f x) :
    ContinuousAt (asc g f) x := by
  have hB := fVK g hf
  have a7E : ContinuousAt (fun y ↦ (fun i j : Fin n ↦ axQ g f y
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))) x :=
    continuousAt_pi.mpr fun _ ↦ continuousAt_pi.mpr fun _ ↦
      (hB.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact Real.continuous_sqrt.continuousAt.comp
    (continuous_id.matrix_det.continuousAt.comp a7E)
theorem meQ (g : RiemannianMetric n M)
    {f : EuclideanSpace ℝ (Fin n) → M} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) 1 f x)
    (hD : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x))
    {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 x, asc g f x / r ≤ asc g f y ∧
      asc g f y ≤ r * asc g f x := by
  have hJ := evZ g hD
  have hlo : asc g f x / r < asc g f x :=
    (div_lt_self hJ hr).trans_le le_rfl
  have hhi : asc g f x < r * asc g f x := by nlinarith
  have hcont := dbU g hf
  filter_upwards [hcont (eventually_gt_nhds hlo), hcont (eventually_lt_nhds hhi)]
    with y cN2 cN3
  exact ⟨cN2.le, cN3.le⟩
end PoincareMT.ahq.Measure
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option backward.isDefEq.respectTransparency false in
theorem edist_le_mul_riemannianEDist_of_vector_differential
    (g : RiemannianMetric n M) {f : M → E} {U : Set M}
    (hf : ContinuousOn f U) (hfd : ∀ q ∈ U,
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) f q) {C : ℝ≥0}
    (hbound : ∀ q ∈ U, ∀ v : TangentSpace (𝓡 n) q,
      ‖mvfderiv (𝓡 n) f q v‖ ≤ C * g.cV q v)
    {x₀ x y : M} {r : ℝ≥0}
    (hball : ∀ q, g.edist x₀ q < (r : ℝ≥0∞) + r + r → q ∈ U)
    (hx : g.edist x₀ x < r) (hy : g.edist x₀ y < r) :
    edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y := by
  obtain ⟨ℓ, hℓ, heval⟩ := exists_dual_vector'' ℝ (f x - f y)
  rw [RCLike.ofReal_real_eq_id, id_eq] at heval
  have h := j0A g
    (ℓ.continuous.comp_continuousOn hf) (C := C) (fun q hq ↦ ?_) hball hx hy
  · have hdist : edist (ℓ (f x)) (ℓ (f y)) = edist (f x) (f y) := by
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← map_sub, heval,
        abs_of_nonneg (norm_nonneg _)]
    exact hdist ▸ h
  refine ⟨ℓ ∘ f, ℓ.differentiableAt.mdifferentiableAt.comp q (hfd q hq),
    rfl, Filter.Eventually.of_forall (fun _ ↦ le_rfl), ?_⟩
  intro v
  have hchain : mvfderiv (𝓡 n) (ℓ ∘ f) q v = ℓ (mvfderiv (𝓡 n) f q v) := by
    rw [mvfderiv_comp q ℓ.differentiableAt.mdifferentiableAt (hfd q hq)]
    simp only [mvfderiv, mfderiv_eq_fderiv, ℓ.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  rw [hchain, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm _).trans <| calc
    ‖ℓ‖ * ‖mvfderiv (𝓡 n) f q v‖ ≤ 1 * ‖mvfderiv (𝓡 n) f q v‖ :=
      mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
    _ ≤ C * g.cV q v := by simpa only [one_mul] using hbound q hq v
end PoincareMT.ahq.Measure
end
section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
theorem meK {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : volume A = 0) :
    Measure.hausdorffMeasure (n : ℝ) A = 0 := by
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ A)
    (euclideanVolumeCalibration_smul_hausdorff n)
  simp only [Measure.smul_apply, smul_eq_mul, hA] at h
  exact (mul_eq_zero.mp h).resolve_left (edN n).ne'
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
set_option backward.isDefEq.respectTransparency false in
theorem f0e
    (g : RiemannianMetric n M) {f : EuclideanSpace ℝ (Fin n) → M}
    {S A : Set (EuclideanSpace ℝ (Fin n))} {C : ℝ≥0}
    (hAS : A ⊆ S) (hA : volume A = 0)
    (hf :
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      LipschitzOnWith C f S) :
    m7 g (f '' A) = 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change LipschitzOnWith C f S at hf
  have hH := (hf.mono hAS).hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
  rw [meK hA, mul_zero] at hH
  have aag : Measure.hausdorffMeasure (n : ℝ) (f '' A) = 0 := bot_unique hH
  delta m7
  simp only [Measure.smul_apply, aag, smul_zero]
end PoincareMT.ahq.Measure
end
section
set_option maxSynthPendingDepth 7
open scoped Manifold ContDiff Topology
open Filter
namespace PoincareMT
private theorem s5g
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u v : V) :
    ContDiff ℝ ∞ (fun B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ => asL B u v) := by
  have hf : ContDiff ℝ ∞ (fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).contDiff
  have hf' : ContDiff ℝ ∞ (fun B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).contDiff
  unfold asL
  fun_prop
namespace aO
variable {n : ℕ} {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
noncomputable def aeZ (D : aO g) (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x => D.connection (fun _ : EuclideanSpace ℝ (Fin n) => v) x u
theorem sCn
    {ι : Type*} {l : Filter ι}
    {aa1 : ι → RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (x u v : EuclideanSpace ℝ (Fin n))
    (hzero : Tendsto (fun i => (aa1 i).jd x) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd x) l
      (𝓝 (fderiv ℝ g.jd x)))
    (htwo : Tendsto (fun i => fderiv ℝ (fderiv ℝ (aa1 i).jd) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x))) :
    Tendsto (fun i => fderiv ℝ ((aiq i).aeZ u v) x) l
      (𝓝 (fderiv ℝ (D.aeZ u v) x)) := by
  let V := EuclideanSpace ℝ (Fin n)
  let G := V →L[ℝ] V →L[ℝ] ℝ
  let B := V →L[ℝ] G
  let Φ : G × B → V := fun q => q.1.inverse (asL q.2 u v)
  have hΦ (g₀ : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) :
      ContDiffAt ℝ ∞ Φ (g₀.jd x, fderiv ℝ g₀.jd x) := by
    have hi : (g₀.jd x).IsInvertible := by
      convert! g₀.akx x
    let e := ContinuousLinearEquiv.ofBijective (g₀.jd x)
      (LinearMap.ker_eq_bot.mpr hi.injective) (LinearMap.range_eq_top.mpr hi.surjective)
    have hI0 := (contDiffAt_map_inverse e).comp
        (g₀.jd x, fderiv ℝ g₀.jd x)
        (contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst
          (g₀.jd x, fderiv ℝ g₀.jd x))
    have hI : ContDiffAt ℝ ∞ (fun q : G × B => q.1.inverse)
        (g₀.jd x, fderiv ℝ g₀.jd x) := by
      change ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse ∘ Prod.fst)
        (g₀.jd x, fderiv ℝ g₀.jd x)
      exact hI0
    have hK : ContDiffAt ℝ ∞ (fun q : G × B => asL q.2 u v)
        (g₀.jd x, fderiv ℝ g₀.jd x) :=
      (s5g u v).contDiffAt.comp _ contDiffAt_snd
    exact hI.clm_apply hK
  have hchain (g₀ : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
      (D₀ : aO g₀) :
      fderiv ℝ (D₀.aeZ u v) x =
        (fderiv ℝ Φ (g₀.jd x, fderiv ℝ g₀.jd x)).comp
          ((fderiv ℝ g₀.jd x).prod
            (fderiv ℝ (fderiv ℝ g₀.jd) x)) := by
    have hG := g₀.afL x
    have hB := hG.fderiv_right (m := ∞) (by simp)
    have hc := ((hΦ g₀).differentiableAt (by simp)).hasFDerivAt.comp x
      (((hG.differentiableAt (by simp)).hasFDerivAt).prodMk
        ((hB.differentiableAt (by simp)).hasFDerivAt))
    have heq : D₀.aeZ u v =
        Φ ∘ (fun y => (g₀.jd y, fderiv ℝ g₀.jd y)) := by
      funext y
      exact D₀.bbL y u v
    rw [heq]
    exact hc.fderiv
  simp_rw [hchain]
  have hdΦ := ((hΦ g).continuousAt_fderiv (by simp)).tendsto.comp
    (hzero.prodMk_nhds hone)
  have hp : Continuous (fun q : B × (V →L[ℝ] B) => q.1.prod q.2) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous
  have hd := hp.continuousAt.tendsto.comp (hone.prodMk_nhds htwo)
  exact (continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp
    (hdΦ.prodMk_nhds hd)
end aO
end PoincareMT
end
section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
namespace PoincareMT
variable {n : ℕ}
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable def eJG
    (B : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :
    E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ :=
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).toContinuousLinearMap
  (2⁻¹ : ℝ) • (B + (flipL.comp B).flip - flipL.comp B.flip)
private theorem kPX
    (B : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) (u v : E n) :
    eJG B u v = asL B u v := by
  ext w
  rfl
private theorem kPY :
    ContDiff ℝ ∞ (eJG (n := n)) := by
  unfold eJG
  have hf : ContDiff ℝ ∞ (fun B : E n →L[ℝ] E n →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).toContinuousLinearMap.contDiff
  have hf' : ContDiff ℝ ∞
      (fun B : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n →L[ℝ] ℝ)).toContinuousLinearMap.contDiff
  fun_prop
namespace RiemannianMetric
variable (g : RiemannianMetric n (E n))
private noncomputable def bgU (x : E n) : E n →L[ℝ] E n →L[ℝ] E n :=
  (ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℝ) (E n)
    (g.jd x).inverse).comp
      (eJG (fderiv ℝ g.jd x))
private theorem kPZ (x u v : E n) :
    bgU g x u v = (g.jd x).inverse
      (asL (fderiv ℝ g.jd x) u v) := by
  simp only [bgU, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, kPX]
private theorem s5J (x : E n) :
    ContDiffAt ℝ ∞ (bgU g) x := by
  have hG := g.afL x
  have hginv : (g.jd x).IsInvertible := by
    convert! g.akx x
  have hi : ContDiffAt ℝ ∞ (fun y => (g.jd y).inverse) x :=
    hginv.contDiffAt_map_inverse.comp x hG
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g.jd) x :=
    hG.fderiv_right (by simp)
  have hk := kPY.contDiffAt.comp x hd
  unfold bgU
  fun_prop
private theorem kP3 (x a b c : E n) :
    fderiv ℝ (fun y => g.inner y a b) x c =
      fderiv ℝ g.jd x c a b := by
  have hG := ((g.afL x).differentiableAt (by simp)).hasFDerivAt
  have h := (hG.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  have hh := congrArg (fun L => L c) h.fderiv
  simp at hh
  convert! hh using 1
private theorem goP (x a b c : E n) :
    fderiv ℝ g.jd x c a b =
      fderiv ℝ g.jd x c b a := by
  rw [← kP3, ← kP3]
  congr 2
  ext y
  exact g.symm y a b
private theorem eJH (x u v w : E n) :
    g.inner x (bgU g x u v) w =
      (2⁻¹ : ℝ) * (fderiv ℝ g.jd x u v w +
        fderiv ℝ g.jd x v w u -
        fderiv ℝ g.jd x w u v) := by
  rw [kPZ]
  have hginv : (g.jd x).IsInvertible := by
    convert! g.akx x
  have hi := hginv.self_apply_inverse
    (asL (fderiv ℝ g.jd x) u v)
  have h := congrArg (fun L => L w) hi
  simp only [asL, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul] at h
  convert! h using 1
private theorem kP1 (x u v : E n) :
    bgU g x u v = bgU g x v u := by
  have hginv : (g.jd x).IsInvertible := by
    convert! g.akx x
  apply hginv.injective
  ext w
  change g.inner x (bgU g x u v) w = g.inner x (bgU g x v u) w
  rw [eJH, eJH]
  rw [goP g x v w u,
    goP g x w u v,
    goP g x u v w]
  ring
private theorem kP2 (x u v w : E n) :
    g.inner x (bgU g x u v) w + g.inner x v (bgU g x u w) =
      fderiv ℝ g.jd x u v w := by
  rw [g.symm x v, eJH, eJH]
  rw [goP g x w v u,
    goP g x v u w,
    goP g x u w v]
  ring
private theorem kP4 {Y : (x : E n) → TangentSpace (𝓡 n) x}
    {x : E n}
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x) :
    DifferentiableAt ℝ Y x := by
  rw [mdifferentiableAt_totalSpace] at hY
  apply mdifferentiableAt_iff_differentiableAt.mp
  simpa using hY.2
private theorem jkJ (x v : E n) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y : E n => TotalSpace.mk' (E n) y (E := TangentSpace (𝓡 n)) v) x := by
  rw [mdifferentiableAt_totalSpace]
  exact ⟨mdifferentiableAt_id, by simpa using
    (mdifferentiableAt_const       (I := 𝓡 n) (I' := 𝓡 n) (c := v) (x := x))⟩
private noncomputable def aeZ :
    CovariantDerivative (𝓡 n) (E n) (TangentSpace (𝓡 n) : E n → Type _) where
  toFun Y x := fderiv ℝ Y x + (bgU g x).flip (Y x)
  isCovariantDerivativeOnUniv := {
    add := by
      intro Y Z x hY hZ hx
      have hY' := kP4 hY
      have hZ' := kP4 hZ
      change fderiv ℝ (Y + Z) x + (bgU g x).flip (Y x + Z x) =
        (fderiv ℝ Y x + (bgU g x).flip (Y x)) +
        (fderiv ℝ Z x + (bgU g x).flip (Z x))
      simp only [fderiv_add hY' hZ', map_add]
      abel
    leibniz := by
      intro Y f x hY hf hx
      have hY' := kP4 hY
      have hf' := mdifferentiableAt_iff_differentiableAt.mp hf
      let S : E n → E n := Y
      simp only [mvfderiv, mfderiv_eq_fderiv]
      change fderiv ℝ (f • S) x + (bgU g x).flip (f x • S x) =
        f x • (fderiv ℝ S x + (bgU g x).flip (S x)) +
          (fderiv ℝ f x).smulRight (S x)
      rw [fderiv_smul hf' hY', map_smul, smul_add]
      abel }
private theorem jkK (x u v : E n) :
    aeZ g (fun _ : E n => v) x u = bgU g x u v := by
  simp [aeZ]
  rfl
private theorem s5K : (aeZ g).torsion = 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h := (aeZ g).torsion_apply
    (jkJ x u) (jkJ x v)
  change (aeZ g).torsion x u v = 0
  rw [h, jkK, jkK, kP1 g x u v]
  simp only [sub_self, mlieBracket, mlieBracketWithin_eq_lieBracketWithin,
    lieBracketWithin, fderivWithin_univ, fderiv_const_apply]
  simp +instances
private theorem s5L :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : E n → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (aeZ g).IsMetricCompatible := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : E n → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold CovariantDerivative.IsMetricCompatible
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro u
  have h := (aeZ g).derivMetricTensor_apply (X := fun _ => u) x
    (jkJ x v) (jkJ x w)
  change (aeZ g).derivMetricTensor x v w u = 0
  rw [h]
  change (mvfderiv (𝓡 n) (fun y => g.inner y v w) x) u -
    g.inner x (aeZ g (fun _ => v) x u) w -
    g.inner x v (aeZ g (fun _ => w) x u) = 0
  rw [jkK, jkK]
  simp only [mvfderiv, mfderiv_eq_fderiv]
  simp +instances only [NormedSpace.fromTangentSpace, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  change fderiv ℝ (fun y => g.inner y v w) x u -
    g.inner x (bgU g x u v) w - g.inner x v (bgU g x u w) = 0
  rw [kP3]
  linarith [kP2 g x u v w]
private theorem s5M :
    CovariantDerivative.ContMDiffCovariantDerivative (aeZ g) ∞ := by
  constructor
  constructor
  intro Y hY
  have hY' : ContDiff ℝ ∞ Y := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have h := (Bundle.contMDiffAt_totalSpace.mp ((contMDiffOn_univ.mp hY) x)).2
    apply contMDiffAt_iff_contDiffAt.mp
    simpa using h
  apply contMDiffOn_univ.mpr
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ Y) x := hY'.contDiffAt.fderiv_right (by simp)
  have hc := s5J g x
  have hf : ContDiff ℝ ∞
      (fun B : E n →L[ℝ] E n →L[ℝ] E n => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n)).toContinuousLinearMap.contDiff
  have hh := hd.add ((hf.contDiffAt.comp x hc).clm_apply hY'.contDiffAt)
  convert! contMDiffAt_iff_contDiffAt.mpr hh using 1
  funext y
  apply ContinuousLinearMap.ext
  intro u
  simp [ContinuousLinearMap.inCoordinates, aeZ,
    ContinuousLinearMap.one_def]
  rfl
noncomputable def a6k
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) : aO g where
  connection := aeZ g
  smooth := s5M g
  aTg := s5K g
  a7t := s5L g
end RiemannianMetric
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g h : RiemannianMetric n M}
private theorem s5t
    (D : aO g) (D' : aO h)
    {Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hY : MDifferentiableAt (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (T% Y) x)
    (hgh : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 n) y,
      g.inner y a b = h.inner y a b)
    (v w : TangentSpace (𝓡 n) x) :
    g.inner x (D.connection Y x v) w =
      g.inner x (D'.connection Y x v) w := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hX := FiberBundle.mdifferentiableAt_extend
    (𝓡 n) (EuclideanSpace ℝ (Fin n)) v
  have hZ := FiberBundle.mdifferentiableAt_extend
    (𝓡 n) (EuclideanSpace ℝ (Fin n)) w
  have h₁ := D.djU hX hY hZ
  have h₂ := D'.djU hX hY hZ
  have hinner (a b : TangentSpace (𝓡 n) x) :
      g.inner x a b = h.inner x a b := (hgh.self_of_nhds) a b
  have hscalar (A B : (y : M) → TangentSpace (𝓡 n) y) :
      (fun y ↦ g.inner y (A y) (B y)) =ᶠ[𝓝 x]
        (fun y ↦ h.inner y (A y) (B y)) := by
    filter_upwards [hgh] with y hy
    exact hy (A y) (B y)
  let V := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
  let W := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w
  have hd₁ := Filter.EventuallyEq.mfderiv_eq
    (𝕜 := ℝ) (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (hscalar Y W)
  have hd₂ := Filter.EventuallyEq.mfderiv_eq
    (𝕜 := ℝ) (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (hscalar W V)
  have hd₃ := Filter.EventuallyEq.mfderiv_eq
    (𝕜 := ℝ) (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (hscalar V Y)
  dsimp [V, W] at hd₁ hd₂ hd₃
  have hda := congrArg (fun L ↦ L v) hd₁
  have hdb := congrArg (fun L ↦ L (Y x)) hd₂
  have hdc := congrArg (fun L ↦ L w) hd₃
  change ((mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y)
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w y)) x) v =
    (mvfderiv (𝓡 n) (fun y ↦ h.inner y (Y y)
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w y)) x) v) at hda
  change ((mvfderiv (𝓡 n) (fun y ↦ g.inner y
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w y)
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v y)) x) (Y x) =
    (mvfderiv (𝓡 n) (fun y ↦ h.inner y
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w y)
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v y)) x) (Y x)) at hdb
  change ((mvfderiv (𝓡 n) (fun y ↦ g.inner y
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v y) (Y y)) x) w =
    (mvfderiv (𝓡 n) (fun y ↦ h.inner y
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v y) (Y y)) x) w) at hdc
  simp only [aiR, FiberBundle.extend_apply_self] at h₁ h₂
  simp_rw [← hinner] at h₂
  rw [← hda, ← hdb, ← hdc] at h₂
  linarith [h₁, h₂]
theorem kPV
    (D : aO g) (D' : aO h)
    {Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hY : MDifferentiableAt (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (T% Y) x)
    (hgh : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 n) y,
      g.inner y a b = h.inner y a b)
    (v : TangentSpace (𝓡 n) x) :
    D.connection Y x v = D'.connection Y x v := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  exact D.s5t D' hY hgh v w
theorem n1U
    (D : aO g) (D' : aO h)
    {X Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) x)
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y) x)
    (hgh : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 n) y,
      g.inner y a b = h.inner y a b)
    (v : TangentSpace (𝓡 n) x) :
    D.connection (D.aiR X Y) x v =
      D'.connection (D'.aiR X Y) x v := by
  have hD := D.aPr hX hY
  have hD' := D'.aPr hX hY
  have heq : D.aiR X Y =ᶠ[𝓝 x]
      D'.aiR X Y := by
    filter_upwards [hgh.eventually_nhds, bHI hY]
      with y hgy hy
    exact D.kPV D' hy hgy (X y)
  have hconn := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hD.mdifferentiableAt (by simp)) (hD'.mdifferentiableAt (by simp)) (by simp) heq
  exact (congrArg (fun L ↦ L v) hconn).trans
    (D.kPV D' (hD'.mdifferentiableAt (by simp)) hgh v)
theorem s5u
    (D : aO g) (D' : aO h)
    {X Y Z : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) x)
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Z) x)
    (hgh : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 n) y,
      g.inner y a b = h.inner y a b) :
    D.abO X Y Z x = D'.abO X Y Z x := by
  change D.connection (D.aiR Y Z) x (X x) -
      D.connection (D.aiR X Z) x (Y x) -
      D.connection Z x (VectorField.mlieBracket (𝓡 n) X Y x) = _
  rw [D.n1U D' hY hZ hgh,
    D.n1U D' hX hZ hgh,
    D.kPV D' (hZ.mdifferentiableAt (by simp)) hgh]
  rfl
theorem s5v
    (D : aO g) (D' : aO h) {x : M}
    (hgh : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 n) y,
      g.inner y a b = h.inner y a b)
    (u v w : TangentSpace (𝓡 n) x) :
    D.curvature x u v w = D'.curvature x u v w :=
  D.s5u D'
    (FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) u)
    (FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v)
    (FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) w) hgh
theorem s5w
    (D : aO g) (D' : aO h) {x : M}
    (hgh : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace (𝓡 n) y,
      g.inner y a b = h.inner y a b)
    (u v w z : TangentSpace (𝓡 n) x) :
    D.jW x u v w z = D'.jW x u v w z := by
  unfold jW
  rw [D.s5v D' hgh]
  exact hgh.self_of_nhds _ _
end PoincareMT.aO
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Topology
open Filter
namespace PoincareMT.RiemannianMetric
variable {n : ℕ}
theorem eJF
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    (x a b : EuclideanSpace ℝ (Fin n)) (r : ℕ)
    (v : Fin r → EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ r (fun y => g.inner y a b) x v =
      (iteratedFDeriv ℝ r g.jd x v) a b := by
  let E := EuclideanSpace ℝ (Fin n)
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)
  have hr : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
    change (↑(r : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have h := ev.iteratedFDeriv_comp_left (g.afL x) hr
  have hh := congrArg (fun A => A v) h
  change iteratedFDeriv ℝ r (fun y => g.inner y a b) x v =
    (iteratedFDeriv ℝ r g.jd x v) a b at hh
  exact hh
theorem em9
    {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    (x : EuclideanSpace ℝ (Fin n))
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aa1 i).jd x) l
      (𝓝 (g.jd x)) ∧
    Tendsto (fun i => fderiv ℝ (aa1 i).jd x) l
      (𝓝 (fderiv ℝ g.jd x)) ∧
    Tendsto (fun i => fderiv ℝ (fderiv ℝ (aa1 i).jd) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x)) := by
  have hev (r : ℕ) (hr : r ≤ 2) (a c : ι)
      (v : Fin r → EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun i => (iteratedFDeriv ℝ r (aa1 i).jd x v)
        (b a) (b c)) l
        (𝓝 ((iteratedFDeriv ℝ r g.jd x v) (b a) (b c))) := by
    have hh := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin r => EuclideanSpace ℝ (Fin n)) ℝ v).continuous.continuousAt.tendsto.comp
        (h r hr a c)
    simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
      eJF] using hh
  refine ⟨?_, ?_, ?_⟩
  · apply Poincare.Analysis.ceV b
    intro a
    apply Poincare.Analysis.ceV b
    intro c
    simpa using hev 0 (by omega) a c (fun i => Fin.elim0 i)
  · apply Poincare.Analysis.ceV b
    intro u
    apply Poincare.Analysis.ceV b
    intro a
    apply Poincare.Analysis.ceV b
    intro c
    simpa using hev 1 (by omega) a c (fun _ => b u)
  · apply Poincare.Analysis.ceV b
    intro u
    apply Poincare.Analysis.ceV b
    intro v
    apply Poincare.Analysis.ceV b
    intro a
    apply Poincare.Analysis.ceV b
    intro c
    simpa [iteratedFDeriv_two_apply] using
      hev 2 (by omega) a c (fun j => if j = 0 then b u else b v)
end PoincareMT.RiemannianMetric
end
section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
noncomputable def ajp
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v : E) : E :=
  (B x).inverse (asL (fderiv ℝ B x) u v)
noncomputable def aMY
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E × E) : E × E :=
  (z.2, -ajp B z.1 z.2 z.2)
theorem eog
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E × E}
    (hB : ContDiffAt ℝ ∞ B z.1) (hinv : (B z.1).IsInvertible) :
    ContDiffAt ℝ ∞ (aMY B) z := by
  have hD : ContDiffAt ℝ ∞ (fun p : E × E => fderiv ℝ B p.1) z :=
    (hB.fderiv_right (by simp)).comp z contDiffAt_fst
  have yQ : ContDiffAt ℝ ∞
      (fun L : E →L[ℝ] E →L[ℝ] ℝ => L.inverse) (B z.1) :=
    hinv.contDiffAt_map_inverse
  have hi : ContDiffAt ℝ ∞ (fun p : E × E => (B p.1).inverse) z := by
    convert! yQ.comp z (hB.comp z contDiffAt_fst) using 1
  have aCw : ContDiff ℝ ∞ (fun L : E →L[ℝ] E →L[ℝ] ℝ => L.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  have gn0 : ContDiff ℝ ∞
      (fun L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => L.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).contDiff
  have hK : ContDiffAt ℝ ∞
      (fun p : E × E => asL (fderiv ℝ B p.1) p.2 p.2) z := by
    unfold asL
    exact (((hD.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).add
      ((aCw.contDiffAt.comp z (hD.clm_apply contDiffAt_snd)).clm_apply
        contDiffAt_snd) |>.sub
      ((aCw.contDiffAt.comp z
        ((gn0.contDiffAt.comp z hD).clm_apply contDiffAt_snd)).clm_apply
          contDiffAt_snd)).const_smul _
  exact contDiffAt_snd.prodMk (hi.clm_apply hK).neg
omit [CompleteSpace E] in
theorem gn1
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {q w : ℝ → E} {t : ℝ}
    (hB : DifferentiableAt ℝ B (q t)) (hinv : (B (q t)).IsInvertible)
    (hsymm : ∀ u v, B (q t) u v = B (q t) v u)
    (hq : HasDerivAt q (w t) t)
    (hw : HasDerivAt w (-ajp B (q t) (w t) (w t)) t) :
    HasDerivAt (fun s => B (q s) (w s) (w s)) 0 t := by
  have hE := ((hB.hasFDerivAt.comp_hasDerivAt t hq).clm_apply hw).clm_apply hw
  have hG : B (q t) (ajp B (q t) (w t) (w t)) (w t) =
      (2⁻¹ : ℝ) * (fderiv ℝ B (q t) (w t)) (w t) (w t) := by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L (w t))
      (hinv.self_apply_inverse (asL (fderiv ℝ B (q t)) (w t) (w t)))
    simpa [ajp, asL] using h
  convert! hE using 1
  simp only [Function.comp_apply, add_apply, map_neg, neg_apply]
  rw [hsymm (w t) (ajp B (q t) (w t) (w t)), hG]
  ring
theorem sXp
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hinv : ∀ x ∈ U, (B x).IsInvertible)
    {x : E} (hx : x ∈ U) (v : E) :
    ∃ q w : ℝ → E, ∃ δ : ℝ, 0 < δ ∧ q 0 = x ∧ w 0 = v ∧
      ∀ t ∈ Ioo (-δ) δ, q t ∈ U ∧ HasDerivAt q (w t) t ∧
        HasDerivAt w (-ajp B (q t) (w t) (w t)) t := by
  have hV := eog
    ((hB x hx).contDiffAt (hU.mem_nhds hx)) (hinv x hx) (z := (x, v))
  have hV1 : ContDiffAt ℝ 1 (aMY B) (x, v) := hV.of_le (by simp)
  obtain ⟨a, ha, ε, hε, hderiv⟩ :=
    hV1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hd0 := hderiv 0 (by simpa using (show -ε < (0 : ℝ) ∧ 0 < ε by constructor <;> linarith))
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), (a t).1 ∈ U :=
    hd0.continuousAt.fst.preimage_mem_nhds
      (by simpa [ha] using hU.mem_nhds hx)
  obtain ⟨δ, hδ, bxD⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hmem.and (Ioo_mem_nhds (show -ε < (0 : ℝ) by linarith) hε))
  refine ⟨fun t => (a t).1, fun t => (a t).2, δ, hδ, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst ha
  · exact congrArg Prod.snd ha
  · intro t ht
    have bxE : t ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht
    obtain ⟨htU, htε⟩ := bxD bxE
    have hd := hderiv t (by simpa using htε)
    exact ⟨htU, hd.fst, hd.snd⟩
theorem sXq
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hinv : ∀ x ∈ U, (B x).IsInvertible)
    (hsymm : ∀ x ∈ U, ∀ u v, B x u v = B x v u)
    {x : E} (hx : x ∈ U) (v : E) :
    ∃ q w : ℝ → E, ∃ δ : ℝ, 0 < δ ∧ q 0 = x ∧ w 0 = v ∧
      ∀ t ∈ Ioo (-δ) δ, q t ∈ U ∧ HasDerivAt q (w t) t ∧
        HasDerivAt w (-ajp B (q t) (w t) (w t)) t ∧
        B (q t) (w t) (w t) = B x v v := by
  obtain ⟨q, w, δ, hδ, hq0, hw0, hqw⟩ := sXp hU hB hinv hx v
  have zQ : ∀ t ∈ Ioo (-δ) δ,
      HasDerivAt (fun s => B (q s) (w s) (w s)) 0 t := by
    intro t ht
    obtain ⟨htU, hq, hw⟩ := hqw t ht
    exact gn1
      (((hB (q t) htU).contDiffAt (hU.mem_nhds htU)).differentiableAt
        (by simp)) (hinv (q t) htU) (hsymm (q t) htU) hq hw
  refine ⟨q, w, δ, hδ, hq0, hw0, fun t ht => ?_⟩
  refine ⟨(hqw t ht).1, (hqw t ht).2.1, (hqw t ht).2.2, ?_⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-δ) δ).isPreconnected
    (fun s hs => (zQ s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (zQ s hs).deriv) ht
    (show (0 : ℝ) ∈ Ioo (-δ) δ by constructor <;> linarith)
  simpa only [hq0, hw0] using hconst
end PoincareMT
namespace PoincareMT.RiemannianMetric
open scoped Manifold
theorem sXr
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) (v : EuclideanSpace ℝ (Fin n)) :
    let c := extChartAt (𝓡 n) p
    let B := g.c7 c.symm
    ∃ q w : ℝ → EuclideanSpace ℝ (Fin n), ∃ δ : ℝ,
      0 < δ ∧ q 0 = c p ∧ w 0 = v ∧
      ∀ t ∈ Ioo (-δ) δ, q t ∈ c.target ∧ HasDerivAt q (w t) t ∧
        HasDerivAt w (-ajp B (q t) (w t) (w t)) t ∧
        B (q t) (w t) (w t) = B (c p) v v := by
  exact sXq (isOpen_extChartAt_target (I := 𝓡 n) p)
    (g.apf p) (fun x hx => g.aDh p hx)
    (fun x _ u w => g.symm _ _ _) (mem_extChartAt_target p) v
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
theorem fDX (x : EuclideanSpace ℝ (Fin n))
    {a b : ℝ} (ha : 0 < a)
    (hell : ∀ v : EuclideanSpace ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
        g.jd x v v ≤ b * ‖v‖ ^ 2) :
    Real.sqrt (a ^ n) ≤ g.zR id x ∧
      g.zR id x ≤ Real.sqrt (b ^ n) := by
  classical
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B := (g.jd x).toBilinForm
  let G := LinearMap.BilinForm.toMatrix e B
  have hG : G.IsHermitian := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, G, LinearMap.BilinForm.toMatrix_apply,
      star_trivial]
    exact g.symm x (e j) (e i)
  have azW (v : EuclideanSpace ℝ (Fin n)) : ⇑(e.repr v) = WithLp.ofLp v := by
    funext i
    simp [e, OrthonormalBasis.coe_toBasis_repr_apply]
  have zF (u v : EuclideanSpace ℝ (Fin n)) :
      g.jd x u v =
        (WithLp.ofLp u) ⬝ᵥ G *ᵥ (WithLp.ofLp v) := by
    simpa only [azW, B, G] using!
      LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec e B u v
  have bxu (i : Fin n) :
      hG.eigenvalues i = g.jd x
        (hG.eigenvectorBasis i) (hG.eigenvectorBasis i) := by
    rw [hG.eigenvalues_eq, zF]
    simp
  have kOY (i : Fin n) :
      a ≤ hG.eigenvalues i ∧ hG.eigenvalues i ≤ b := by
    simpa [← bxu, hG.eigenvectorBasis.orthonormal.1 i] using
      hell (hG.eigenvectorBasis i)
  have s0j : a ^ n ≤ G.det := by
    rw [hG.det_eq_prod_eigenvalues]
    have h := Finset.prod_le_prod (s := Finset.univ)
      (f := fun _ : Fin n => a) (g := hG.eigenvalues)
      (fun _ _ => ha.le) (fun i _ => (kOY i).1)
    simpa using h
  have s0k : G.det ≤ b ^ n := by
    rw [hG.det_eq_prod_eigenvalues]
    have h := Finset.prod_le_prod (s := Finset.univ)
      (f := hG.eigenvalues) (g := fun _ : Fin n => b)
      (fun i _ => ha.le.trans (kOY i).1)
      (fun i _ => (kOY i).2)
    simpa using h
  have hdensity : g.zR id x = Real.sqrt G.det := by
    unfold zR
    apply congrArg Real.sqrt
    apply congrArg Matrix.det
    ext i j
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, Matrix.of_apply,
      G, LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hdensity]
  exact ⟨Real.sqrt_le_sqrt s0j, Real.sqrt_le_sqrt s0k⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
theorem kOR
    (afr : ∀ x w, g.jd x x w = inner ℝ x w)
    (v w : EuclideanSpace ℝ (Fin n)) :
    g.jd 0 v w = inner ℝ v w := by
  have hc : ContinuousAt (fun t : ℝ => g.jd (t • v) v w) 0 := by
    apply ContinuousAt.clm_apply _ continuousAt_const
    apply ContinuousAt.clm_apply _ continuousAt_const
    exact (g.afL 0).continuousAt.comp_of_eq
      (show ContinuousAt (fun t : ℝ => t • v) 0 by fun_prop) (zero_smul ℝ v)
  have ht : Tendsto (fun t : ℝ => g.jd (t • v) v w)
      (𝓝[>] (0 : ℝ)) (𝓝 (g.jd 0 v w)) := by
    simpa using hc.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hh := afr (t • v) w
  simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left] at hh
  exact ((mul_left_cancel₀ (ne_of_gt ht)) hh).symm
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped ContDiff BigOperators
namespace PoincareMT.atf
variable {n : ℕ}
theorem fFz
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ i j : Fin n,
      |B (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)| ≤ M) :
    ‖B‖ ≤ (n : ℝ) ^ 2 * M := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hexp (u v : EuclideanSpace ℝ (Fin n)) :
      B u v = ∑ j, ∑ i, (v j * u i) * B (b i) (b j) := by
    have hu : ∑ i, u i • b i = u := by
      simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr u
    have hv : ∑ j, v j • b j = v := by
      simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v
    calc
      _ = B (∑ i, u i • b i) (∑ j, v j • b j) := by rw [hu, hv]
      _ = _ := by
        simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs, hexp]
  calc
    _ ≤ ∑ j, ∑ i, |(v j * u i) * B (b i) (b j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j : Fin n, ∑ _i : Fin n, (‖u‖ * ‖v‖) * M := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      have hui : |u i| ≤ ‖u‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
      have hvj : |v j| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
      rw [abs_mul, abs_mul]
      have hprod := mul_le_mul
        (mul_le_mul hvj hui (abs_nonneg _) (norm_nonneg _))
        (hB i j) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hprod
    _ = ((n : ℝ) ^ 2 * M) * ‖u‖ * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
theorem n1z
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (i j : Fin n) :
    |B (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)| ≤ ‖B‖ := by
  simpa only [Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one] using
    B.le_opNorm₂ (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
theorem kPK
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : DifferentiableAt ℝ A x)
    (w u v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => A y u v) x w = fderiv ℝ A x w u v := by
  have h := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
    (hasFDerivAt_const v x)
  simpa using congrArg (fun L => L w) h.fderiv
theorem s4i
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : DifferentiableAt ℝ A x) (i j : Fin n) :
    ‖fderiv ℝ (fun y => A y (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)) x‖ ≤ ‖fderiv ℝ A x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  rw [kPK hA, Real.norm_eq_abs]
  exact (n1z (fderiv ℝ A x w) i j).trans
    ((fderiv ℝ A x).le_opNorm w)
theorem s4w
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : DifferentiableAt ℝ A x) (hy : DifferentiableAt ℝ A y)
    {M : ℝ} (hM : 0 ≤ M)
    (hentry : ∀ i j : Fin n,
      ‖fderiv ℝ (fun z => A z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) x -
        fderiv ℝ (fun z => A z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) y‖ ≤ M) :
    ‖fderiv ℝ A x - fderiv ℝ A y‖ ≤ (n : ℝ) ^ 2 * M := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let B := fderiv ℝ A x - fderiv ℝ A y
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hb (i j : Fin n) : |B w (b i) (b j)| ≤ M * ‖w‖ := by
    have heq : B w (b i) (b j) =
        (fderiv ℝ (fun z => A z (b i) (b j)) x -
          fderiv ℝ (fun z => A z (b i) (b j)) y) w := by
      simp only [B, sub_apply, kPK hx, kPK hy]
    rw [heq, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (fun z => A z (b i) (b j)) x -
      fderiv ℝ (fun z => A z (b i) (b j)) y).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hentry i j) (norm_nonneg w))
  have hbound := fFz (B w)
    (mul_nonneg hM (norm_nonneg w)) hb
  simpa only [B, mul_assoc] using hbound
theorem s4x
    {A : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {R H : ℝ} (hA : ContDiffOn ℝ ∞ A (Metric.ball 0 R)) (hH : 0 ≤ H)
    (hentry : ∀ i j : Fin n, ∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R,
      ‖fderiv ℝ (fun z => A z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) x -
        fderiv ℝ (fun z => A z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R) (hy : y ∈ Metric.ball 0 R) :
    ‖fderiv ℝ A x - fderiv ℝ A y‖ ≤ (n : ℝ) ^ 2 * H * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  have hbound := s4w
    ((hA.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    ((hA.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
    (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _)) (fun i j => hentry i j x hx y hy)
  simpa only [mul_assoc] using hbound
end PoincareMT.atf
namespace PoincareMT.RiemannianMetric
variable {n : ℕ}
theorem s4j
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) {R H : ℝ} (hH : 0 ≤ H)
    (hentry : ∀ i j : Fin n, ∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R,
      ‖fderiv ℝ (fun z => g.jd z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) x -
        fderiv ℝ (fun z => g.jd z (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R) (hy : y ∈ Metric.ball 0 R) :
    ‖fderiv ℝ g.jd x - fderiv ℝ g.jd y‖ ≤
      (n : ℝ) ^ 2 * H * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  exact atf.s4x
    (contDiff_iff_contDiffAt.mpr g.afL).contDiffOn hH hentry hx hy
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
def cO3 (D : aO g)
    (V Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (g.jd x).inverse
    ((g.jd x (Z x)).comp (D.connection V x))
theorem n0m (D : aO g)
    (V Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x w : EuclideanSpace ℝ (Fin n)) :
    g.inner x (D.cO3 V Z x) w = g.inner x (D.connection V x w) (Z x) := by
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L w)
    ((g.akx x).self_apply_inverse
      ((g.inner x (Z x)).comp (D.connection V x)))
  change g.inner x (D.cO3 V Z x) w = g.inner x (Z x) (D.connection V x w) at h
  exact h.trans (g.symm x _ _)
theorem kPj (D : aO g)
    {V Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ContDiff ℝ ∞ V) (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (D.cO3 V Z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hG := g.afL x
  have hginv : (g.jd x).IsInvertible := g.akx x
  have hinv := (hginv.contDiffAt_map_inverse (n := ∞)).comp x hG
  apply hinv.clm_apply
  apply contMDiffAt_iff_contDiffAt.mp
  apply PoincareMT.bkb
  intro v
  have hconst : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      ∞ (fun y => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        (E := TangentSpace (𝓡 n)) v) x :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hVs : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      ∞ (fun y => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        (E := TangentSpace (𝓡 n)) (V y)) x :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr hV.contDiffAt
  have hN := D.aPr hconst hVs
  have hNv := contMDiffAt_vectorSpace_iff_contDiffAt.mp hN
  exact ((hG.clm_apply hZ.contDiffAt).clm_apply hNv).contMDiffAt
theorem s1I (D : aO g)
    (V Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hZ : Z x = 0) : D.cO3 V Z x = 0 := by
  simp [cO3, hZ]
theorem n0n (D : aO g)
    (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hZ : HasCompactSupport Z) : HasCompactSupport (D.cO3 V Z) := by
  apply HasCompactSupport.of_support_subset_isCompact hZ
  intro x hx
  by_contra hn
  exact hx (D.s1I V Z (image_eq_zero_of_notMem_tsupport hn))
theorem s1J (D : aO g)
    {V Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : ContDiff ℝ ∞ V) (hZ : ContDiff ℝ ∞ Z) (x : EuclideanSpace ℝ (Fin n)) :
    let b := g.orthonormalBasis x
    let E := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (D.connection (D.cO3 V Z) x).toLinearMap =
      ∑ i, (g.inner x
        (D.connection (D.aiR (E i) V) x (b i) -
          D.connection V x (D.connection (E i) x (b i))) (Z x) +
        g.inner x (D.connection V x (b i)) (D.connection Z x (b i))) := by
  let b := g.orthonormalBasis x
  let E := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
  let F := D.cO3 V Z
  have hVs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      ∞ (fun y => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        (E := TangentSpace (𝓡 n)) (V y)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hV
  have hZs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      ∞ (fun y => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        (E := TangentSpace (𝓡 n)) (Z y)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hZ
  have hFs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      ∞ (fun y => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        (E := TangentSpace (𝓡 n)) (F y)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (D.kPj hV hZ)
  have hterm (i) : g.inner x (D.connection F x (b i)) (b i) =
      g.inner x
        (D.connection (D.aiR (E i) V) x (b i) -
          D.connection V x (D.connection (E i) x (b i))) (Z x) +
        g.inner x (D.connection V x (b i)) (D.connection Z x (b i)) := by
    have hE : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        ∞ (T% (E i)) x := FiberBundle.contMDiffAt_extend (𝓡 n)
          (EuclideanSpace ℝ (Fin n)) (b i)
    have hN := D.aPr hE (hVs x)
    have hleft := D.mvfderiv_inner (E i) ((hFs x).mdifferentiableAt (by simp))
      (hE.mdifferentiableAt (by simp))
    have hright := D.mvfderiv_inner (E i) (hN.mdifferentiableAt (by simp))
      ((hZs x).mdifferentiableAt (by simp))
    have ays : (fun y => g.inner y (F y) (E i y)) =
        fun y => g.inner y (D.aiR (E i) V y) (Z y) := by
      funext y
      exact D.n0m V Z y (E i y)
    rw [ays, hright] at hleft
    simp only [aiR, E, FiberBundle.extend_apply_self] at hleft
    rw [D.n0m] at hleft
    simp only [map_sub, sub_apply]
    exact (eq_sub_iff_add_eq.mpr hleft.symm).trans (by ring)
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 n) : EuclideanSpace ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  change LinearMap.trace ℝ (TangentSpace (𝓡 n) x) (D.connection F x).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ (g.orthonormalBasis x)]
  apply Finset.sum_congr rfl
  intro i _
  change g.inner x (b i) (D.connection F x (b i)) = _
  rw [g.symm]
  exact hterm i
end PoincareMT.aO
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {g : RiemannianMetric n M}
private theorem nQf
    (D : aO g) (x : M) (v e : TangentSpace (𝓡 n) x)
    (he : g.inner x e e = 1) :
    D.jW x v e v e = D.oH x v e *
      (g.inner x v v - (g.inner x v e) ^ 2) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_cases hzero : g.inner x v v - (g.inner x v e) ^ 2 = 0
  · have hv : v = (g.inner x v e) • e := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      change inner ℝ (v - (inner ℝ v e) • e) (v - (inner ℝ v e) • e) = 0
      change inner ℝ e e = 1 at he
      change inner ℝ v v - (inner ℝ v e) ^ 2 = 0 at hzero
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        inner_smul_right, he]
      rw [real_inner_comm v e]
      nlinarith only [hzero]
    have hdiag : D.jW x e e v e = 0 := by
      simp [jW, curvature, abO]
    let B := D.a3N x e e
    have hlin : D.jW x v e v e =
        (g.inner x v e) * D.jW x e e v e := by
      change B v v = (g.inner x v e) * B e v
      conv_lhs => arg 1; rw [hv]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hlin, hdiag, hzero]
    simp
  · unfold oH
    rw [he, mul_one]
    exact (div_mul_cancel₀ _ hzero).symm
theorem kIZ
    (D : aO g) (x : M) (K : ℝ)
    (hsec : ∀ u w : TangentSpace (𝓡 n) x, |D.oH x u w| ≤ K)
    (v : TangentSpace (𝓡 n) x) :
    |D.e4 x v v| ≤ ((n : ℝ) - 1) * K * g.inner x v v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i) : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have acN (i) : 0 ≤ g.inner x v v - (g.inner x v (b i)) ^ 2 := by
    have h := real_inner_mul_inner_self_le v (b i)
    change (g.inner x v (b i)) * (g.inner x v (b i)) ≤
      g.inner x v v * g.inner x (b i) (b i) at h
    rw [hb, mul_one] at h
    nlinarith
  have hterm (i) : |D.jW x v (b i) v (b i)| ≤
      K * (g.inner x v v - (g.inner x v (b i)) ^ 2) := by
    rw [D.nQf x v (b i) (hb i),
      abs_mul, abs_of_nonneg (acN i)]
    exact mul_le_mul_of_nonneg_right (hsec v (b i)) (acN i)
  have dMA : (∑ i, (g.inner x v (b i)) ^ 2) = g.inner x v v := by
    change (∑ i, (inner ℝ v (b i)) ^ 2) = inner ℝ v v
    rw [b.sum_sq_inner_left, real_inner_self_eq_norm_sq]
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  calc
    |D.e4 x v v| = |∑ i, D.jW x v (b i) v (b i)| := rfl
    _ ≤ ∑ i, |D.jW x v (b i) v (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, K * (g.inner x v v - (g.inner x v (b i)) ^ 2) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = ((n : ℝ) - 1) * K * g.inner x v v := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, dMA]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim,
        nsmul_eq_mul]
      ring
theorem eHL
    (D : aO g) (x : M) (K : ℝ)
    (hsec : ∀ u w : TangentSpace (𝓡 n) x, |D.oH x u w| ≤ K)
    (v : TangentSpace (𝓡 n) x) :
    -((n : ℝ) - 1) * K * g.inner x v v ≤ D.e4 x v v := by
  have h := (abs_le.mp (D.kIZ
    x K hsec v)).1
  linarith
theorem e8A
    (D : aO g) (x : M) (K : ℝ)
    (hsec : ∀ u w : TangentSpace (𝓡 n) x, -K ≤ D.oH x u w)
    (v : TangentSpace (𝓡 n) x) :
    -(((n : ℝ) - 1) * K) * g.inner x v v ≤ D.e4 x v v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i) : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have acN (i) : 0 ≤ g.inner x v v - (g.inner x v (b i)) ^ 2 := by
    have h := real_inner_mul_inner_self_le v (b i)
    change (g.inner x v (b i)) * (g.inner x v (b i)) ≤
      g.inner x v v * g.inner x (b i) (b i) at h
    rw [hb, mul_one] at h
    nlinarith
  have hterm (i) : -K * (g.inner x v v - (g.inner x v (b i)) ^ 2) ≤
      D.jW x v (b i) v (b i) := by
    rw [D.nQf x v (b i) (hb i)]
    exact mul_le_mul_of_nonneg_right (hsec v (b i)) (acN i)
  have dMA : (∑ i, (g.inner x v (b i)) ^ 2) = g.inner x v v := by
    change (∑ i, (inner ℝ v (b i)) ^ 2) = inner ℝ v v
    rw [b.sum_sq_inner_left, real_inner_self_eq_norm_sq]
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  calc
    -(((n : ℝ) - 1) * K) * g.inner x v v =
        ∑ i, -K * (g.inner x v v - (g.inner x v (b i)) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, dMA]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim,
        nsmul_eq_mul]
      ring
    _ ≤ ∑ i, D.jW x v (b i) v (b i) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = D.e4 x v v := rfl
theorem g6o
    (D : aO g) (x : M) (K : ℝ)
    (hsec : ∀ u w : TangentSpace (𝓡 n) x, -K ≤ D.oH x u w) :
    -(n : ℝ) * ((n : ℝ) - 1) * K ≤ D.aF x := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hb (i) : g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1 := by
    change inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1
    rw [real_inner_self_eq_norm_sq, (g.orthonormalBasis x).norm_eq_one, one_pow]
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  have hterm (i) : -(((n : ℝ) - 1) * K) ≤
      D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i) := by
    simpa only [hb, mul_one] using
      D.e8A x K hsec
        (g.orthonormalBasis x i)
  calc
    -(n : ℝ) * ((n : ℝ) - 1) * K =
        ∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
          -(((n : ℝ) - 1) * K) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim,
        nsmul_eq_mul]
      ring
    _ ≤ D.aF x := Finset.sum_le_sum fun i _ => hterm i
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter Set
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma e9f
    (D : aO g) (x : M) (u a b c d : TangentSpace (𝓡 n) x) :
    let X := fun v : TangentSpace (𝓡 n) x =>
      FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
    D.j7 D.wX x ![u, a, b, c, d] =
      mvfderiv (𝓡 n) (fun y => D.jW y (X a y) (X b y) (X c y) (X d y)) x u -
        (D.jW x (D.connection (X a) x u) b c d +
          D.jW x a (D.connection (X b) x u) c d +
          D.jW x a b (D.connection (X c) x u) d +
          D.jW x a b c (D.connection (X d) x u)) := by
  simp [j7, wX, Fin.sum_univ_succ, add_assoc]
lemma eHH
    (D : aO g) (hD : D.adt)
    (x : M) (u a b c d : TangentSpace (𝓡 n) x) :
    D.j7 D.wX x ![u, a, b, c, d] =
      -D.j7 D.wX x ![u, a, b, d, c] := by
  have hs (y : M) (a b c d : TangentSpace (𝓡 n) y) := (hD.2.2.2.1 y a b c d).1
  rw [D.e9f,
    D.e9f]
  dsimp only
  let X := fun v : TangentSpace (𝓡 n) x =>
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
  have hf : (fun y => D.jW y (X a y) (X b y) (X c y) (X d y)) =
      -(fun y => D.jW y (X a y) (X b y) (X d y) (X c y)) := by
    funext y
    exact hs y _ _ _ _
  rw [hf, mvfderiv_neg]
  change -(mvfderiv (𝓡 n) _ x u) - _ = _
  rw [hs x (D.connection (X a) x u) b c d,
    hs x a (D.connection (X b) x u) c d,
    hs x a b (D.connection (X c) x u) d,
    hs x a b c (D.connection (X d) x u)]
  ring
lemma em6
    (D : aO g) (hD : D.adt)
    (x : M) (u a b c d : TangentSpace (𝓡 n) x) :
    D.j7 D.wX x ![u, a, b, c, d] =
      D.j7 D.wX x ![u, c, d, a, b] := by
  have hs (y : M) (a b c d : TangentSpace (𝓡 n) y) := (hD.2.2.2.1 y a b c d).2.1
  rw [D.e9f,
    D.e9f]
  dsimp only
  let X := fun v : TangentSpace (𝓡 n) x =>
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
  have hf : (fun y => D.jW y (X a y) (X b y) (X c y) (X d y)) =
      (fun y => D.jW y (X c y) (X d y) (X a y) (X b y)) := by
    funext y
    exact hs y _ _ _ _
  rw [hf, hs x (D.connection (X a) x u) b c d,
    hs x a (D.connection (X b) x u) c d,
    hs x a b (D.connection (X c) x u) d,
    hs x a b c (D.connection (X d) x u)]
  ring
lemma dMu
    (D : aO g) (hD : D.adt)
    (x : M) (u a b c d : TangentSpace (𝓡 n) x) :
    D.j7 D.wX x ![u, a, b, c, d] =
      -D.j7 D.wX x ![u, b, a, c, d] := by
  rw [D.em6 hD x u a b c d,
    D.eHH hD x u c d a b,
    D.em6 hD x u c d b a]
lemma sCa (D : aO g)
    {U : Set M} (hU : IsOpen U)
    {X Y : (x : M) → TangentSpace (𝓡 n) x}
    (hX : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) U)
    (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y) U) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (T% (D.aiR X Y)) U := by
  intro y hy
  exact (D.aPr
    (hX.contMDiffAt (hU.mem_nhds hy)) (hY.contMDiffAt (hU.mem_nhds hy))).contMDiffWithinAt
lemma kID
    (D : aO g) (hD : D.adt)
    (x : M) (u a b c d : TangentSpace (𝓡 n) x) :
    let X := fun v : TangentSpace (𝓡 n) x =>
      FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
    D.j7 D.wX x ![u, a, b, c, d] =
      g.inner x (D.d27 (X u) (X a) (X b) (X d) x) c := by
  dsimp only
  let X := fun v : TangentSpace (𝓡 n) x =>
    FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v
  obtain ⟨U, hU, hx, hs⟩ := PoincareMT.kIE (n := n) x
  have hs' (v : TangentSpace (𝓡 n) x) :
      ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% (X v)) x :=
    (hs v).contMDiffAt (hU.mem_nhds hx)
  have heq (Y Z W : (y : M) → TangentSpace (𝓡 n) y)
      (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y) U)
      (hZ : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Z) U)
      (hW : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% W) U)
      (y : M) (hy : y ∈ U) :
      D.abO Y Z W y = D.curvature y (Y y) (Z y) (W y) :=
    hD.2.2.2.2 U hU Y Z W hY hZ hW y hy
  have hC (v : TangentSpace (𝓡 n) x) :=
    D.sCa hU (hs u) (hs v)
  have hf : (fun y => g.inner y (D.abO (X a) (X b) (X d) y) (X c y)) =ᶠ[𝓝 x]
      (fun y => D.jW y (X a y) (X b y) (X c y) (X d y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [heq _ _ _ (hs a) (hs b) (hs d) y hy]
    rfl
  have hd := DFunLike.congr_fun (hf.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))) u
  change mvfderiv (𝓡 n) _ x u = mvfderiv (𝓡 n) _ x u at hd
  dsimp only [X] at hd
  have hi := D.sCb (X := X u)
    (hs' a) (hs' b) (hs' c) (hs' d)
  simp only [X, FiberBundle.extend_apply_self] at hi
  rw [D.e9f]
  dsimp only
  rw [hi]
  erw [hd]
  rw [
    heq _ _ _ (hC a) (hs b) (hs d) x hx,
    heq _ _ _ (hs a) (hC b) (hs d) x hx,
    heq _ _ _ (hs a) (hs b) (hs d) x hx,
    heq _ _ _ (hs a) (hs b) (hC d) x hx]
  simp only [FiberBundle.extend_apply_self, aiR, jW]
  ring!
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem sCz
    (D : aO g) (x : M) (v : TangentSpace (𝓡 n) x)
    (jU : D.e4 x v v =
      let b := g.orthonormalBasis x
      ∑ a, ∑ i, ∑ j,
        (g.inner x v (b i)) * (g.inner x v (b j)) *
          D.jW x (b i) (b a) (b j) (b a))
    (hcoeff : ∀ i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
      (g.inner x v (g.orthonormalBasis x i)) ^ 2 ≤ g.inner x v v)
    (hQ : 0 ≤ g.inner x v v) :
    |D.e4 x v v| ≤
      (Fintype.card (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) : ℝ) ^ 3 *
        D.iQ x * g.inner x v v := by
  let b := g.orthonormalBasis x
  let I := Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))
  let R : I → I → I → I → ℝ :=
    fun i a j c => D.jW x (b i) (b a) (b j) (b c)
  let N : ℝ := D.iQ x
  have hN : 0 ≤ N := by
    dsimp [N, aO.iQ]
    exact Real.sqrt_nonneg _
  have hcomp (i a j : I) : |R i a j a| ≤ N := by
    have hsq : (R i a j a) ^ 2 ≤
        ∑ p, ∑ q, ∑ r, ∑ s, (R p q r s) ^ 2 := by
      let S₂ := ∑ p : I, ∑ q : I, ∑ r : I, ∑ s : I, (R p q r s) ^ 2
      calc
        (R i a j a) ^ 2 ≤ ∑ s : I, (R i a j s) ^ 2 := by
          apply Finset.single_le_sum
            (fun s _ => sq_nonneg _)
          exact Finset.mem_univ _
        _ ≤ ∑ r : I, ∑ s : I, (R i a r s) ^ 2 := by
          apply Finset.single_le_sum
            (fun r _ => Finset.sum_nonneg (fun s _ => sq_nonneg _))
          exact Finset.mem_univ _
        _ ≤ ∑ q : I, ∑ r : I, ∑ s : I, (R i q r s) ^ 2 := by
          apply Finset.single_le_sum
            (fun q _ => Finset.sum_nonneg (fun r _ =>
              Finset.sum_nonneg (fun s _ => sq_nonneg _)))
          exact Finset.mem_univ _
        _ ≤ S₂ := by
          apply Finset.single_le_sum
            (fun p _ => Finset.sum_nonneg (fun q _ =>
              Finset.sum_nonneg (fun r _ =>
                Finset.sum_nonneg (fun s _ => sq_nonneg _))))
          exact Finset.mem_univ _
    change |R i a j a| ≤ Real.sqrt (∑ p, ∑ q, ∑ r, ∑ s, (R p q r s) ^ 2)
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    have hS : 0 ≤ ∑ p : I, ∑ q : I, ∑ r : I, ∑ s : I, (R p q r s) ^ 2 := by
      exact Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ =>
        Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun s _ => sq_nonneg _))))
    rw [sq_abs, Real.sq_sqrt hS]
    exact hsq
  have hterm (a i j : I) :
      |(g.inner x v (b i)) * (g.inner x v (b j)) * R i a j a| ≤
        N * g.inner x v v := by
    have hi := hcoeff i
    have hj := hcoeff j
    have hi' : |g.inner x v (b i)| ^ 2 ≤ g.inner x v v := by simpa [sq_abs] using hi
    have hj' : |g.inner x v (b j)| ^ 2 ≤ g.inner x v v := by simpa [sq_abs] using hj
    have hp : |g.inner x v (b i)| * |g.inner x v (b j)| ≤ g.inner x v v := by
      nlinarith [sq_nonneg (|g.inner x v (b i)| - |g.inner x v (b j)|)]
    have hr := hcomp i a j
    rw [abs_mul, abs_mul]
    calc
      |g.inner x v (b i)| * |g.inner x v (b j)| * |R i a j a| ≤
          (g.inner x v v) * N := by
            exact mul_le_mul hp hr (abs_nonneg _) (by positivity)
      _ = N * g.inner x v v := by ring
  rw [jU]
  let S : ℝ := ∑ a : I, ∑ i : I, ∑ j : I,
      (g.inner x v (b i)) * (g.inner x v (b j)) * R i a j a
  have hsum : |S| ≤
      (Fintype.card I : ℝ) ^ 3 * (N * g.inner x v v) := by
    calc
      |S| ≤ ∑ a : I, ∑ i : I, ∑ j : I,
          |(g.inner x v (b i)) * (g.inner x v (b j)) * R i a j a| := by
            calc
              |∑ a : I, ∑ i : I, ∑ j : I,
                  (g.inner x v (b i)) * (g.inner x v (b j)) * R i a j a| ≤
                  ∑ a : I, |∑ i : I, ∑ j : I,
                    (g.inner x v (b i)) * (g.inner x v (b j)) * R i a j a| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ a : I, ∑ i : I, |∑ j : I,
                    (g.inner x v (b i)) * (g.inner x v (b j)) * R i a j a| := by
                exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ a : I, ∑ i : I, ∑ j : I,
                    |(g.inner x v (b i)) * (g.inner x v (b j)) * R i a j a| := by
                exact Finset.sum_le_sum fun a _ =>
                  Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : I, ∑ i : I, ∑ j : I, N * g.inner x v v := by
            exact Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum fun j _ => hterm a i j
      _ = (Fintype.card I : ℝ) ^ 3 * (N * g.inner x v v) := by
            simp [Finset.card_univ, pow_succ, mul_assoc, mul_left_comm, mul_comm]
  simpa [S, N, I, b, R, mul_assoc] using hsum
private lemma sCA
    (x : M) (v : TangentSpace (𝓡 n) x) :
    ∀ i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
      (g.inner x v (g.orthonormalBasis x i)) ^ 2 ≤ g.inner x v v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro i
  change (inner ℝ v (g.orthonormalBasis x i)) ^ 2 ≤ inner ℝ v v
  have hi := abs_real_inner_le_norm v (g.orthonormalBasis x i)
  have hbi : ‖g.orthonormalBasis x i‖ = 1 :=
    (g.orthonormalBasis x).norm_eq_one i
  rw [hbi, mul_one] at hi
  have hi2 : |inner ℝ v (g.orthonormalBasis x i)| ^ 2 ≤ ‖v‖ ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 hi
  simpa [sq_abs, real_inner_self_eq_norm_sq] using hi2
private lemma dMy (x : M) (v : TangentSpace (𝓡 n) x) :
    0 ≤ g.inner x v v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change 0 ≤ inner ℝ v v
  rw [real_inner_self_eq_norm_sq]
  positivity
theorem bxt [T2Space M]
    (D : aO g) (x : M) (v : TangentSpace (𝓡 n) x) :
    |D.e4 x v v| ≤
      (Fintype.card (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) : ℝ) ^ 3 *
        D.iQ x * g.inner x v v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hv : v = ∑ i, (g.inner x v (b i)) • b i := by
    calc
      v = ∑ i, (inner ℝ (b i) v) • b i := (b.sum_repr' v).symm
      _ = ∑ i, (g.inner x v (b i)) • b i := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        change inner ℝ (b i) v = inner ℝ v (b i)
        exact real_inner_comm _ _
  apply sCz D x v ?_
    (sCA x v) (dMy x v)
  change (∑ a, D.jW x v (b a) v (b a)) = _
  apply Finset.sum_congr rfl
  intro a _
  let B := D.a3N x (b a) (b a)
  change B v v = ∑ i, ∑ j, (g.inner x v (b i)) * (g.inner x v (b j)) * B (b i) (b j)
  calc
    B v v = B (∑ i, (g.inner x v (b i)) • b i)
        (∑ j, (g.inner x v (b j)) • b j) := congrArg₂ (fun u w ↦ B u w) hv hv
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, mul_comm (g.inner x v (b j)) (g.inner x v (b i)), mul_assoc]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology
open Filter
namespace PoincareMT
private lemma e9g {κ : Type*} [Fintype κ] {k : ℕ}
    (f : (Fin (k + 1) → κ) → ℝ) :
    (∑ a : Fin (k + 1) → κ, f a) =
      ∑ i : κ, ∑ a : Fin k → κ, f (Fin.cons i a) := by
  classical
  simpa only [Fintype.sum_prod_type] using
    (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => κ))
      (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
section avP
open scoped Manifold ContDiff Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma nP3 (D : aO g) (x : M) :
    D.iQ x = Real.sqrt
      (∑ a : Fin 4 → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
        (D.jW x (g.orthonormalBasis x (a 0))
          (g.orthonormalBasis x (a 1)) (g.orthonormalBasis x (a 2))
          (g.orthonormalBasis x (a 3))) ^ 2) := by
  dsimp only [aO.iQ]
  apply congrArg Real.sqrt
  simp_rw [e9g]
  simp only [Fintype.sum_unique]
  rfl
theorem aO.eHI
    (D : aO g) (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace (𝓡 n) x))
    (A : MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace (𝓡 n) x) ℝ)
    (hA : ∀ v, D.jW x (v 0) (v 1) (v 2) (v 3) = A v) :
    D.iQ x =
      cqX (Matrix.of (fun i j => g.inner x (b i) (b j)))
        (fun i : Fin 4 → ι => D.jW x (b (i 0)) (b (i 1))
          (b (i 2)) (b (i 3))) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let c := g.orthonormalBasis x
  have h := e9h A A b c
  have hs : (∑ a : Fin 4 → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
      A (fun r => c (a r)) * A (fun r => c (a r))) =
      ∑ i, ∑ j, ∑ k, ∑ l, (D.jW x (c i) (c j) (c k) (c l)) ^ 2 := by
    simp_rw [← hA, e9g]
    simp only [Fintype.sum_unique, pow_two]
    rfl
  rw [hs] at h
  dsimp only [aO.iQ, cqX]
  apply congrArg Real.sqrt
  change (∑ i, ∑ j, ∑ k, ∑ l, (D.jW x (c i) (c j) (c k) (c l)) ^ 2) = _
  rw [h]
  simp_rw [← hA]
  rfl
theorem aO.sCg
    {α : Type*} {l : Filter α} {aa1 : α → RiemannianMetric n M}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace (𝓡 n) x))
    (e9i : ∀ a, ∃ A : MultilinearMap ℝ
        (fun _ : Fin 4 => TangentSpace (𝓡 n) x) ℝ,
      ∀ v, (aiq a).jW x (v 0) (v 1) (v 2) (v 3) = A v)
    (hA : ∃ A : MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace (𝓡 n) x) ℝ,
      ∀ v, D.jW x (v 0) (v 1) (v 2) (v 3) = A v)
    (hG : ∀ i j, Tendsto (fun a => (aa1 a).inner x (b i) (b j)) l
      (𝓝 (g.inner x (b i) (b j))))
    (hR : ∀ i : Fin 4 → ι, Tendsto
      (fun a => (aiq a).jW x (b (i 0)) (b (i 1)) (b (i 2)) (b (i 3))) l
      (𝓝 (D.jW x (b (i 0)) (b (i 1)) (b (i 2)) (b (i 3))))) :
    Tendsto (fun a => (aiq a).iQ x) l (𝓝 (D.iQ x)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdet : (Matrix.of (fun i j => g.inner x (b i) (b j))).det ≠ 0 := by
    change (Matrix.gram ℝ b).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have heq (a : α) := (aiq a).eHI x b
    (e9i a).choose (e9i a).choose_spec
  simp_rw [heq, D.eHI x b hA.choose hA.choose_spec]
  exact g7M hG hR hdet
theorem aO.sCh
    {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {h : RiemannianMetric n N} (D : aO g) (D' : aO h)
    (x : M) (y : N)
    (e : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y)
    (d7 : ∀ u v, h.inner y (e u) (e v) = g.inner x u v)
    (kq : ∀ u v w z, D'.jW y (e u) (e v) (e w) (e z) =
      D.jW x u v w z)
    (B : MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace (𝓡 n) y) ℝ)
    (hB : ∀ v, D'.jW y (v 0) (v 1) (v 2) (v 3) = B v) :
    D.iQ x = D'.iQ y := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let c := g.orthonormalBasis x
  let c' := h.orthonormalBasis y
  let e' := e.isometryOfInner d7
  have hc := glC B B (c.map e') c'
  simp_rw [← hB, OrthonormalBasis.map_apply] at hc
  change (∑ a : Fin 4 → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
    D'.jW y (e (c (a 0))) (e (c (a 1))) (e (c (a 2))) (e (c (a 3))) *
      D'.jW y (e (c (a 0))) (e (c (a 1))) (e (c (a 2))) (e (c (a 3)))) = _ at hc
  simp_rw [kq] at hc
  rw [nP3, nP3]
  simpa only [pow_two] using congrArg Real.sqrt hc
end avP
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
private theorem kIH
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) :
    (∑ i, ∑ j, A (b i) (b j) * B (b i) (b j)) =
      ∑ i, ∑ j, A (c i) (c j) * B (c i) (c j) := by
  have hright (v : E) :
      (∑ j, A v (b j) * B v (b j)) = ∑ j, A v (c j) * B v (c j) := by
    exact bRM ((A v).smulRight (B v)) b c
  simp_rw [hright]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => A (c i) (c j) * B (c i) (c j))]
  apply Finset.sum_congr rfl
  intro j _
  exact bRM
    ((A.flip (c j)).smulRight (B.flip (c j))) b c
end PoincareMT
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jf0 [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) x))
      (u v w z : TangentSpace (𝓡 n) x),
      D.aua x u v w z =
        ∑ i, ∑ j, D.jW x u (b i) v (b j) *
          D.jW x w (b i) z (b j) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro ι _ b u v w z
  have hswap (a b c d : TangentSpace (𝓡 n) x) :
      D.jW x a b c d = D.jW x b a d c := by
    rw [(hD.2.2.2.1 x a b c d).2.1, (hD.2.2.2.1 x c d a b).1,
      (hD.2.2.2.1 x c d b a).2.1, (hD.2.2.2.1 x b a c d).1, neg_neg]
  have h := kIH
    (D.a3N x u v)
    (D.a3N x w z) (g.orthonormalBasis x) b
  simpa only [aua, bEt,
    hswap _ u _ v, hswap _ w _ z] using h
theorem sCe
    (D : aO g) (hD : D.adt) (x : M)
    (u v w z : TangentSpace (𝓡 n) x) :
    D.aMV x u v w z +
      D.jW x (PoincareMT.bY.bEC D x u) v w z +
      D.jW x u (PoincareMT.bY.bEC D x v) w z +
      D.jW x u v (PoincareMT.bY.bEC D x w) z +
      D.jW x u v w (PoincareMT.bY.bEC D x z) =
        2 * (D.aua x u v w z - D.aua x u v z w -
          D.aua x u z v w + D.aua x u w v z) := by
  exact PoincareMT.bY.nP1 D hD x u v w z
end PoincareMT.aO
namespace PoincareMT.aO
open Poincare.Geometry.avP.Operator
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem nP2 [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) (i j : Fin 3),
      2 * (D.aua x (b (aFG i)) (b (aFH i))
          (b (aFG j)) (b (aFH j)) -
        D.aua x (b (aFG i)) (b (aFH i))
          (b (aFH j)) (b (aFG j)) -
        D.aua x (b (aFG i)) (b (aFH j))
          (b (aFH i)) (b (aFG j)) +
        D.aua x (b (aFG i)) (b (aFG j))
          (b (aFH i)) (b (aFH j))) =
        Poincare.Geometry.avP.Operator.aMV
          (bxm (fun i j k l =>
            D.jW x (b i) (b j) (b k) (b l))) i j := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b i j
  rw [D.jf0 hD x b (b (aFG i))
      (b (aFH i)) (b (aFG j)) (b (aFH j)),
    D.jf0 hD x b (b (aFG i))
      (b (aFH i)) (b (aFH j)) (b (aFG j)),
    D.jf0 hD x b (b (aFG i))
      (b (aFH j)) (b (aFH i)) (b (aFG j)),
    D.jf0 hD x b (b (aFG i))
      (b (aFG j)) (b (aFH i)) (b (aFH j))]
  apply szC
    (fun p q r s => D.jW x (b p) (b q) (b r) (b s))
  · intro i j k l
    rw [(hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1,
      (hD.2.2.2.1 x (b k) (b l) (b i) (b j)).1,
      (hD.2.2.2.1 x (b k) (b l) (b j) (b i)).2.1]
  · intro i j k l
    exact (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).1
  · intro i j k l
    exact (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nR3 (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (a b c : TangentSpace (𝓡 n) x) :
    D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x ![a, b, c] =
      g.inner x
        (D.connection (D.aiR
            (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) b) (D.gradient f)) x a -
          D.connection (D.gradient f) x
            (D.connection (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) b) x a)) c := by
  let X := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a
  let Y := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) b
  let Z := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) c
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) b
  have hZ := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) c
  have hW := D.aPr hY (D.bp1 hf x)
  have hd := D.mvfderiv_inner X (hW.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp))
  simp only [aiR, X, FiberBundle.extend_apply_self] at hd
  simp only [j7, Fin.sum_univ_two, Matrix.cons_val_zero]
  simp_rw [D.aHf (hf _)]
  change mvfderiv (𝓡 n)
      (fun y => g.inner y (D.connection (D.gradient f) y (Y y)) (Z y)) x a -
      (g.inner x (D.connection (D.gradient f) x (D.connection Y x a)) c +
        g.inner x (D.connection (D.gradient f) x b) (D.connection Z x a)) = _
  rw [hd]
  simp only [map_sub, sub_apply, Y]
  ring
theorem nR4 (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (a b c : TangentSpace (𝓡 n) x) :
    D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x ![a, b, c] =
      D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x ![a, c, b] := by
  let T : r6 n M 2 := fun y v => D.k8 f y (v 0) (v 1)
  have hT (y : M) (v : Fin 2 → TangentSpace (𝓡 n) y) :
      T y (v ∘ Equiv.swap 0 1) = T y v := by
    simpa [T] using D.dL0 hf y (v 1) (v 0)
  have h := D.n15 T (Equiv.swap 0 1) hT x a ![b, c]
  have hv : ![b, c] ∘ Equiv.swap 0 1 = ![c, b] := by
    ext i
    fin_cases i <;> simp
  rw [hv] at h
  exact h.symm
theorem nR5 (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (a : TangentSpace (𝓡 n) x) :
    (∑ i, D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x
      ![a, g.orthonormalBasis x i, g.orthonormalBasis x i]) =
        mvfderiv (𝓡 n) (D.laplacian f) x a := by
  exact D.kQa
    (D.dMK hf) x a
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jkR (x : M) (u v w : TangentSpace (𝓡 n) x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
        (T% (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) u)) U ∧
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
        (T% (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v)) U ∧
      ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
        (T% (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) w)) U := by
  obtain ⟨s, hs, hsu⟩ := FiberBundle.exists_contMDiffOn_extend
    (k := ∞) (𝓡 n) (EuclideanSpace ℝ (Fin n)) u
  obtain ⟨t, ht, htv⟩ := FiberBundle.exists_contMDiffOn_extend
    (k := ∞) (𝓡 n) (EuclideanSpace ℝ (Fin n)) v
  obtain ⟨r, hr, hrw⟩ := FiberBundle.exists_contMDiffOn_extend
    (k := ∞) (𝓡 n) (EuclideanSpace ℝ (Fin n)) w
  refine ⟨interior (s ∩ t ∩ r), isOpen_interior,
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem (Filter.inter_mem hs ht) hr),
    hsu.mono (fun _ hp ↦ (interior_subset hp).1.1),
    htv.mono (fun _ hp ↦ (interior_subset hp).1.2),
    hrw.mono (fun _ hp ↦ (interior_subset hp).2)⟩
variable [T2Space M]
theorem kQe (D : aO g) (U : Set M) (hU : IsOpen U)
    (X Y Z Z' : (p : M) → TangentSpace (𝓡 n) p)
    (hX : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) U)
    (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Z) U)
    (hZ' : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Z') U)
    (x : M) (hx : x ∈ U) (dMD : Z x = Z' x) :
    D.abO X Y Z x = D.abO X Y Z' x := by
  have hZx := (hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have n2n := (hZ'.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDX := ((hm6 g D U hU X hX).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDY := ((hm6 g D U hU Y hY).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have h1 := (goQ D Y X x hDX).pointwise hZx n2n dMD
  have h2 := (dNC D X Y x hDY).pointwise hZx n2n dMD
  have hB := d28 D U hU X Y Z hX hY hZ x hx
  have hB' := d28 D U hU X Y Z' hX hY hZ' x hx
  rw [h1, h2] at hB
  exact add_right_cancel (add_right_cancel (hB.trans hB'.symm))
theorem s6w (D : aO g) (U : Set M) (hU : IsOpen U)
    (X Y Z X' Y' Z' : (p : M) → TangentSpace (𝓡 n) p)
    (hX : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) U)
    (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Z) U)
    (hX' : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X') U)
    (hY' : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y') U)
    (hZ' : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Z') U)
    (x : M) (hx : x ∈ U) (hXX' : X x = X' x) (fDw : Y x = Y' x) (dMD : Z x = Z' x) :
    D.abO X Y Z x = D.abO X' Y' Z' x := by
  have hDZ := ((hm6 g D U hU Z hZ).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  calc
    D.abO X Y Z x = D.abO X' Y Z x :=
      (dNC D Y Z x hDZ).pointwise
        ((hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        ((hX'.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) hXX'
    _ = D.abO X' Y' Z x :=
      (goQ D X' Z x hDZ).pointwise
        ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        ((hY'.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) fDw
    _ = D.abO X' Y' Z' x :=
      kQe D U hU X' Y' Z Z' hX' hY' hZ hZ' x hx dMD
theorem bSd (D : aO g) (U : Set M) (hU : IsOpen U)
    (X Y Z : (p : M) → TangentSpace (𝓡 n) p)
    (hX : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) U)
    (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% Z) U)
    (x : M) (hx : x ∈ U) :
    D.curvature x (X x) (Y x) (Z x) = D.abO X Y Z x := by
  obtain ⟨V, hV, hxV, hEX, hEY, hEZ⟩ := jkR x (X x) (Y x) (Z x)
  apply s6w D (U ∩ V) (hU.inter hV) _ _ _ X Y Z
    (hEX.mono Set.inter_subset_right) (hEY.mono Set.inter_subset_right)
    (hEZ.mono Set.inter_subset_right) (hX.mono Set.inter_subset_left)
    (hY.mono Set.inter_subset_left) (hZ.mono Set.inter_subset_left) x ⟨hx, hxV⟩ <;> simp
end PoincareMT.Homothety
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
theorem nR0 (g : RiemannianMetric n M)
    {f : aW → M} {S : Set aW} (hS : IsOpen S)
    {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖) :
    ∀ᵐ x ∂volume, x ∈ S → MDifferentiableAt (𝓡 2) (𝓡 n) f x := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  have zO : LipschitzOnWith (NNReal.mk L hL) f S := by
    intro x hx y hy
    change g.edist (f x) (f y) ≤ _
    simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_eq_coe_nnreal hL] using hf x hx y hy
  exact q6.sHh volume hS zO
theorem nRZ (g : RiemannianMetric n M)
    {f : aW → M} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y : c7y,
      g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖(x : aW) - y‖) :
    ∀ᵐ x ∂volume, x ∈ n7 → MDifferentiableAt (𝓡 2) (𝓡 n) f x := by
  have hinner : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : aW) 1 →
      MDifferentiableAt (𝓡 2) (𝓡 n) f x :=
    nR0 g Metric.isOpen_ball hL
      (fun x hx y hy => hf ⟨x, Metric.ball_subset_closedBall hx⟩
        ⟨y, Metric.ball_subset_closedBall hy⟩)
  filter_upwards [hinner,
    compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0 : aW) 1)] with x hx agL hxd
  apply hx
  have hle : ‖x‖ ≤ 1 := by
    simpa only [n7, Metric.mem_closedBall, dist_zero_right] using hxd
  have hne : ‖x‖ ≠ 1 := by
    simpa only [mem_compl_iff, Metric.mem_sphere, dist_zero_right] using agL
  simpa only [Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
theorem nRi (g : RiemannianMetric n M)
    {f : aW → M} {S : Set aW} (hS : IsOpen S)
    {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖)
    {z : aW} (hz : z ∈ S) : abV g f z ≤ (2 * L) ^ 2 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  have zO : LipschitzOnWith (NNReal.mk L hL) f S := by
    intro x hx y hy
    change g.edist (f x) (f y) ≤ _
    simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_eq_coe_nnreal hL] using hf x hx y hy
  have hcol (i : Fin 2) : xZ g f z i i ≤ (2 * L) ^ 2 := by
    have hb := q6.nRj
      (F := EuclideanSpace ℝ (Fin n)) hS zO hz
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one] at hb
    change inner ℝ (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) ≤ _
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  apply (fDD g f z).trans
  unfold agl
  rw [Matrix.trace_fin_two]
  linarith [hcol 0, hcol 1]
theorem g8m (g : RiemannianMetric n M)
    {f : aW → M} {S : Set aW} (hS : IsOpen S)
    (hfinite : volume S ≠ ⊤) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖) :
    IntegrableOn (abV g f) S volume ∧
      (∫ z in S, abV g f z) ≤ (2 * L) ^ 2 * volume.real S := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have zO : LipschitzOnWith (NNReal.mk L hL) f S := by
    intro x hx y hy
    change g.edist (f x) (f y) ≤ _
    simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_eq_coe_nnreal hL] using hf x hx y hy
  have hm := jgu g hS zO.continuousOn
  have hbound : ∀ᵐ z ∂volume.restrict S, abV g f z ≤ (2 * L) ^ 2 := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    exact nRi g hS hL hf hz
  have hc : IntegrableOn (fun _ : aW => (2 * L) ^ 2) S volume :=
    integrableOn_const hfinite
  have hint : IntegrableOn (abV g f) S volume := hc.mono' hm (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (ckn g f _)] using hbound)
  refine ⟨hint, ?_⟩
  calc
    (∫ z in S, abV g f z) ≤ ∫ _ : aW in S, (2 * L) ^ 2 :=
      integral_mono_ae hint hc hbound
    _ = (2 * L) ^ 2 * volume.real S := by simp [mul_comm]
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
open MeasureTheory
universe u
namespace PoincareMT
structure nRu
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (f : aZ → M) : Prop where
  a2y : Integrable (a3S g f) volume
  boa : Integrable (bBX g f) volume
  bKV : 0 ≤ aGY g f
  nRv : aGY g f ≤ aOV g f
  sGa : bEF g f →
    aGY g f = aOV g f
structure g8o
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) : Prop where
  sGb : ∀ γ : yW (M := M), a9Q γ →
    Nonempty (fDC g γ)
  nonnegative : ∀ γ : yW (M := M), a9Q γ →
    0 ≤ als g γ
  e9E : ∀ γ : yW (M := M), a9Q γ →
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ D : aok g γ, D.area < als g γ + epsilon
  reparameterization : ∀ γ₁ γ₂ : yW (M := M),
    gl8 γ₁ γ₂ → als g γ₁ = als g γ₂
  nRw : ContinuousOn
    (fun γ : yW (M := M) => als g γ)
    {γ | a9Q γ}
def gl9
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : Prop :=
  ∃ e₀ : ℝ, 0 < e₀ ∧
    (∀ f : aZ → M, ContMDiff (𝓡 2) (𝓡 n) 1 f →
      aGY g f < e₀ → aFp f) ∧
    ∃ f : aZ → M, eHZ g f ∧
      ¬ aFp f ∧ aGY g f = e₀
structure kJV
    {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {a b : ℝ} (F : bY n M (Set.Icc a b)) (D : ℝ)
    (f : aZ → M) : Prop where
  continuous : ContinuousOn (fun t => aGY (F.metric t) f) (Set.Icc a b)
  e4_trace_integrable : ∀ t ∈ Set.Icc a b,
    Integrable (bKW (F.connection t) f) volume
  variation : ∀ t ∈ Set.Icc a b,
    HasDerivWithinAt (fun s => aGY (F.metric s) f)
      (-(∫ z : aW, bKW (F.connection t) f z ∂volume))
      (Set.Icc a b) t
  sGc : ∀ t ∈ Set.Icc a b,
    |-(∫ z : aW, bKW (F.connection t) f z ∂volume)| ≤
      4 * D * aGY (F.metric t) f
  sGd : AntitoneOn
    (fun t => Real.exp (-4 * D * (t - a)) * aGY (F.metric t) f)
    (Set.Icc a b)
  sGe : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
    aGY (F.metric t) f ≤
      Real.exp (4 * D * (t - s)) * aGY (F.metric s) f
  sGf : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
    aGY (F.metric t) f ≤
      Real.exp (4 * D * |t - s|) * aGY (F.metric s) f
structure nRy
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Set.Icc a b))
    (f : aZ → M) (t : ℝ) : Prop where
  aeXd : IsLeast (Set.range (F.connection t).aF)
    (jgD (F.connection t))
  aeXe : ∃ kJW : ℝ,
    HasDerivWithinAt (fun s => aGY (F.metric s) f)
      kJW (Set.Icc a b) t ∧
    (∀ ρ : ℝ, (∀ x : M, ρ ≤ (F.connection t).aF x) →
      kJW ≤ -4 * Real.pi - (ρ / 2) * aGY (F.metric t) f) ∧
    kJW ≤ -4 * Real.pi -
      (jgD (F.connection t) / 2) * aGY (F.metric t) f
structure kJX : Prop where
  aeXf : ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      (g : RiemannianMetric n M) (f : aZ → M),
    ContMDiff (𝓡 2) (𝓡 n) 1 f → nRu g f
  filling : ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric 3 M),
    IsCompact (Set.univ : Set M) → g8o g
  sGg : ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric n M),
    IsCompact (Set.univ : Set M) → ∀ x : M,
      Nontrivial (HomotopyGroup.Pi 2 M x) → gl9 g
  aeXg : ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SecondCountableTopology M] {a b : ℝ}, a < b →
    ∀ (F : bY n M (Set.Icc a b)), IsCompact (Set.univ : Set M) →
    ∀ D : ℝ, 0 ≤ D →
      (∀ t ∈ Set.Icc a b, ∀ x : M, (F.connection t).z6 x ≤ D ^ 2) →
    ∀ f : aZ → M, ContMDiff (𝓡 2) (𝓡 n) 1 f →
      kJV F D f
  aeXh : ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] {a b : ℝ}, a < b →
    ∀ (F : bY 3 M (Set.Icc a b)), IsCompact (Set.univ : Set M) →
    ∀ (f : aZ → M) (t : ℝ), t ∈ Set.Icc a b →
      eHZ (F.metric t) f →
        nRy F f t
def kJY : Prop :=
  ∀ {M : Type u} [TopologicalSpace M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric 3 M),
  IsCompact (Set.univ : Set M) → ∀ η : ℝ, 0 < η →
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < η / 2 ∧
      ∀ γ : yW (M := M), ayZ g γ < ζ →
        ∃ D : aok g γ, D.area < η ∧
          als g γ ≤ D.area ∧ als g γ < η
structure kJZ : Prop extends kJX.{u} where
  d3k : kJY.{u}
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT.LoopSpace
theorem nRh
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (hcompact : IsCompact (univ : Set M)) :
    ∃ ζ : ℝ, 0 < ζ ∧
      ∀ source : C(abk, yW (M := M)),
        (∀ c, ayZ g (source c) < ζ) →
        ∃ H : C(I × abk, yW (M := M)),
          (∀ c, H (0, c) = source c) ∧
          (∀ c, H (1, c) = aky (source c dME)) ∧
          ∀ t c p, source c = aky p → H (t, c) = aky p := by
  classical
  obtain ⟨C, U, hU, gl5, h0, h1, hdiag, hC⟩ :=
    eHW (𝓡 3) hcompact 1
  obtain ⟨ζ, hζ, tO⟩ := nRg g hcompact hU
    (fun p => gl5 (by rfl : (p, p) ∈ diagonal M))
  refine ⟨ζ, hζ, ?_⟩
  intro source uj
  let center : abk → M := fun c => source c dME
  have hcenter : Continuous center :=
    (e9D dME).continuous.comp source.continuous
  have aqI : ∀ c (z : q9), (center c, source c z) ∈ U :=
    fun c z => tO (source c) (uj c) z
  have yP : ∀ c (z : q9), C (1, center c, source c z) = center c :=
    fun c z => h1 _ (aqI c z)
  have l7 : ∀ v : I × abk, ∀ z : q9,
      ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (v.1, center v.2, source v.2 z) :=
    fun v z => hC _ ⟨v.1.property, aqI v.2 z⟩
  let H : C(I × abk, yW (M := M)) :=
    ⟨fun v => dxq C v.1 (center v.2) (source v.2) (l7 v),
      sFO C h0 Prod.fst (center ∘ Prod.snd)
        (source ∘ Prod.snd) (fun v z => yP v.2 z) l7
        continuous_fst (hcenter.comp continuous_snd) (source.continuous.comp continuous_snd)⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro c
    simp [H, dxq]
  · intro c
    simp [H, dxq, center]
  · intro t c p hconstant
    change dxq C t (source c dME) (source c) _ = _
    simp only [hconstant]
    exact sFP C hdiag t p _
end PoincareMT.LoopSpace
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.RiemannianMetric
open Poincare.Geometry.Manifold.ahV
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]
  (g : RiemannianMetric (n+1) M)
  {f : M → ℝ} (hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ f)
  (U : TopologicalSpace.Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f x ≠ 0)
  (W : TopologicalSpace.Opens M)
  (cOa : ∀ x ∈ W, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f x ≠ 0)
  (a b : ℝ)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem svQ
    (F : akZ f U a → akZ f W b)
    {V s : Set (akZ f U a)} (hV : IsOpen V)
    (hs : IsCompact s) (hsV : s ⊆ V) {C : ℝ} (hC : 0 < C) :
    letI := ahu hf U hreg n a
    letI := alx hf U hreg n a
    letI := ahu hf W cOa n b
    letI := alx hf W cOa n b
    ContMDiffOn (𝓡 n) (𝓡 (n+1)) ∞ (aai f W b ∘ F) V →
    (∀ x ∈ V, ∀ v : TangentSpace (𝓡 n) x,
      g.cV (aai f W b (F x))
        (mfderiv (𝓡 n) (𝓡 (n+1)) (aai f W b ∘ F) x v) ≤
          C * g.cV (aai f U a x)
            (mfderiv (𝓡 n) (𝓡 (n+1)) (aai f U a) x v)) →
    g.awL hf W cOa b (F '' s) ≤
      ENNReal.ofReal C ^ n * g.awL hf U hreg a s := by
  let := ahu hf U hreg n a
  let := alx hf U hreg n a
  let := ahu hf W cOa n b
  let := alx hf W cOa n b
  intro hF hbound
  have fE0 := (kN3 hf n W cOa b F hV).mpr hF
  apply (arI hf U hreg a g).g6Y
    (arI hf W cOa b g) hV hs hsV (fE0.of_le (by simp)) hC
  intro x hx v
  rw [kN4 hf W cOa b g F
    (hF.contMDiffAt (hV.mem_nhds hx)) v, nYf]
  exact hbound x hx v
end PoincareMT.RiemannianMetric
end
section
open Set Function MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
theorem tyO
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {f : M → ℝ} (hf : Continuous f) (U : Opens M) (c : ℝ)
    {h : M → ℝ} (hh : HasCompactSupport h) (hU : tsupport h ⊆ U) :
    HasCompactSupport (h ∘ aai f U c) := by
  have hcompact : IsCompact (aai f U c ⁻¹' tsupport h) := by
    apply (bHy f U c).isCompact_iff.mpr
    rw [image_preimage_eq_inter_range, emw]
    have hset : tsupport h ∩ ((U : Set M) ∩ f ⁻¹' {c}) = tsupport h ∩ f ⁻¹' {c} := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hU hx.1, hx.2⟩⟩
    rw [hset]
    exact hh.isCompact.inter_right (isClosed_singleton.preimage hf)
  exact HasCompactSupport.of_support_subset_isCompact hcompact
    (fun _ hz => subset_tsupport h hz)
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
  (c : ℝ)
local instance aeZ6 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem hM8
    {h : M → ℝ} (hh : Continuous h) (hcompact : HasCompactSupport h)
    (hU : tsupport h ⊆ U) :
    Integrable (h ∘ aai f U c) (g.awL hf U hreg c) := by
  let := ahu hf U hreg n c
  let := alx hf U hreg n c
  exact (arI hf U hreg c g).hn6
    (hh.comp (continuous_subtype_val.comp continuous_subtype_val))
    (tyO hf.continuous U c hcompact hU)
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory TopologicalSpace
open Poincare.bRN Poincare.EuclideanSpace Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
  (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) M)
  (heU : e.target ⊆ U) (hef : ∀ y ∈ e.source, f (e y) = y 0)
  (he : ContMDiffOn (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e e.source)
  (hei : ContMDiffOn (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e.symm e.target)
  {h : M → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
  (hs : tsupport h ⊆ e.target)
include hf hef he hei in
omit [MeasurableSpace M] [BorelSpace M] [T3Space M] in
lemma kVz
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ e.source) :
    g.dlA e x =
      g.zR e x * g.cV (e x) (g.gradient f (e x)) := by
  have hD : e.MDifferentiable (𝓡 (n + 1)) (𝓡 (n + 1)) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  exact (g.ty4
    (hD.mdifferentiableAt hx) ((hf (e x)).mdifferentiableAt (by simp))
    (hD.mfderiv_bijective hx)
    (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) (fun y hy => hef y hy))).symm
include hf hef he hei hh hc hs in
theorem ocL :
    IntegrableOn (fun x => h (e x) * g.dlA e x) e.source := by
  have hi := g.tyY e he hei
    (hh.mul (g.cqP hf)) hc.mul_right
    (tsupport_mul_subset_left.trans hs)
  apply hi.congr_fun _ e.open_source.measurableSet
  intro x hx
  dsimp only [Pi.mul_apply]
  rw [g.kVz hf e hef he hei hx]
  ring
include heU hef he hei hh hc hs in
theorem ty0 :
    Integrable (fun c : ℝ => ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c) := by
  have hi := g.ocL hf e hef he hei hh hc hs
  have hF := ty5 e.open_source.measurableSet hi
  apply hF.congr
  filter_upwards [] with c
  exact (g.kVv hf U hreg c e heU hef he hei
    hh.continuousOn ((subset_tsupport h).trans hs)).symm
include heU hef he hei hh hc hs in
theorem tyZ :
    (∫ x, h x * g.cV x (g.gradient f x) ∂g.e6) =
    ∫ c : ℝ, ∫ z, h (aai f U c z) ∂g.awL hf U hreg c := by
  have hi := g.ocL hf e hef he hei hh hc hs
  calc
    (∫ x, h x * g.cV x (g.gradient f x) ∂g.e6) =
        ∫ x in e.target, h x * g.cV x (g.gradient f x) ∂g.e6 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), zero_mul]
    _ = ∫ x in e.source,
        (h (e x) * g.cV (e x) (g.gradient f (e x))) *
          g.zR e x :=
      g.dki e he hei
        (hh.mul (g.cqP hf)).continuousOn
    _ = ∫ x in e.source, h (e x) * g.dlA e x := by
      apply setIntegral_congr_fun e.open_source.measurableSet
      intro x hx
      dsimp only
      rw [g.kVz hf e hef he hei hx]
      ring
    _ = ∫ c : ℝ, ∫ y in aJs c ⁻¹' e.source,
        h (e (aJs c y)) * g.dlA e (aJs c y) :=
      ty6 e.open_source.measurableSet hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with c
      exact (g.kVv hf U hreg c e heU hef he hei
        hh.continuousOn ((subset_tsupport h).trans hs)).symm
end PoincareMT.RiemannianMetric
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : RiemannianMetric n M) {f : M → ℝ}
  (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
def ahS : Opens M :=
  ⟨{x | 0 < g.cV x (g.gradient f x)},
    isOpen_lt continuous_const (g.cqP hf)⟩
@[simp] theorem cx4 (x : M) :
    x ∈ g.ahS hf ↔ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 :=
  g.b8S f x
theorem atu (x : M) (hx : x ∈ g.ahS hf) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 :=
  (g.cx4 hf x).mp hx
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 600000 in
theorem PoincareMT.RiemannianMetric.sxm
    {m k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 1) + k))) M]
    [IsManifold (𝓡 ((m + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((m + 1) + k) M)
    (f : Fin (k + 1) → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (U : Opens M)
    (hprefix : ∀ x ∈ U, Surjective
      (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ)
        (fun y (i : Fin k) => f i.castSucc y) x))
    (kL : ∀ x ∈ U, Surjective
      (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (fun y i => f i y) x)) :
    let P := fun y (i : Fin k) => f i.castSucc y
    let hP : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
      contMDiff_pi_space.mpr (fun i => hf i.castSucc)
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
      (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
    letI (c : Fin k → ℝ) := ajb (m := m + 1) hP U hprefix c
    letI (c : Fin k → ℝ) := akU (m := m + 1) hP U hprefix c
    (∀ c : Fin k → ℝ, ∀ x : afj P U c,
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ)
        (f (Fin.last k) ∘ abe P U c) x ≠ 0) →
    ∀ c : Fin (k + 1) → ℝ,
      let cP := fun i : Fin k => c i.castSucc
      let gP := g.aoz hP U hprefix cP
      let φ := f (Fin.last k) ∘ abe P U cP
      let hφ := (hf (Fin.last k)).comp (aF1 (m := m + 1) hP U hprefix cP)
      ∃ oW : ∀ x : afj P U cP, mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) φ x ≠ 0,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := ahu hφ ⊤ (fun x _ => oW x) m (c (Fin.last k))
        letI := alx hφ ⊤ (fun x _ => oW x) m (c (Fin.last k))
        let cea := gP.arI hφ ⊤ (fun x _ => oW x) (c (Fin.last k))
        let F := fun y i => f i y
        let hF : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F :=
          contMDiff_pi_space.mpr hf
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
          m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
        letI := ajb (m := m) hF U kL c
        letI := akU (m := m) hF U kL c
        let c7l := PoincareMT.RiemannianMetric.Induced.aOU g
          (abe F U c) (aF1 (m := m) hF U kL c)
          (bRL (m := m) hF U kL c)
        ∃ e : akZ φ ⊤ (c (Fin.last k)) ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj F U c,
          (∀ x, abe F U c (e x) =
            abe P U cP (aai φ ⊤ (c (Fin.last k)) x)) ∧
          ∀ x y, PoincareMT.RiemannianMetric.edist c7l (e x) (e y) = cea.edist x y := by
  classical
  let P := fun y (i : Fin k) => f i.castSucc y
  let hP : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
    contMDiff_pi_space.mpr (fun i => hf i.castSucc)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
    (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let (c : Fin k → ℝ) := ajb (m := m + 1) hP U hprefix c
  let (c : Fin k → ℝ) := akU (m := m + 1) hP U hprefix c
  dsimp only
  intro hlast c
  let F := fun y i => f i y
  let hF : ContMDiff (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F :=
    contMDiff_pi_space.mpr hf
  let joint := fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ)
    (f (Fin.last k) y) (P y)
  obtain ⟨aox, a3K, hiter⟩ :=
    g.kGq hP (hf (Fin.last k)) U hprefix hlast
  let cP := fun i : Fin k => c i.castSucc
  let t := c (Fin.last k)
  let gP := g.aoz hP U hprefix cP
  let φ := f (Fin.last k) ∘ abe P U cP
  let hφ := (hf (Fin.last k)).comp (aF1 (m := m + 1) hP U hprefix cP)
  obtain ⟨oW, z4⟩ := hiter cP t
  refine ⟨oW, ?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hφ ⊤ (fun x _ => oW x) m t
  let := alx hφ ⊤ (fun x _ => oW x) m t
  let cea := gP.arI hφ ⊤ (fun x _ => oW x) t
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 1) + k))) =
    m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let := ajb (m := m) a3K U aox (Fin.cons t cP)
  let := akU (m := m) a3K U aox (Fin.cons t cP)
  let := ajb (m := m) hF U kL c
  let := akU (m := m) hF U kL c
  let c7l := PoincareMT.RiemannianMetric.Induced.aOU g
    (abe F U c) (aF1 (m := m) hF U kL c)
    (bRL (m := m) hF U kL c)
  obtain ⟨e₁, he₁, _, _⟩ := z4
  have heq : ∀ x, (x ∈ U ∧ joint x = Fin.cons t cP) ↔ (x ∈ U ∧ F x = c) := by
    intro x
    apply and_congr_right
    intro _
    constructor
    · intro he
      apply funext
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact congrFun he 0
      · exact congrFun he i.succ
    · intro he
      change Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (F x (Fin.last k)) (fun i => F x i.castSucc) =
        Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (c (Fin.last k)) (fun i => c i.castSucc)
      rw [he]
  let e₂ := eG4 (m := m) a3K hF aox kL heq
  let e := e₁.trans e₂
  have aEL (x : akZ φ ⊤ t) :
      abe F U c (e x) = abe P U cP (aai φ ⊤ t x) := by
    change abe joint U (Fin.cons t cP) (e₁.toEquiv x) = _
    rw [he₁]
    rfl
  have d7 : ∀ (x : akZ φ ⊤ t) (v w : TangentSpace (𝓡 m) x),
      cea.inner x v w = c7l.inner (e x)
        (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w) := by
    intro x v w
    have hcomp : abe F U c ∘ e =
        abe P U cP ∘ aai φ ⊤ t := funext aEL
    have hd : (mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe F U c ∘ e) x :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin ((m + 1) + k))) =
      mfderiv (𝓡 m) (𝓡 ((m + 1) + k))
        (abe P U cP ∘ aai φ ⊤ t) x := by rw [hcomp]
    rw [mfderiv_comp x
      ((aF1 (m := m) hF U kL c _).mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiable (by simp) x),
      mfderiv_comp x
        ((aF1 (m := m + 1) hP U hprefix cP _).mdifferentiableAt (by simp))
        ((aTb hφ ⊤ (fun x _ => oW x) m t x).mdifferentiableAt (by simp))] at hd
    have hdv := congrArg (fun A => A v) hd
    have hdw := congrArg (fun A => A w) hd
    change g.inner (abe P U cP (aai φ ⊤ t x))
      (mfderiv (𝓡 (m + 1)) (𝓡 ((m + 1) + k)) (abe P U cP) _
        (mfderiv (𝓡 m) (𝓡 (m + 1)) (aai φ ⊤ t) x v))
      (mfderiv (𝓡 (m + 1)) (𝓡 ((m + 1) + k)) (abe P U cP) _
        (mfderiv (𝓡 m) (𝓡 (m + 1)) (aai φ ⊤ t) x w)) =
      g.inner (abe F U c (e x))
        (mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe F U c) _
          (mfderiv (𝓡 m) (𝓡 m) e x v))
        (mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe F U c) _
          (mfderiv (𝓡 m) (𝓡 m) e x w))
    change mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe F U c) _
      (mfderiv (𝓡 m) (𝓡 m) e x v) = _ at hdv
    change mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe F U c) _
      (mfderiv (𝓡 m) (𝓡 m) e x w) = _ at hdw
    rw [hdv, hdw, aEL]
    rfl
  exact ⟨e, aEL,
    PoincareMT.RiemannianMetric.dLZ cea c7l e d7⟩
end
end
section
open Filter
open scoped Topology ContDiff BigOperators
namespace PoincareMT.q6
local notation "E" => EuclideanSpace ℝ (Fin 2)
theorem jhf
    {φ : E → E} {z : E} (hφ : ContDiffAt ℝ 2 φ z)
    (hsurj : Function.Surjective (fderiv ℝ φ z))
    (hself : (fun q => inner ℝ
      (fderiv ℝ φ q (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (fderiv ℝ φ q (EuclideanSpace.basisFun (Fin 2) ℝ 0))) =ᶠ[𝓝 z]
      (fun q => inner ℝ (fderiv ℝ φ q (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (fderiv ℝ φ q (EuclideanSpace.basisFun (Fin 2) ℝ 1))))
    (horth : (fun q => inner ℝ
      (fderiv ℝ φ q (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (fderiv ℝ φ q (EuclideanSpace.basisFun (Fin 2) ℝ 1))) =ᶠ[𝓝 z] (fun _ => 0)) :
    fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.basisFun (Fin 2) ℝ 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let Y := fun q => fderiv ℝ φ q (e 0)
  let Z := fun q => fderiv ℝ φ q (e 1)
  let H := fderiv ℝ (fderiv ℝ φ) z
  have hd := hφ.fderiv_right (m := 1) (by norm_num)
  have hY : DifferentiableAt ℝ Y z := (hd.clm_apply contDiffAt_const).differentiableAt (by simp)
  have hZ : DifferentiableAt ℝ Z z := (hd.clm_apply contDiffAt_const).differentiableAt (by simp)
  have hsym : H (e 1) (e 0) = H (e 0) (e 1) :=
    (hφ.isSymmSndFDerivAt (by norm_num)).eq _ _
  have hlen (d : E) :
      2 * inner ℝ (fderiv ℝ Y z d) (Y z) =
        2 * inner ℝ (fderiv ℝ Z z d) (Z z) := by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L d) hself.fderiv_eq
    rw [fderiv_inner_apply ℝ hY hY, fderiv_inner_apply ℝ hZ hZ] at h
    rw [real_inner_comm (fderiv ℝ Y z d) (Y z),
      real_inner_comm (fderiv ℝ Z z d) (Z z)] at h
    linarith
  have nU2 (d : E) : inner ℝ (fderiv ℝ Y z d) (Z z) +
      inner ℝ (Y z) (fderiv ℝ Z z d) = 0 := by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L d) horth.fderiv_eq
    rw [fderiv_inner_apply ℝ hY hZ, fderiv_const_apply, zero_apply] at h
    linarith
  have hlen0 := hlen (e 0)
  have cOM := hlen (e 1)
  have jh3 := nU2 (e 0)
  have g9f := nU2 (e 1)
  dsimp only [Y, Z] at hlen0 cOM jh3 g9f
  simp only [ckt hφ] at hlen0 cOM jh3 g9f
  change 2 * inner ℝ (H (e 0) (e 0)) (Y z) =
    2 * inner ℝ (H (e 0) (e 1)) (Z z) at hlen0
  change 2 * inner ℝ (H (e 1) (e 0)) (Y z) =
    2 * inner ℝ (H (e 1) (e 1)) (Z z) at cOM
  change inner ℝ (H (e 0) (e 0)) (Z z) + inner ℝ (Y z) (H (e 0) (e 1)) = 0 at jh3
  change inner ℝ (H (e 1) (e 0)) (Z z) + inner ℝ (Y z) (H (e 1) (e 1)) = 0 at g9f
  rw [hsym] at cOM g9f
  rw [real_inner_comm (H (e 0) (e 1)) (Y z)] at jh3
  rw [real_inner_comm (H (e 1) (e 1)) (Y z)] at g9f
  let L := H (e 0) (e 0) + H (e 1) (e 1)
  have hLY : inner ℝ L (Y z) = 0 := by dsimp only [L]; rw [inner_add_left]; linarith
  have hLZ : inner ℝ L (Z z) = 0 := by dsimp only [L]; rw [inner_add_left]; linarith
  obtain ⟨v, hv⟩ := hsurj L
  have hv' : v = v 0 • e 0 + v 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]
  have hLL : inner ℝ L L = 0 := by
    calc
      _ = inner ℝ L (fderiv ℝ φ z v) := congrArg (inner ℝ L) hv.symm
      _ = 0 := by
        rw [hv', map_add, map_smul, map_smul, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hLY, hLZ]
        simp
  exact (inner_self_eq_zero.mp hLL : L = 0)
theorem kK1 {n : ℕ}
    {u : E → EuclideanSpace ℝ (Fin n)} {φ : E → E} {z : E}
    (Γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n))
    (hu : ContDiffAt ℝ 2 u (φ z)) (hφ : ContDiffAt ℝ 2 φ z)
    {a : ℝ} (ha : 0 < a)
    (acN : ∀ i j : Fin 2, inner ℝ
      (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
        a * (if i = j then 1 else 0))
    (ab7 : fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.basisFun (Fin 2) ℝ 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0)
    (hτ : let e := EuclideanSpace.basisFun (Fin 2) ℝ
      fderiv ℝ (fderiv ℝ u) (φ z) (e 0) (e 0) +
        fderiv ℝ (fderiv ℝ u) (φ z) (e 1) (e 1) +
        Γ (u (φ z)) (fderiv ℝ u (φ z) (e 0)) (fderiv ℝ u (φ z) (e 0)) +
        Γ (u (φ z)) (fderiv ℝ u (φ z) (e 1)) (fderiv ℝ u (φ z) (e 1)) = 0) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    fderiv ℝ (fderiv ℝ (u ∘ φ)) z (e 0) (e 0) +
      fderiv ℝ (fderiv ℝ (u ∘ φ)) z (e 1) (e 1) +
      Γ ((u ∘ φ) z) (fderiv ℝ (u ∘ φ) z (e 0)) (fderiv ℝ (u ∘ φ) z (e 0)) +
      Γ ((u ∘ φ) z) (fderiv ℝ (u ∘ φ) z (e 1)) (fderiv ℝ (u ∘ φ) z (e 1)) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let F := EuclideanSpace ℝ (Fin n)
  let L := fderiv ℝ u (φ z)
  let T := fderiv ℝ (fderiv ℝ u) (φ z) + (Γ (u (φ z))).bilinearComp L L
  let Q := fderiv ℝ φ z
  have hT : T (e 0) (e 0) + T (e 1) (e 1) = 0 := by
    simp only [T, add_apply, ContinuousLinearMap.bilinearComp_apply]
    convert hτ using 1
    abel
  have ht : T (Q (e 0)) (Q (e 0)) + T (Q (e 1)) (Q (e 1)) = 0 := by
    ext k
    let C := EuclideanSpace.proj (𝕜 := ℝ) k
    let B := ((ContinuousLinearMap.compL ℝ E F ℝ C).comp T).toBilinForm
    have hb := e9Y B e (fun i => Q (e i))
      (by simp) ha acN
    have hz := congrArg C hT
    simp only [map_add, map_zero] at hz
    change C (T (e 0) (e 0)) + C (T (e 1) (e 1)) = 0 at hz
    change C (T (Q (e 0)) (Q (e 0)) + T (Q (e 1)) (Q (e 1))) = 0
    rw [map_add]
    simpa only [Fin.sum_univ_two, B, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, hz, mul_zero] using hb
  dsimp only
  calc
    _ = (T (Q (e 0)) (Q (e 0)) + T (Q (e 1)) (Q (e 1))) +
        L (fderiv ℝ (fderiv ℝ φ) z (e 0) (e 0) +
          fderiv ℝ (fderiv ℝ φ) z (e 1) (e 1)) := by
      rw [dj9 hu hφ, dj9 hu hφ,
        fderiv_comp z (hu.differentiableAt (by simp)) (hφ.differentiableAt (by simp))]
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        T, L, Q, add_apply, ContinuousLinearMap.bilinearComp_apply, map_add]
      abel
    _ = 0 := by rw [ht, ab7, map_zero, add_zero]
end PoincareMT.q6
end
section
open Complex Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem g9e {u : ℂ → E} {z : ℂ} :
    amD (cYq n) u z = 0 ↔ fderiv ℝ u z = 0 := by
  rw [amD, sOS]
  constructor
  · rintro ⟨h₁, hI⟩
    ext w
    have hw : w = w.re • (1 : ℂ) + w.im • I := by
      simpa only [real_smul, mul_one] using w.re_add_im.symm
    rw [hw, map_add, map_smul, map_smul, h₁, hI]
    simp
  · intro h
    simp [h]
theorem sI5
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : ℂ → E} {O : Set ℂ}
    (hO : IsOpen O) (hu : ContDiffOn ℝ 2 u O)
    (hΓ : ∀ z ∈ O, ContDiffAt ℝ 1 Γ (u z))
    (hsym : ∀ z ∈ O, ∀ a b : E, Γ (u z) a b = Γ (u z) b a)
    (hτ : ∀ z ∈ O,
      ah8.aco Γ u (fun w => fderiv ℝ u w 1) 1 z +
        ah8.aco Γ u (fun w => fderiv ℝ u w I) I z = 0)
    {z : ℂ} (hz : z ∈ O) :
    (∀ᶠ w in 𝓝 z, fderiv ℝ u w = 0) ∨
      ∀ᶠ w in 𝓝[≠] z, fderiv ℝ u w ≠ 0 := by
  let A := kMc Γ u
  let W := amD (cYq n) u
  have fDQ (w : ℂ) (hw : w ∈ O) : ContDiffAt ℝ 2 u w :=
    hu.contDiffAt (hO.mem_nhds hw)
  have hA : ContDiffOn ℝ 1 A O := fun w hw =>
    (sOO (hΓ w hw) (fDQ w hw)).contDiffWithinAt
  have hW : ContDiffOn ℝ 1 W O := fun w hw =>
    (sOT _ (fDQ w hw)).contDiffWithinAt
  obtain ⟨r, P, hr, hrO, hP, jh2, aQg⟩ :=
    sOU hO hA hz
  have aTi (w : ℂ) (hw : w ∈ ball z r) : bbO W w = A w (W w) :=
    sOP (fDQ w (hrO hw))
      (hsym w (hrO hw)) (hτ w (hrO hw))
  have h := sOV isOpen_ball (mem_ball_self hr)
    hP.contDiffOn (hW.mono hrO) (fun w _ => jh2 w) aQg aTi
  simpa only [W, ne_eq, g9e] using h
end PoincareMT.q6
end
section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.q6
theorem sJd
    {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    [MetricSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f₀ : C(M, N)) :
    ∃ g : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g ∧ g.Homotopic f₀ := by
  classical
  obtain ⟨n, c, rho, margin, aby, hsupp, jD, hcover, hvalid⟩ :=
    M40.g80 (E := E) (F := F) f₀
  let W : Fin n → Set M := fun i => {x | (rho i : M → ℝ) =ᶠ[𝓝 x] 1}
  have hstep (i : Fin n) (f : C(M, N))
      (lZ : ∀ x, dist (f x) (f₀ x) < margin)
      (epsilon : ℝ) (hepsilon : 0 < epsilon) :
      ∃ g : C(M, N),
        (∀ x ∈ W i, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) ∧
        (∀ x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x →
          ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) ∧
        g.Homotopic f ∧ ∀ x, dist (g x) (f x) < epsilon := by
    apply sQf (chartAt E (c i)) (chartAt F (f₀ (c i)))
      contMDiffOn_chart contMDiffOn_chart contMDiffOn_chart_symm
      (rho i) (jD i) (fun _ => (rho i).mem_Icc) (isClosed_tsupport _).isCompact
      (hsupp i) f ?_ hepsilon
    exact hvalid f (fun x => by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff aby).mpr (lZ x)) i
  have hfinite : ∀ A : Finset (Fin n), ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ margin →
      ∃ g : C(M, N),
        (∀ i ∈ A, ∀ x ∈ W i, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) ∧
        g.Homotopic f₀ ∧ ∀ x, dist (g x) (f₀ x) < epsilon := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro epsilon hepsilon _
      exact ⟨f₀, by simp, .refl f₀, fun _ => by simpa using hepsilon⟩
    | @insert i A _ ih =>
      intro epsilon hepsilon kHL
      obtain ⟨f, buX, g81, dxI⟩ :=
        ih (epsilon / 2) (half_pos hepsilon) (by linarith)
      obtain ⟨g, bR6, en0, g9o, d3O⟩ := hstep i f
        (fun x => (dxI x).trans_le (by linarith)) (epsilon / 2) (half_pos hepsilon)
      refine ⟨g, ?_, g9o.trans g81, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact bR6 x hx
        · exact en0 x (buX j hj x hx)
      · intro x
        exact (dist_triangle (g x) (f x) (f₀ x)).trans_lt
          ((add_lt_add (d3O x) (dxI x)).trans_eq (add_halves epsilon))
  obtain ⟨g, hg, hhom, _⟩ := hfinite Finset.univ margin aby le_rfl
  refine ⟨g, ?_, hhom⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact hg i (Finset.mem_univ i) x hi
end PoincareMT.q6
end
section
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.q6
theorem nRU
    {E F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MetricSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f₀ : C(E, N)) {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hf : ∀ x, x ∉ K → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f₀ x) :
    ∃ g : C(E, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g ∧ EqOn g f₀ Oᶜ := by
  obtain ⟨n, c, rho, margin, aby, jD, d3J, hcompact, hsupport, hcover, hvalid⟩ :=
    sPm (F := F) f₀ hK hO hKO
  let W : Fin n → Set E := fun i => {x | rho i =ᶠ[𝓝 x] 1}
  have hW (x : E) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f₀ x ∨ ∃ i, x ∈ W i := by
    by_cases hx : x ∈ K
    · exact Or.inr (hcover x hx)
    · exact Or.inl (hf x hx)
  obtain ⟨g, hg, hEq, -⟩ := sPk W Oᶜ f₀ hW aby (by
    intro i f lZ epsilon hepsilon
    obtain ⟨g, d3O, sPn, en0, eIG⟩ :=
      sPo (chartAt F (c i)) contMDiffOn_chart
        contMDiffOn_chart_symm (rho i) (jD i) (d3J i) (hcompact i)
        f (hvalid f lZ i) hepsilon
    refine ⟨g, (fun x hx => (eIG x hx).of_le (by simp)), en0, ?_, d3O⟩
    intro x hx
    exact sPn x (fun hxs => hx (hsupport i hxs)))
  exact ⟨g, hg, hEq⟩
end PoincareMT.q6
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
theorem kJo {ι κ V : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis ι ℝ V) (A : MultilinearMap ℝ (fun _ : κ => V) ℝ)
    (v : κ → V) :
    (A v) ^ 2 ≤ (∑ p : κ → ι, (A (fun j => b (p j))) ^ 2) * ∏ j, ‖v j‖ ^ 2 := by
  classical
  have hexpand : A v = ∑ p : κ → ι,
      (∏ j, b.repr (v j) (p j)) * A (fun j => b (p j)) := by
    conv_lhs => rw [show v = (fun j => ∑ i, b.repr (v j) i • b i) by
      funext j
      exact (b.sum_repr (v j)).symm]
    rw [A.map_sum]
    simp only [A.map_smul_univ, smul_eq_mul]
  have dMA (j : κ) : (∑ i, (b.repr (v j) i) ^ 2) = ‖v j‖ ^ 2 := by
    simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      b.sum_sq_norm_inner_right (v j)
  have hcoeff : (∑ p : κ → ι, (∏ j, b.repr (v j) (p j)) ^ 2) = ∏ j, ‖v j‖ ^ 2 := by
    simp_rw [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun j i => (b.repr (v j) i) ^ 2)]
    simp_rw [dMA]
  rw [hexpand]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : κ → ι => ∏ j, b.repr (v j) (p j))
    (fun p : κ → ι => A (fun j => b (p j)))
  rw [hcoeff, mul_comm] at h
  exact h
theorem nQ4 {ι : Type*} [Fintype ι] {n : ℕ}
    (f : (Fin (n + 1) → ι) → ℝ) :
    (∑ p, f p) = ∑ a, ∑ q, f (Fin.cons a q) := by
  calc
    (∑ p, f p) = ∑ p : ι × (Fin n → ι), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).symm _ _
        (fun p => congrArg f (Fin.cons_self_tail p).symm)
    _ = _ := Fintype.sum_prod_type _
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
open aO
theorem nQ5 (D : aO g) (x : M)
    (u v : TangentSpace (𝓡 3) x) (huv : afl g x u v) :
    (D.jW x u v u v) ^ 2 ≤ (D.iQ x) ^ 2 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := D.ene x
  let b := g.orthonormalBasis x
  have hu : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact huv.1
  have hv : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact huv.2.1
  have h := kJo b A ![u, v, u, v]
  simp only [← hA, wX] at h
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, hu, hv, mul_one] at h
  have hsum : (∑ p : Fin 4 → Fin (Module.finrank ℝ (TangentSpace (𝓡 3) x)),
      (D.jW x (b (p 0)) (b (p 1)) (b (p 2)) (b (p 3))) ^ 2) =
      (D.iQ x) ^ 2 := by
    unfold iQ
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)))))]
    simp only [nQ4, Fin.cons_zero, Fintype.sum_unique]
    rfl
  rw [hsum] at h
  exact h
theorem nQ2 (D : aO g)
    (hRm : ∀ x : M, D.iQ x ≤ 1) : b4s D 0 := by
  apply sEU
  intro x u v huv
  have h := nQ5 D x u v huv
  have hn : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  nlinarith [hRm x]
end PoincareMT
end
section
open Bundle Manifold MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace PoincareMT
section
variable {M F : Type*} [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
theorem sFx (e : OpenPartialHomeomorph M F)
    (C : ℝ≥0) (hC : 1 < C) (a₀ : F) {R : ℝ}
    (htarget : Metric.ball a₀ R ⊆ e.target)
    (hinv : LipschitzOnWith C e.symm (Metric.ball a₀ R))
    (hfwd : LipschitzOnWith C e (e.symm '' Metric.ball a₀ R))
    (y : M) (hy : y ∈ e.source) (bHz : e y ∈ Metric.ball a₀ (R / 2))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2) :
    Measure.hausdorffMeasure (3 : ℝ) (Metric.ball (e y) (r / (C : ℝ))) ≤
      (C : ℝ≥0∞) ^ 3 * Measure.hausdorffMeasure (3 : ℝ)
        (Metric.eball y (ENNReal.ofReal r)) := by
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (zero_lt_one.trans hC)
  have aYC : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hC).ne'
  have hfrac : r / (C : ℝ) ≤ R / 2 :=
    (div_le_self hr.le (by exact_mod_cast hC.le)).trans hrR
  have hR : 0 < R := by linarith
  have enp : e y ∈ Metric.ball a₀ R :=
    (Metric.ball_subset_ball (by linarith : R / 2 ≤ R)) bHz
  have hsub : Metric.ball (e y) (r / (C : ℝ)) ⊆ Metric.ball a₀ R := by
    intro a ha
    change dist a a₀ < R
    have hdist := dist_triangle a (e y) a₀
    have ha' : dist a (e y) < r / (C : ℝ) := ha
    have hy' : dist (e y) a₀ < R / 2 := bHz
    linarith
  let s := e.symm '' Metric.ball (e y) (r / (C : ℝ))
  have hs : s ⊆ e.symm '' Metric.ball a₀ R := image_mono hsub
  have d7 : s ⊆ Metric.eball y (ENNReal.ofReal r) := by
    rintro _ ⟨a, ha, rfl⟩
    have hd := hinv (hsub ha) enp
    rw [e.left_inv hy] at hd
    have jU : edist a (e y) < ENNReal.ofReal (r / (C : ℝ)) := edist_lt_ofReal.mpr ha
    apply hd.trans_lt
    have hmul := ENNReal.mul_lt_mul_right aYC ENNReal.coe_ne_top jU
    have hcancel : (C : ℝ≥0∞) * (ENNReal.ofReal r / (C : ℝ≥0∞)) =
        ENNReal.ofReal r := ENNReal.mul_div_cancel aYC ENNReal.coe_ne_top
    rw [ENNReal.ofReal_div_of_pos hC0, ENNReal.ofReal_coe_nnreal] at hmul
    rw [hcancel] at hmul
    exact hmul
  have himage : Metric.ball (e y) (r / (C : ℝ)) ⊆ e '' s := by
    intro a ha
    exact ⟨e.symm a, ⟨a, ha, rfl⟩, e.right_inv (htarget (hsub ha))⟩
  have aE4 := sFy e C s (e y) (r / (C : ℝ))
    (hfwd.mono hs) himage
  exact aE4.trans (mul_le_mul_right (measure_mono d7) _)
theorem sFz (e : OpenPartialHomeomorph M F)
    (iso : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (C : ℝ≥0) (hC : 1 < C) (hC6 : (C : ℝ≥0∞) ^ 6 ≤ 2) (a₀ : F) {R : ℝ}
    (htarget : Metric.ball a₀ R ⊆ e.target)
    (hinv : LipschitzOnWith C e.symm (Metric.ball a₀ R))
    (hfwd : LipschitzOnWith C e (e.symm '' Metric.ball a₀ R))
    (y : M) (hy : y ∈ e.source) (bHz : e y ∈ Metric.ball a₀ (R / 2))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2) :
    (a3R / 2) * ENNReal.ofReal r ^ 3 ≤
      enk * Measure.hausdorffMeasure (3 : ℝ)
        (Metric.eball y (ENNReal.ofReal r)) := by
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (zero_lt_one.trans hC)
  have aYC : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hC).ne'
  have aE4 := sFx e C hC a₀ htarget hinv hfwd
    y hy bHz hr hrR
  let μ := enk * Measure.hausdorffMeasure (3 : ℝ)
    (Metric.eball y (ENNReal.ofReal r))
  have atI : a3R * ENNReal.ofReal (r / (C : ℝ)) ^ 3 ≤
      (C : ℝ≥0∞) ^ 3 * μ := by
    rw [← sFw iso (e y) (div_pos hr hC0)]
    calc
      _ ≤ enk * ((C : ℝ≥0∞) ^ 3 *
          Measure.hausdorffMeasure (3 : ℝ) (Metric.eball y (ENNReal.ofReal r))) :=
        mul_le_mul_right aE4 _
      _ = _ := by dsimp [μ]; ac_rfl
  rw [ENNReal.ofReal_div_of_pos hC0, ENNReal.ofReal_coe_nnreal,
    div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ← mul_div_assoc] at atI
  have htwo : a3R * ENNReal.ofReal r ^ 3 ≤ 2 * μ := by
    calc
      _ ≤ ((C : ℝ≥0∞) ^ 3 * μ) * (C : ℝ≥0∞) ^ 3 :=
        (ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ aYC))
          (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))).mp atI
      _ = (C : ℝ≥0∞) ^ 6 * μ := by
        rw [show (6 : ℕ) = 3 + 3 by norm_num, pow_add]
        ac_rfl
      _ ≤ 2 * μ := mul_le_mul_left hC6 μ
  have hquot : (a3R * ENNReal.ofReal r ^ 3) / 2 ≤ μ := by
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))).mpr
    simpa only [mul_comm] using htwo
  calc
    _ = (a3R * ENNReal.ofReal r ^ 3) / 2 := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ μ := hquot
end
universe u
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T3Space M]
theorem sFA (g : RiemannianMetric 3 M) (x : M) :
    ∃ r₀ > 0, ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (a3R / 2) * ENNReal.ofReal r ^ 3 ≤
        dj0 g (g.ball y r) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let F := TangentSpace (𝓡 3) x
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let C : ℝ≥0 := 11 / 10
  have hC : 1 < C := by norm_num [C]
  have hC6 : (C : ℝ≥0∞) ^ 6 ≤ 2 := by
    have h : C ^ 6 ≤ (2 : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      norm_num [C]
    exact_mod_cast h
  let b := (g.orthonormalBasis x).reindex (finCongr (g75 x))
  obtain ⟨e, R, hR, hxe, htarget, hinv, hfwd⟩ :=
    sFB (E := EuclideanSpace ℝ (Fin 3)) x C hC
  refine ⟨R / 2, half_pos hR, ?_⟩
  have iJ := (e.continuousAt hxe).preimage_mem_nhds (Metric.ball_mem_nhds (e x) (half_pos hR))
  filter_upwards [e.open_source.mem_nhds hxe, iJ] with y hy bHz
  intro r hr hrR
  have h := sFz e b.repr C hC hC6 (e x)
    htarget hinv hfwd y hy bHz hr hrR
  have kJQ : g.ball y r = Metric.eball y (ENNReal.ofReal r) := by
    ext z
    change riemannianEDist (𝓡 3) y z < ENNReal.ofReal r ↔
      edist z y < ENNReal.ofReal r
    rw [← IsRiemannianManifold.out (I := 𝓡 3), edist_comm]
  change _ ≤ (enk • g.cOu) (g.ball y r)
  rw [Measure.smul_apply, smul_eq_mul, kJQ]
  simpa only [RiemannianMetric.cOu] using h
theorem sEO [CompactSpace M]
    (g : RiemannianMetric 3 M) :
    ∃ r₀ > 0, ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (a3R / 2) * ENNReal.ofReal r ^ 3 ≤
        dj0 g (g.ball x r) := by
  classical
  choose R hR hbound using sFA g
  choose U hUsub hUopen hUmem using fun x => mem_nhds_iff.mp (hbound x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hUmem x⟩)
  refine ⟨s.fold min 1 R, (Finset.lt_fold_min (0 : ℝ)).mpr
    ⟨zero_lt_one, fun x _ => hR x⟩, ?_⟩
  intro x r hr hrR
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact hUsub y hxy r hr (hrR.trans
    ((Finset.fold_min_le (R y)).mpr (Or.inr ⟨y, hy, le_rfl⟩)))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter Set
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma kKq {ι : Type} (x : M)
    (b : Module.Basis ι ℝ (TangentSpace (𝓡 n) x)) :
    ∀ᶠ y in nhds x, ∃ c : Module.Basis ι ℝ (TangentSpace (𝓡 n) y),
      ∀ i, c i = FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i) y := by
  let E := EuclideanSpace ℝ (Fin n)
  let V := TangentSpace (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E V x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  let L := (e.continuousLinearEquivAt ℝ x hx).trans
    (e.continuousLinearEquivAt ℝ y hy).symm
  refine ⟨b.map L.toLinearEquiv, fun i => ?_⟩
  change (e.continuousLinearEquivAt ℝ y hy).symm
    ((e.continuousLinearEquivAt ℝ x hx) (b i)) = _
  rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq,
    Bundle.Trivialization.symmL_apply _ hy]
  rfl
theorem jgR (D : aO g)
    {F : ℝ × M → ℝ} {t : ℝ} {x : M}
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ g.inner p.2 (D.gradient (fun y ↦ F (p.1, y)) p.2)
        (D.gradient (fun y ↦ F (p.1, y)) p.2)) (t, x) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let e := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
  let G : ℝ × M → Matrix _ _ ℝ := fun p i j => g.inner p.2 (e i p.2) (e j p.2)
  have he (i) : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (T% (e i)) x := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) _ (b i)
  have hG (i j) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ G p i j) (t, x) := by
    have h := ((g.contMDiff x).clm_bundle_apply (he i)).clm_bundle_apply (he j)
    have hs : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ g.inner y (e i y) (e j y)) x := by
      simpa using (contMDiffAt_totalSpace.mp h).2
    exact hs.comp (t, x) (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)))
  have hGx : G (t, x) = 1 := by
    ext i j
    change g.inner x (e i x) (e j x) = _
    simp only [e, FiberBundle.extend_apply_self]
    exact b.inner_eq_ite i j
  have hi := Poincare.Manifold.d2r G (t, x) hG (by simp [hGx])
  have hd (i) := Poincare.Manifold.emB hF (he i)
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    ContMDiffAt.sum (t := Finset.univ) fun j _ => (hi i j).mul ((hd i).mul (hd j))
  apply hsum.congr_of_eventuallyEq
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (nhds (t, x)) (nhds x) := continuousAt_snd
  filter_upwards [hsnd.eventually (kKq x b.toBasis)] with p hp
  obtain ⟨c, hc⟩ := hp
  have h := kKr
    (mvfderiv (𝓡 n) (fun y ↦ F (p.1, y)) p.2).toLinearMap
    (D.gradient (fun y ↦ F (p.1, y)) p.2) c (g.orthonormalBasis p.2)
  change mvfderiv (𝓡 n) (fun y ↦ F (p.1, y)) p.2
      (D.gradient (fun y ↦ F (p.1, y)) p.2) =
    ∑ i, ∑ j, (Matrix.of (fun i j => g.inner p.2 (c i) (c j)))⁻¹ i j *
      (g.inner p.2 (D.gradient (fun y ↦ F (p.1, y)) p.2) (c i) *
        mvfderiv (𝓡 n) (fun y ↦ F (p.1, y)) p.2 (c j)) at h
  rw [← D.aha] at h
  simp only [hc, OrthonormalBasis.coe_toBasis] at h
  simp_rw [D.aha] at h
  rw [D.aha]
  exact h
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jgK (D D' : aO g) (f : M → ℝ) (x : M)
    (u v : TangentSpace (𝓡 n) x) :
    D.k8 f x u v = D'.k8 f x u v := by
  simp only [k8, axg, FiberBundle.extend_apply_self]
  rw [D.gmf D'
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v)]
theorem kKl (D D' : aO g) (f : M → ℝ) (x : M) :
    D.laplacian f x = D'.laplacian f x := by
  simp only [laplacian, D.jgK D']
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace CategoryTheory Opposite Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.gnQ
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem sV2
    (α : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] ℝ)
    (U : Opens (TopCat.of M)) (f : M → ℝ)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hd : ∀ x ∈ U, mvfderiv (𝓡 n) f x = α x)
    (y : M) (hy : y ∈ U) : Function.Surjective ((cYC α).germ U y hy) := by
  intro a
  obtain ⟨W, hyW, s, hs⟩ := (cYC α).exists_germ_eq a
  let c : ℝ := s.val ⟨y, hyW⟩ - f y
  have hshift : ∀ x ∈ U, mvfderiv (𝓡 n) (fun z => f z + c) x = α x := by
    intro x hx
    rw [mvfderiv_fun_add
      ((hf.contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))
      mdifferentiableAt_const, mvfderiv_const, add_zero, hd x hx]
  let t : (cYC α).obj (_root_.Opposite.op U) :=
    ⟨fun x => f x + c, nXy α U (fun x => f x + c)
      (hf.add contMDiffOn_const) hshift⟩
  refine ⟨t, (sV3 α hy hyW t s ?_).trans hs⟩
  change f y + (s.val ⟨y, hyW⟩ - f y) = s.val ⟨y, hyW⟩
  ring
theorem sV4
    {g : RiemannianMetric n M} (D : aO g)
    {V : (x : M) → TangentSpace (𝓡 n) x}
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ (x : M) (u : TangentSpace (𝓡 n) x), D.connection V x u = 0)
    (x : M) :
    ∃ U : Opens (TopCat.of M), x ∈ U ∧ ∀ y (hy : y ∈ U),
      Function.Bijective ((cYC (fun z => g.inner z (V z))).germ U y hy) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨W, f, hW, hxW, hf, _, hd⟩ := D.nXd hV aum x 0
  let U : Opens (TopCat.of M) := ⟨connectedComponentIn W x, hW.connectedComponentIn⟩
  have hUsub : (U : Set M) ⊆ W := connectedComponentIn_subset W x
  refine ⟨U, mem_connectedComponentIn hxW, fun y hy => ⟨?_, ?_⟩⟩
  · exact sV5 _ U isPreconnected_connectedComponentIn y hy
  · exact sV2 _ U f (hf.mono hUsub) (fun z hz => hd z (hUsub hz)) y hy
end PoincareMT.gnQ
namespace PoincareMT.aO
open gnQ
theorem sV6
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [SimplyConnectedSpace M] {g : RiemannianMetric n M}
    (D : aO g) {V : (x : M) → TangentSpace (𝓡 n) x}
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ (x : M) (u : TangentSpace (𝓡 n) x), D.connection V x u = 0)
    (p : M) (c : ℝ) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ f p = c ∧
      (∀ x, mvfderiv (𝓡 n) f x = g.inner x (V x)) ∧ D.gradient f = V := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let α := fun x => g.inner x (V x)
  obtain ⟨W, f, hW, hpW, hf, hfp, hd⟩ := D.nXd hV aum p c
  let U : Opens (TopCat.of M) := ⟨W, hW⟩
  let s : (cYC α).obj (_root_.Opposite.op U) :=
    ⟨fun x => f x, nXy α U f hf hd⟩
  obtain ⟨t, hts⟩ := Poincare.Topology.kIs
    (jja α) (sV4 D hV aum)
    p ((cYC α).germ U p hpW s)
  obtain ⟨ht, hdt⟩ := d24 α t.property
  refine ⟨bZN ⊤ t.val, contMDiffOn_univ.mp ht, ?_,
    fun x => hdt x (by trivial), ?_⟩
  · obtain ⟨O, hpO, _, _, heq⟩ := (cYC α).germ_eq p (by trivial) hpW t s hts
    have he := congrArg (fun a : (cYC α).obj (_root_.Opposite.op O) => a.val ⟨p, hpO⟩) heq
    rw [cyo ⊤ t.val (by trivial)]
    exact he.trans hfp
  · funext x
    rw [gradient, hdt x (by trivial)]
    exact (g.akx x).inverse_apply_self (V x)
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem s84 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∃ j : Fin B.interface.count, t ∈ Ioo (B.cut j.castSucc) (B.cut j.succ)) ∨
    (∃ i j : Fin B.interface.count, i.succ = j.castSucc ∧ t = B.cut i.succ) := by
  have hc : t ∈ ⋃ j : Fin B.interface.count, Icc (B.cut j.castSucc) (B.cut j.succ) := by
    rw [B.dkT]
    exact ⟨ht.1.le, ht.2.le⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hc
  by_cases hl : t = B.cut j.castSucc
  · have hjpos : 0 < j.val := by
      by_contra h
      have he : j.castSucc = 0 := Fin.ext (by change j.val = 0; omega)
      rw [hl, he, B.aJ7] at ht
      exact (lt_irrefl _ ht.1)
    let i : Fin B.interface.count := ⟨j.val - 1, by omega⟩
    have hij : i.succ = j.castSucc := Fin.ext (by dsimp [i]; omega)
    exact Or.inr ⟨i, j, hij, hij ▸ hl⟩
  by_cases hr : t = B.cut j.succ
  · have hjlt : j.val + 1 < B.interface.count := by
      by_contra h
      have he : j.succ = Fin.last B.interface.count :=
        Fin.ext (by change j.val + 1 = B.interface.count; omega)
      rw [hr, he, B.aId] at ht
      exact (lt_irrefl _ ht.2)
    let k : Fin B.interface.count := ⟨j.val + 1, hjlt⟩
    exact Or.inr ⟨j, k, Fin.ext rfl, hr⟩
  exact Or.inl ⟨j, lt_of_le_of_ne hj.1 (Ne.symm hl), lt_of_le_of_ne hj.2 hr⟩
end PoincareMT.Topology.Surface.ajc
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma tzS
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (W : Fin k → (y : M) → TangentSpace (𝓡 n) y)
    (Z : (y : M) → TangentSpace (𝓡 n) y) (x : M)
    (hW : ∀ i, MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (W i)) x)
    (hZ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Z) x)
    (b : TangentSpace (𝓡 n) x) (i : Fin k) :
    D.j7 T x
        (Fin.cons b (Function.update (fun j => W j x) i (Z x))) =
      mvfderiv (𝓡 n) (fun y => T y (Function.update (fun j => W j y) i (Z y))) x b -
        ∑ j, T x (Function.update (Function.update (fun l => W l x) i (Z x)) j
          (D.connection (Function.update W i Z j) x b)) := by
  classical
  have heval (y : M) : (fun j => Function.update W i Z j y) =
      Function.update (fun j => W j y) i (Z y) := by
    ext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  have h := D.ceT hT (Function.update W i Z) x
    (fun j => by by_cases h : j = i <;> simp [h, Function.update_of_ne, hW, hZ]) b
  simpa only [heval] using h
private lemma oc9
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T) (x : M)
    (a b : TangentSpace (𝓡 n) x) (v : Fin k → TangentSpace (𝓡 n) x) :
    let X := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a
    let Y := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) b
    let W := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i)
    let f := fun y => T y (fun i => W i y)
    let C := D.aiR
    D.j7 (D.j7 T) x
        (Fin.cons a (Fin.cons b v)) =
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (Y y)) x a -
        mvfderiv (𝓡 n) (fun y => ∑ i, T y
          (Function.update (fun j => W j y) i (C Y (W i) y))) x a -
        (mvfderiv (𝓡 n) f x (C X Y x) -
          ∑ i, T x (Function.update v i (D.connection (W i) x (C X Y x)))) -
        ∑ i, (mvfderiv (𝓡 n) (fun y => T y
            (Function.update (fun j => W j y) i (C X (W i) y))) x b -
          ∑ j, T x (Function.update (Function.update v i (C X (W i) x)) j
            (D.connection (Function.update W i (C X (W i)) j) x b))) := by
  classical
  dsimp only
  let X := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a
  let Y := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) b
  let W := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i)
  let f := fun y => T y (fun i => W i y)
  have hX := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) a
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) b
  have hW (i : Fin k) :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) (v i)
  have hTW := hT.ceh hW
  have hCW (i : Fin k) := D.aPr hY (hW i)
  have bCc (i : Fin k) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => T y (Function.update (fun j => W j y) i
        (D.aiR Y (W i) y))) x := by
    have h := hT.ceh (x := x) (X := Function.update W i
      (D.aiR Y (W i)))
      (fun j => by
        by_cases h : j = i
        · simpa only [h, Function.update_self] using hCW i
        · simpa only [Function.update_of_ne h] using hW j)
    convert h using 1
    funext y
    congr 1
    ext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  have heq : (fun y => D.j7 T y
      (Fin.cons (Y y) (fun i => W i y))) =ᶠ[𝓝 x]
      (fun y => mvfderiv (𝓡 n) f y (Y y) -
        ∑ i, T y (Function.update (fun j => W j y) i
          (D.aiR Y (W i) y))) := by
    have ae3 : ∀ᶠ y in 𝓝 x, ∀ i,
        MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (W i)) y :=
      Filter.eventually_all.mpr fun i => bHI (hW i)
    filter_upwards [ae3] with y hy
    exact D.ceT hT W y hy (Y y)
  have hderiv : mvfderiv (𝓡 n) (fun y => D.j7 T y
      (Fin.cons (Y y) (fun i => W i y))) x =
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (Y y) -
        ∑ i, T y (Function.update (fun j => W j y) i
          (D.aiR Y (W i) y))) x := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    congr 2
  have hsub := mvfderiv_fun_sub
    ((djV hTW hY).mdifferentiableAt (by simp))
    ((ContMDiffAt.sum (t := Finset.univ) fun i _ => bCc i).mdifferentiableAt (by simp))
  have fO := D.ceT hT W x
    (fun i => (hW i).mdifferentiableAt (by simp))
    (D.aiR X Y x)
  have aFt (i : Fin k) := D.tzS hT W
    (D.aiR X (W i)) x
    (fun j => (hW j).mdifferentiableAt (by simp))
    ((D.aPr hX (hW i)).mdifferentiableAt (by simp)) b i
  rw [j7]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
    Fin.update_cons_zero, ← Fin.cons_update]
  have hv (y : M) : (fun i : Fin (k + 1) => FiberBundle.extend (EuclideanSpace ℝ (Fin n))
      ((Fin.cons b v : Fin (k + 1) → TangentSpace (𝓡 n) x) i) y) =
      Fin.cons (Y y) (fun i => W i y) := by
    ext i
    cases i using Fin.cases <;> rfl
  simp_rw [hv]
  rw [hderiv, hsub]
  simp only [aiR, X, Y, W, FiberBundle.extend_apply_self]
    at fO aFt ⊢
  rw [fO]
  simp_rw [aFt]
  simp only [sub_apply]
  ring
theorem d40
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T) (x : M)
    (a b : TangentSpace (𝓡 n) x) (v : Fin k → TangentSpace (𝓡 n) x) :
    D.j7 (D.j7 T) x
        (Fin.cons a (Fin.cons b v)) -
      D.j7 (D.j7 T) x
        (Fin.cons b (Fin.cons a v)) =
      -∑ i, T x (Function.update v i (D.curvature x a b (v i))) := by
  classical
  let X := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) a
  let Y := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) b
  let W := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i)
  let f := fun y => T y (fun i => W i y)
  have hX := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) a
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) b
  have hW (i : Fin k) :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) (v i)
  have hcomm := Poincare.Manifold.VectorField.jed
    X Y x (hT.ceh hW)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have htors := D.cqV
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have hexpand := oc9 D hT x a b v
  have oda := oc9 D hT x b a v
  obtain ⟨A, hA⟩ := hT.1 x
  have hsum (p q : TangentSpace (𝓡 n) x) :
      mvfderiv (𝓡 n) (fun y => ∑ i, T y (Function.update (fun j => W j y) i
        (D.aiR
          (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) p) (W i) y))) x q =
      ∑ i, mvfderiv (𝓡 n) (fun y => T y (Function.update (fun j => W j y) i
        (D.aiR
          (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) p) (W i) y))) x q := by
    apply dMx
    intro i
    have hU := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) p
    have hCW := D.aPr hU (hW i)
    have h := hT.ceh (x := x) (X := Function.update W i
      (D.aiR (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) p) (W i)))
      (fun j => by
        by_cases h : j = i
        · simpa only [h, Function.update_self] using hCW
        · simpa only [Function.update_of_ne h] using hW j)
    convert h.mdifferentiableAt (by simp) using 1
    funext y
    congr 1
    ext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  let C := fun (p : TangentSpace (𝓡 n) x) (i : Fin k) => D.aiR
    (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) p) (W i)
  have aEM (p q : TangentSpace (𝓡 n) x) :
      (∑ i, ∑ j, T x (Function.update (Function.update v i (C p i x)) j
        (D.connection (Function.update W i (C p i) j) x q))) =
      ∑ i, ∑ j, A (Function.update (Function.update v i (C p i x)) j
        (if j = i then D.connection (C p i) x q else C q j x)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;>
      simp [h, Function.update_of_ne, hA, C, aiR]
  have hcancel := PoincareMT.tzT A v
    (fun i => C a i x) (fun i => C b i x)
    (fun i => D.connection (C a i) x b) (fun i => D.connection (C b i) x a)
  have kq (i : Fin k) :
      T x (Function.update v i (D.connection (W i) x
          (D.aiR X Y x))) -
        T x (Function.update v i (D.connection (W i) x
          (D.aiR Y X x))) +
        A (Function.update v i (D.connection (C a i) x b - D.connection (C b i) x a)) =
      -T x (Function.update v i (D.curvature x a b (v i))) := by
    simp only [hA, A.map_update_sub, curvature, abO,
      FiberBundle.extend_apply_self]
    rw [← htors]
    simp only [map_sub, A.map_update_sub, C, aiR,
      X, Y, W, FiberBundle.extend_apply_self]
    unfold aiR
    ring
  dsimp only at hexpand oda
  rw [hexpand, oda]
  rw [hsum b a, hsum a b]
  simp only [Finset.sum_sub_distrib]
  rw [aEM a b, aEM b a]
  have odb := congrArg (fun z : Fin k → ℝ => ∑ i, z i) (funext kq)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib] at odb
  rw [← htors, map_sub] at hcomm
  simp only [X, Y, FiberBundle.extend_apply_self] at hcomm
  linarith only [hcomm, hcancel, odb]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter Set
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma tAe
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (X : (y : M) → TangentSpace (𝓡 n) y)
    (Y : Fin k → (y : M) → TangentSpace (𝓡 n) y) (x : M)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (Y j)) x)
    (i : Fin k) :
    TensorialAt (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun Z => D.aHm T X (Function.update Y i Z) x) x := by
  classical
  choose A hA using hT.1
  have heval (Z : (y : M) → TangentSpace (𝓡 n) y) (y : M) :
      (fun j => Function.update Y i Z j y) =
        Function.update (fun j => Y j y) i (Z y) := by
    ext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  have hd (Z : (y : M) → TangentSpace (𝓡 n) y)
      (hZ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Z) x) :
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y => A y (Function.update (fun j => Y j y) i (Z y))) x := by
    simp_rw [← hA, ← heval]
    apply hT.hN6
    intro j
    by_cases h : j = i <;> simp [h, Function.update_of_ne, hY, hZ]
  have hexp (Z : (y : M) → TangentSpace (𝓡 n) y) :
      D.aHm T X (Function.update Y i Z) x =
        mvfderiv (𝓡 n)
          (fun y => A y (Function.update (fun j => Y j y) i (Z y))) x (X x) -
        A x (Function.update (fun j => Y j x) i (D.connection Z x (X x))) -
        ∑ j ∈ Finset.univ.erase i, A x
          (Function.update (Function.update (fun l => Y l x) j
            (D.connection (Y j) x (X x))) i (Z x)) := by
    unfold aHm
    simp_rw [heval, hA]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, Function.update_idem]
    have hs : (∑ j ∈ Finset.univ.erase i,
        A x (Function.update (Function.update (fun l => Y l x) i (Z x)) j
          (D.connection (Function.update Y i Z j) x (X x)))) =
        ∑ j ∈ Finset.univ.erase i, A x
          (Function.update (Function.update (fun l => Y l x) j
            (D.connection (Y j) x (X x))) i (Z x)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hji, Function.update_comm hji.symm]
    rw [hs]
    ring
  constructor
  · intro f Z hf hZ
    simp only [hexp, Pi.smul_apply', MultilinearMap.map_update_smul, smul_eq_mul]
    rw [mvfderiv_fun_mul hf (hd Z hZ),
      D.connection.isCovariantDerivativeOn.leibniz hZ hf]
    simp [MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  · intro Z W hZ hW
    simp only [hexp, Pi.add_apply, MultilinearMap.map_update_add]
    rw [mvfderiv_fun_add (hd Z hZ) (hd W hW),
      D.connection.isCovariantDerivativeOn.add hZ hW]
    simp [MultilinearMap.map_update_add, Finset.sum_add_distrib]
    ring
private lemma odm
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T) (x : M) (u : TangentSpace (𝓡 n) x)
    (v : Fin k → TangentSpace (𝓡 n) x) (i : Fin k) :
    ∃ L : TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ, ∀ z,
      D.j7 T x (Fin.cons u (Function.update v i z)) = L z := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let X := FiberBundle.extend E u
  let Y := fun j => FiberBundle.extend E (v j)
  let Φ := fun Z => D.aHm T X (Function.update Y i Z) x
  have hΦ : TensorialAt (𝓡 n) E Φ x :=
    tAe D hT X Y x
      (fun j => FiberBundle.mdifferentiableAt_extend (𝓡 n) E (v j)) i
  refine ⟨(TensorialAt.mkHom Φ x hΦ).toLinearMap, ?_⟩
  intro z
  change _ = Φ (FiberBundle.extend E z)
  rw [← D.ocX T x u]
  congr 1
  funext j
  by_cases h : j = i <;> simp [Y, E, h, Function.update_of_ne]
theorem a3P
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T) :
    vX (D.j7 T) := by
  classical
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hT.1 x
    let d : DecidableEq (Fin (k + 1)) := inferInstance
    refine ⟨{
      toFun := D.j7 T x
      map_update_add' := ?_
      map_update_smul' := ?_ }, fun _ => rfl⟩
    · intro d' v i a b
      cases Subsingleton.elim d' d
      rw [← Fin.cons_self_tail v]
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.update_cons_zero, j7,
          Fin.cons_zero, Fin.cons_succ, map_add, hA,
          MultilinearMap.map_update_add, Finset.sum_add_distrib]
        ring
      | succ i =>
        obtain ⟨L, hL⟩ := odm D hT x (v 0) (Fin.tail v) i
        simp only [← Fin.cons_update, hL, map_add]
    · intro d' v i c a
      cases Subsingleton.elim d' d
      rw [← Fin.cons_self_tail v]
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.update_cons_zero, j7,
          Fin.cons_zero, Fin.cons_succ, map_smul, hA,
          MultilinearMap.map_update_smul, smul_eq_mul, ← Finset.mul_sum]
        ring
      | succ i =>
        obtain ⟨L, hL⟩ := odm D hT x (v 0) (Fin.tail v) i
        simp only [← Fin.cons_update, hL, map_smul]
  · intro U hU X hX x hx
    have hOa (i : Fin (k + 1)) := (hX i x hx).contMDiffAt (hU.mem_nhds hx)
    have heval := hT.ceh (X := fun i => X i.succ) (fun i => hOa i.succ)
    have fO := djV heval (hOa 0)
    have hterm (i : Fin k) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => T y (Function.update (fun j => X j.succ y) i
          (D.connection (X i.succ) y (X 0 y)))) x := by
      have hi := D.aPr (hOa 0) (hOa i.succ)
      have h := hT.ceh (x := x)
        (X := Function.update (fun j => X j.succ) i
          (D.aiR (X 0) (X i.succ)))
        (fun j => by by_cases hj : j = i <;> simp [hj, Function.update_of_ne, hOa, hi])
      convert h using 1
      funext y
      congr 1
      funext j
      by_cases hj : j = i <;>
        simp [hj, Function.update_of_ne, aiR]
    have hsmooth := fO.sub (ContMDiffAt.sum (t := Finset.univ) fun i _ => hterm i)
    apply (hsmooth.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hU.mem_nhds hx] with y hy
    have hY (i : Fin k) := ((hX i.succ y hy).contMDiffAt
      (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hcons : Fin.cons (X 0 y) (fun i => X i.succ y) = (fun i => X i y) := by
      ext i
      cases i using Fin.cases <;> rfl
    simpa only [hcons] using
      (D.ceT hT (fun i => X i.succ) y hY (X 0 y))
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators InnerProductSpace
namespace PoincareMT
def aei (E : Type*) [AddCommGroup E] [Module ℝ E] (k : ℕ) :=
  MultilinearMap ℝ (fun _ : Fin k => E) ℝ
namespace aei
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
instance : AddCommGroup (aei E k) :=
  inferInstanceAs (AddCommGroup (MultilinearMap ℝ (fun _ : Fin k => E) ℝ))
instance : Module ℝ (aei E k) :=
  inferInstanceAs (Module ℝ (MultilinearMap ℝ (fun _ : Fin k => E) ℝ))
def toMultilinear : aei E k ≃ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin k => E) ℝ :=
  LinearEquiv.refl ℝ _
instance : CoeFun (aei E k) (fun _ => (Fin k → E) → ℝ) :=
  ⟨fun T => toMultilinear T⟩
@[simp] lemma toMultilinear_apply (T : aei E k) (v : Fin k → E) :
    toMultilinear T v = T v := rfl
@[ext] lemma ext {T S : aei E k} (h : ∀ v, T v = S v) : T = S :=
  toMultilinear.injective (MultilinearMap.ext h)
@[simp] lemma add_apply (T S : aei E k) (v : Fin k → E) :
    (T + S) v = T v + S v := rfl
@[simp] lemma smul_apply (c : ℝ) (T : aei E k) (v : Fin k → E) :
    (c • T) v = c * T v := rfl
section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def components (k : ℕ) : aei E k →ₗ[ℝ]
    EuclideanSpace ℝ (Fin k → Fin (Module.finrank ℝ E)) where
  toFun T := WithLp.toLp 2 (fun a => T (fun i => stdOrthonormalBasis ℝ E (a i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma kVP (k : ℕ) : Function.Injective (components (E := E) k) := by
  intro T S h
  apply toMultilinear.injective
  apply Module.Basis.ext_multilinear (fun _ => (stdOrthonormalBasis ℝ E).toBasis)
  intro a
  exact congrArg (fun z : EuclideanSpace ℝ (Fin k → Fin (Module.finrank ℝ E)) => z a) h
noncomputable instance : NormedAddCommGroup (aei E k) :=
  NormedAddCommGroup.induced _ _ (components (E := E) k) (kVP k)
noncomputable instance : InnerProductSpace ℝ (aei E k) :=
  InnerProductSpace.induced (components (E := E) k)
instance : FiniteDimensional ℝ (aei E k) :=
  FiniteDimensional.of_injective (components (E := E) k) (kVP k)
instance : CompleteSpace (aei E k) := FiniteDimensional.complete ℝ _
theorem gqE {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T S : aei E k) :
    ⟪T, S⟫_ℝ = ∑ a : Fin k → ι, T (fun i => b (a i)) * S (fun i => b (a i)) := by
  change ⟪components k T, components k S⟫_ℝ = _
  rw [PiLp.inner_apply]
  simp only [components, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, conj_trivial]
  simpa only [mul_comm] using glC
    (toMultilinear T) (toMultilinear S) (stdOrthonormalBasis ℝ E) b
theorem odn {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : aei E k) :
    ‖T‖ = Real.sqrt (∑ a : Fin k → ι, (T (fun i => b (a i))) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg T), ← real_inner_self_eq_norm_sq, gqE b]
  simp only [pow_two]
end Hilbert
section Transport
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
noncomputable def joz (e : E ≃ₗᵢ[ℝ] F) (k : ℕ) :
    aei E k ≃ₗ[ℝ] aei F k :=
  toMultilinear.trans ((LinearEquiv.multilinearMapCongrLeft
    (fun _ : Fin k => e.symm.toLinearEquiv)).trans toMultilinear.symm)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma tAf (e : E ≃ₗᵢ[ℝ] F) (T : aei E k)
    (v : Fin k → F) : joz e k T v = T (fun i => e.symm (v i)) := rfl
lemma tAg (e : E ≃ₗᵢ[ℝ] F) (T S : aei E k) :
    ⟪joz e k T, joz e k S⟫_ℝ = ⟪T, S⟫_ℝ := by
  rw [gqE ((stdOrthonormalBasis ℝ E).map e),
    gqE (stdOrthonormalBasis ℝ E)]
  simp only [tAf, OrthonormalBasis.map_apply, e.symm_apply_apply]
noncomputable def transport (e : E ≃ₗᵢ[ℝ] F) (k : ℕ) :
    aei E k ≃ₗᵢ[ℝ] aei F k :=
  LinearEquiv.isometryOfInner (joz e k) (tAg e)
@[simp] lemma jox (e : E ≃ₗᵢ[ℝ] F) (T : aei E k)
    (v : Fin k → F) : transport e k T v = T (fun i => e.symm (v i)) := rfl
theorem tAb {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (e : E ≃ₗᵢ[ℝ] F)
    (N : aei E k) (T : aei F k) :
    ⟪transport e k N, T⟫_ℝ =
      ∑ a : Fin k → ι, N (fun i => b (a i)) * T (fun i => e (b (a i))) := by
  rw [gqE (b.map e)]
  simp only [jox, OrthonormalBasis.map_apply, e.symm_apply_apply]
end Transport
end aei
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
lemma gme {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M) {f : M → F} {x : M} (hx : x ∈ (extChartAt (𝓡 n) p).source)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) f x) (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) f x u =
      fderiv ℝ (f ∘ (extChartAt (𝓡 n) p).symm) (extChartAt (𝓡 n) p x)
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).continuousLinearMapAt
          ℝ x u) := by
  let e := extChartAt (𝓡 n) p
  have hxc : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source := by simpa using hx
  have hs : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (e x) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) (e.map_source hx)
    exact h.mdifferentiableAt (by simp)
  have hfc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) (f ∘ e.symm) (e x) := by
    apply MDifferentiableAt.comp (I' := 𝓡 n) (e x) _ hs
    simpa only [e.left_inv hx] using hf
  have heq : ((f ∘ e.symm) ∘ e) =ᶠ[𝓝 x] f := by
    filter_upwards [(extChartAt_source_mem_nhds' hx)] with y hy
    simp only [Function.comp_apply, e.left_inv hy]
  have hd := heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, F))
  have hc := mfderiv_comp_apply x hfc (mdifferentiableAt_extChartAt hxc) u
  change mvfderiv (𝓡 n) ((f ∘ e.symm) ∘ e) x u = _ at hc
  have hm : mvfderiv (𝓡 n) ((f ∘ e.symm) ∘ e) x = mvfderiv (𝓡 n) f x := by
    unfold mvfderiv
    rw [hd]
    congr 2
  rw [hm] at hc
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hxc]
  simp only [mvfderiv, mfderiv_eq_fderiv, e] at hc
  convert hc using 1 <;> rfl
lemma tAC
    (p : M) {Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).baseSet)
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x)
    (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (azr p Y) x u =
      fderiv ℝ (azr p Y ∘ (extChartAt (𝓡 n) p).symm)
        (extChartAt (𝓡 n) p x)
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).continuousLinearMapAt
          ℝ x u) := by
  apply gme p _ (joC p hx hY) u
  simpa using hx
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT
theorem fFe
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (A : MultilinearMap ℝ (fun _ : σ => E) ℝ)
    (b : OrthonormalBasis ι ℝ E) (v : σ → E) :
    |A v| ≤ Real.sqrt (∑ i : σ → ι, (A (fun r => b (i r))) ^ 2) *
      ∏ r, ‖v r‖ := by
  classical
  have hcoeff : (∑ i : σ → ι, (∏ r, b.toBasis.repr (v r) (i r)) ^ 2) =
      (∏ r, ‖v r‖) ^ 2 := by
    simp_rw [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun r i => (b.toBasis.repr (v r) i) ^ 2)]
    apply Finset.prod_congr rfl
    intro r _
    simp only [OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    exact b.sum_sq_inner_right (v r)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : σ → ι => ∏ r, b.toBasis.repr (v r) (i r))
    (fun i : σ → ι => A (fun r => b (i r)))
  have hexp := glF A b.toBasis v
  simp only [OrthonormalBasis.coe_toBasis] at hexp
  rw [← hexp, hcoeff] at hcs
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  nlinarith only [hcs]
section Manifold
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
theorem bSa
    (g : RiemannianMetric n M) {k : ℕ}
    (T : r6 n M k) (x : M)
    (A : MultilinearMap ℝ (fun _ : Fin k => TangentSpace (𝓡 n) x) ℝ)
    (hA : ∀ v, T x v = A v) (v : Fin k → TangentSpace (𝓡 n) x) :
    |T x v| ≤ g.acp T x * ∏ r, g.cV x (v r) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hnorm (q : TangentSpace (𝓡 n) x) : g.cV x q = ‖q‖ := by
    change Real.sqrt (inner ℝ q q) = ‖q‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg q)]
  have hN : g.acp T x =
      Real.sqrt (∑ i : Fin k → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
        (A (fun r => b (i r))) ^ 2) := by
    simp_rw [← hA]
    dsimp only [RiemannianMetric.acp]
  have h := fFe A b v
  rw [← hN] at h
  simpa [← hA, hnorm, Fin.prod_univ_succ, mul_assoc] using h
end Manifold
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT
def fck {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin (k + 2) => E) ℝ) (v : Fin k → E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => A (Fin.cons a (Fin.cons b v)))
    (fun a a' b => by
      change A.curryLeft (a + a') (Fin.cons b v) = _
      simp only [map_add, add_apply, MultilinearMap.curryLeft_apply])
    (fun c a b => by
      change A.curryLeft (c • a) (Fin.cons b v) = _
      simp only [map_smul, smul_apply, MultilinearMap.curryLeft_apply])
    (fun a b b' => by
      change (A.curryLeft a).curryLeft (b + b') v = _
      simp only [map_add, add_apply, MultilinearMap.curryLeft_apply])
    (fun c a b => by
      change (A.curryLeft a).curryLeft (c • b) v = _
      simp only [map_smul, smul_apply, MultilinearMap.curryLeft_apply])
@[simp]
lemma tzJ {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin (k + 2) => E) ℝ) (v : Fin k → E)
    (a b : E) : fck A v a b = A (Fin.cons a (Fin.cons b v)) := rfl
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
namespace RiemannianMetric
noncomputable def ak7 (g : RiemannianMetric n M) {k : ℕ}
    (T : r6 n M (k + 2)) : r6 n M k :=
  fun x v => ∑ i, T x (Fin.cons (g.orthonormalBasis x i)
    (Fin.cons (g.orthonormalBasis x i) v))
end RiemannianMetric
namespace aO
lemma cq1 (D : aO g) {k : ℕ}
    {T : r6 n M (k + 2)} (hT : vX T)
    (x : M) (u : TangentSpace (𝓡 n) x) (v : Fin k → TangentSpace (𝓡 n) x) :
    D.j7 (g.ak7 T) x (Fin.cons u v) =
      ∑ i, D.j7 T x
        (Fin.cons u (Fin.cons (g.orthonormalBasis x i)
          (Fin.cons (g.orthonormalBasis x i) v))) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let X := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b i)
  let V := fun i => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (v i)
  let S : r6 n M 2 :=
    fun y z => T y (Fin.cons (z 0) (Fin.cons (z 1) (fun i => V i y)))
  have hlin : ∀ᶠ y in nhds x, ∃ B : TangentSpace (𝓡 n) y →ₗ[ℝ]
      TangentSpace (𝓡 n) y →ₗ[ℝ] ℝ, ∀ a b, S y ![a, b] = B a b := by
    exact Filter.Eventually.of_forall fun y => by
      obtain ⟨A, hA⟩ := hT.1 y
      exact ⟨fck A (fun i => V i y), fun a b => hA _⟩
  have hS (i j) : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ))
      (fun y => S y ![X i y, X j y]) x := by
    convert (hT.contMDiffAt_extend x (Fin.cons (b i) (Fin.cons (b j) v))).mdifferentiableAt
      (by simp) using 1
    ext y
    dsimp only [S, Fin.cons_zero, Fin.cons_succ]
    congr 1
    ext a
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun a => ?_) a) a <;> rfl
  have htrace := kIR (g := g) S x hlin hS u
  have hsum := dMx (fun i y => S y ![X i y, X i y]) x u
    (fun i => hS i i)
  obtain ⟨A, hA⟩ := hT.1 x
  have hframe := kIS (fck A v) b
    (fun i => D.connection (X i) x u)
  have acN (i j) :
      mvfderiv (𝓡 n) (fun y => g.inner y (X i y) (X j y)) x u =
        inner ℝ (D.connection (X i) x u) (b j) +
          inner ℝ (b i) (D.connection (X j) x u) :=
    D.g7O x u (b i) (b j)
  simp only [tzJ, ← hA] at hframe
  change mvfderiv (𝓡 n) (fun y => ∑ i, S y ![g.orthonormalBasis y i,
      g.orthonormalBasis y i]) x u =
    mvfderiv (𝓡 n) (fun y => ∑ i, S y ![X i y, X i y]) x u -
      ∑ i, ∑ j, mvfderiv (𝓡 n) (fun y => g.inner y (X i y) (X j y)) x u *
        S x ![b i, b j] at htrace
  rw [hsum] at htrace
  simp only [acN] at htrace
  have hSV (i j) : S x ![b i, b j] = T x (Fin.cons (b i) (Fin.cons (b j) v)) := by
    simp [S, V]
  simp only [hSV] at htrace
  rw [← hframe] at htrace
  simp only [j7, Fin.cons_succ, Fin.cons_zero,
    RiemannianMetric.ak7]
  change mvfderiv (𝓡 n) (fun y => ∑ i, S y ![g.orthonormalBasis y i,
      g.orthonormalBasis y i]) x u -
    ∑ j, ∑ i, T x (Fin.cons (b i) (Fin.cons (b i)
      (Function.update v j (D.connection (V j) x u)))) = _
  rw [htrace]
  have hext (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) (y : M) :
      (fun j : Fin (k + 2) => FiberBundle.extend
      (E := (TangentSpace (𝓡 n) : M → Type _)) (EuclideanSpace ℝ (Fin n))
      ((Fin.cons (b i) (Fin.cons (b i) v) : Fin (k + 2) → TangentSpace (𝓡 n) x) j) y) =
      Fin.cons (X i y) (Fin.cons (X i y) (fun j => V j y)) := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> rfl
  simp only [← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, ← Fin.cons_update]
  simp_rw [show g.orthonormalBasis x = b from rfl, hext]
  rw [Finset.sum_comm (f := fun j i => T x
    (Fin.cons (b i) (Fin.cons (b i) (Function.update v j (D.connection (V j) x u)))))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [S, X, V, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
lemma jos (D : aO g)
    (hD : D.adt) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (u : TangentSpace (𝓡 n) x) (v : Fin k → TangentSpace (𝓡 n) x) :
    D.j7 (D.agS T) x (Fin.cons u v) =
      ∑ i, D.aaC T 3 x
        (Fin.cons u (Fin.cons (g.orthonormalBasis x i)
          (Fin.cons (g.orthonormalBasis x i) v))) := by
  exact D.cq1
    (hD.2.2.1 _ _ (hD.2.2.1 _ _ hT)) x u v
end aO
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
theorem ao8.oNN
    (h : ao8.{u} n) (S : ∀ t : ℝ, aFQ F t) :
    Nonempty (arj F S) := by
  classical
  exact ⟨⟨fun t ↦ (h.jAA (S t).Point (S t).abN).some⟩⟩
namespace arj
variable (D D' : arj F S)
theorem zrN (p : F.Point) (u v w z : F.Horizontal p) :
    byg D p u v w z = byg D' p u v w z := by
  exact (D.at1 (F.rW p)).bHY
    (D'.at1 (F.rW p)) _ _ _ _ _
theorem ql7 (p : F.Point) (u v : F.Horizontal p) :
    arB D p u v = arB D' p u v := by
  simp only [arB, aO.e4,
    (D.at1 (F.rW p)).bHY
      (D'.at1 (F.rW p))]
theorem jED (p : F.Point) :
    afA D p = afA D' p := by
  simp only [afA, aO.aF,
    aO.e4,
    (D.at1 (F.rW p)).bHY
      (D'.at1 (F.rW p))]
theorem jZD (p : F.Point) :
    bfH D p = bfH D' p := by
  exact (D.at1 (F.rW p)).dyg
    (D'.at1 (F.rW p)) _
theorem zrO (p : F.Point) :
    cKL D p = cKL D' p := by
  rw [cKL, cKL, D.jZD D']
theorem zrP :
    a0G D ↔ a0G D' := by
  simp only [a0G, D.ql7 D']
theorem zrM (h : ao8.{u} n)
    (p : F.Point) (u v : F.Horizontal p) :
    arB D p u v = arB D p v u := by
  let t := F.rW p
  let x := aOx S p
  let j := (S t).aoE x
  exact ((h.gxk (S t).Point (S t).abN
    (D.at1 t)).2.2.2.1 x (j.symm u) (j.symm v) 0 0).2.2.2
end arj
theorem ql0
    (V W : as6 F) (p : F.Point) :
    b6g F V W p =
      b6g F W V p := by
  have h : (fun q ↦ F.q8.inner q (V q) (W q)) =
      (fun q ↦ F.q8.inner q (W q) (V q)) :=
    funext fun q ↦ F.q8.symm q _ _
  unfold b6g
  rw [h, F.q8.symm p (bqL F V p) (W p),
    F.q8.symm p (V p) (bqL F W p)]
  ring
theorem zrL (p : F.Point) (u v : F.Horizontal p) :
    byf F p u v = byf F p v u :=
  ql0 _ _ p
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  {time : X → ℝ} {I : mO}
noncomputable def dGA (b : byX n X time I)
    (p : aYg b) : TangentSpace (gI n) p :=
  ((apO b.interval).apD p.1, 0)
theorem qlj (b : byX n X time I) :
    ContMDiff (gI n) 𝓘(ℝ) ∞ (fun q : aYg b ↦ q.1.val) := by
  let := aAo b.interval
  exact (apO b.interval).aBh.comp contMDiff_fst
theorem eeu (b : byX n X time I) :
    ContMDiff (gI n) (𝓡 n) ∞ (fun q : aYg b ↦ q.2.val) :=
  contMDiff_subtype_val.comp contMDiff_snd
theorem zp4 (b : byX n X time I) :
    ContMDiff (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun p : aYg b ↦ Bundle.TotalSpace.mk' (ahC n)
        (E := (TangentSpace (gI n) : aYg b → Type _)) p
        (dGA b p)) := by
  let := aAo b.interval
  let : IsManifold (𝓡∂ 1) ∞ b.interval.domain := f2p b.interval
  have ht : ContMDiff (gI n)
      ((𝓡∂ 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) ∞
      (fun p : aYg b ↦ Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1))
        (E := (TangentSpace (𝓡∂ 1) : (apO b.interval).Point → Type _))
        p.1 ((apO b.interval).apD p.1)) :=
    (apO b.interval).qkU.comp contMDiff_fst
  have hx : ContMDiff (gI n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : aYg b ↦ Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
        (E := (TangentSpace (𝓡 n) : b.wA → Type _)) p.2 0) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) : b.wA → Type _)).comp
      contMDiff_snd
  exact contMDiff_equivTangentBundleProd_symm.comp (ht.prodMk hx)
theorem mnQ (b : byX n X time I) (p : aYg b)
    (v : TangentSpace (gI n) p) :
    mfderiv (gI n) 𝓘(ℝ) (fun q : aYg b ↦ q.1.val) p v =
      (apO b.interval).aWs p.1 v.1 := by
  let := aAo b.interval
  change mfderiv (gI n) 𝓘(ℝ)
    (Subtype.val ∘ (Prod.fst : aYg b → (apO b.interval).Point)) p v = _
  rw [mfderiv_comp_apply p
    (((apO b.interval).aBh p.1).mdifferentiableAt (by simp))
    mdifferentiableAt_fst, mfderiv_fst]
  rfl
theorem qln (b : byX n X time I) (p : aYg b) :
    mfderiv (gI n) 𝓘(ℝ) (fun q : aYg b ↦ q.1.val) p
      (dGA b p) = 1 := by
  rw [mnQ]
  exact ((apO b.interval).aWs p.1).apply_symm_apply 1
theorem gNh (b : byX n X time I) (p : aYg b)
    (v : TangentSpace (gI n) p) :
    mfderiv (gI n) (𝓡 n) (fun q : aYg b ↦ q.2.val) p v = v.2 := by
  change mfderiv (gI n) (𝓡 n)
    (Subtype.val ∘ (Prod.snd : aYg b → b.wA)) p v = _
  rw [mfderiv_comp_apply p
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    mdifferentiableAt_snd, mfderiv_snd, cIN]
  rfl
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
universe u v w
open PoincareMT
namespace Poincare.l9.Realization.dGz
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {C : Type v} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin n)) C]
  [IsManifold (𝓡 n) ∞ C] (D : dGz.{u, v, w} F K C)
theorem qla (x : C) :
    ContMDiff (𝓡∂ 1) (gI n) ∞
      (fun t : (apO K).Point ↦ D.map (t, x)) :=
  D.agA.comp (contMDiff_id.prodMk contMDiff_const)
theorem zpI (t : (apO K).Point) (x : C) :
    mfderiv (𝓡∂ 1) (gI n) (fun s : (apO K).Point ↦ D.map (s, x)) t
      ((apO K).apD t) = F.ajt (D.map (t, x)) := by
  let := F.chartedSpace
  let := aAo K
  obtain ⟨b, hb⟩ := D.covers t
  let := aAo (D.interval b)
  let r : (apO (D.interval b)).Point := ⟨t.val, hb⟩
  let j := aGP (apO (D.interval b))
    (apO K) (D.subset b)
  have heq : (fun s ↦ D.map (s, x)) ∘ j =
      (fun s ↦ (D.cylinder b).tol9 (s, x)) := funext fun s ↦ D.map_eq b s x
  have hc := mfderiv_comp_apply r
    ((D.qla x (j r)).mdifferentiableAt (by simp))
    ((gNg (D.interval b) K (D.subset b) r).mdifferentiableAt (by simp))
    ((apO (D.interval b)).apD r)
  rw [heq, qld, (D.cylinder b).bqJ,
    ← D.map_eq b r x] at hc
  exact hc.symm
theorem zpJ (p : (apO K).Point × C) :
    Function.Injective (mfderiv (gI n) (gI n) D.map p) := by
  let := F.chartedSpace
  let := aAo K
  obtain ⟨b, hb⟩ := D.covers p.1
  let := aAo (D.interval b)
  let r : (apO (D.interval b)).Point × C := (⟨p.1.val, hb⟩, p.2)
  let j := Prod.map (aGP (apO (D.interval b))
    (apO K) (D.subset b)) (id : C → C)
  have heq : D.map ∘ j = (D.cylinder b).tol9 := funext fun q ↦ D.map_eq b q.1 q.2
  have l7S := (gNg (D.interval b) K (D.subset b)).prodMap
    (contMDiff_id (I := 𝓡 n) (M := C))
  have hc := mfderiv_comp r ((D.agA (j r)).mdifferentiableAt (by simp))
    ((l7S r).mdifferentiableAt (by simp))
  rw [heq] at hc
  have hp : j r = p := Prod.ext (Subtype.ext rfl) rfl
  suffices hi : Function.Injective
      (mfderiv (gI n) (gI n) D.map (j r)) from hp ▸ hi
  have hi : Function.Injective
      ((mfderiv (gI n) (gI n) D.map (j r)).comp
        (mfderiv (gI n) (gI n) j r)) := by
    rw [← hc]
    exact (D.cylinder b).b09 r
  have hj := zpQ (IM := 𝓡 n) K (D.interval b)
    (D.subset b) (D.j4A b) r
  intro v w hvw
  obtain ⟨v', rfl⟩ := hj v
  obtain ⟨w', rfl⟩ := hj w
  exact congrArg (mfderiv (gI n) (gI n) j r) (hi hvw)
end Poincare.l9.Realization.dGz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff Topology
universe u v w
open PoincareMT
namespace Poincare.l9.Realization.dGz
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {C : Type v} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin n)) C]
  [IsManifold (𝓡 n) ∞ C] (D : dGz.{u, v, w} F K C)
theorem zpH : IsEmbedding D.map := by
  classical
  let := F.chartedSpace
  choose V hVo hV using fun b ↦ isOpen_induced_iff.mp (D.j4A b)
  let U : D.index → TopologicalSpace.Opens F.Point := fun b ↦
    ⟨F.rW ⁻¹' V b, (hVo b).preimage F.bdJ.continuous⟩
  let j (b : D.index) := Prod.map
    (aGP (apO (D.interval b)) (apO K) (D.subset b))
    (id : C → C)
  apply isEmbedding_of_iSup_eq_top_of_preimage_subset_range D.map D.agA.continuous U
    (V := fun b ↦ (apO (D.interval b)).Point × C) (iV := j)
  · rintro _ ⟨p, rfl⟩
    obtain ⟨b, hb⟩ := D.covers p.1
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨b, ?_⟩
    change F.rW (D.map p) ∈ V b
    rw [D.mnN]
    change p.1 ∈ Subtype.val ⁻¹' V b
    rw [hV b]
    exact hb
  · intro b
    have hj := (mnO dV5 K (D.interval b) (D.subset b)).continuous
    exact hj.prodMap continuous_id
  · intro b p hp
    have ht : p.1.val ∈ V b := by
      change F.rW (D.map p) ∈ V b at hp
      rwa [D.mnN] at hp
    have hb : p.1.val ∈ (D.interval b).domain := by
      change p.1 ∈ {t : K.domain | t.val ∈ (D.interval b).domain}
      rw [← hV b]
      exact ht
    exact ⟨(⟨p.1.val, hb⟩, p.2), Prod.ext (Subtype.ext rfl) rfl⟩
  · intro b
    have heq : D.map ∘ j b = (D.cylinder b).tol9 :=
      funext fun p ↦ D.map_eq b p.1 p.2
    rw [heq]
    exact (D.cylinder b).embedding
end Poincare.l9.Realization.dGz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [TopologicalSpace X]
theorem zq1 (A : apE n X)
    (L : cCK A) (b : A.alS) (t : ℝ)
    (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (L.bUe b t ht) x) := by
  intro v w hvw
  apply sub_eq_zero.mp
  by_contra hne
  have hz : mfderiv (𝓡 n) (𝓡 n) (L.bUe b t ht) x (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have h := L.ahN b t ht x (v - w) (v - w)
  rw [hz, map_zero] at h
  exact (ne_of_gt ((A.box b).gKG t ht x.val x.property (v - w) hne)) h.symm
noncomputable def fqu (A : apE n X)
    (L : cCK A) (b : A.alS) (t : ℝ)
    (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofInjectiveEndo
    (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
      (mfderiv (𝓡 n) (𝓡 n) (L.bUe b t ht) x).toLinearMap)
    (zq1 A L b t ht x)).toContinuousLinearEquiv
theorem zq2 (A : apE n X)
    (L : cCK A) (b : A.alS) (t : ℝ)
    (ht : t ∈ (A.box b).interval.domain) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (dGB A L b t ht).symm
      (dGB A L b t ht).target := by
  intro p hp
  have heq : (dGB A L b t ht : (A.box b).wA → (L.slice t).carrier) =
      L.bUe b t ht := funext (j4O A L b t ht)
  apply ContMDiffAt.contMDiffWithinAt
  apply zpS (dGB A L b t ht) hp
    (by rw [heq]; exact L.gKD b t ht _)
    (fqu A L b t ht ((dGB A L b t ht).symm p))
  rw [heq]
  rfl
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
structure qmb
    (P : bJN R Q hQ a) : Prop where
  differentiable : ∀ (γ : ℝ → R.e9.Point) (J : Set ℝ) (s : ℝ),
    MDifferentiableWithinAt 𝓘(ℝ) (gI n) γ J (s / Q) →
    MDifferentiableWithinAt 𝓘(ℝ) (gI n)
      (show ℝ → P.realization.e9.Point from ccx Q γ)
      (cC6 Q J) s
  derivative : ∀ (γ : ℝ → R.e9.Point) (J : Set ℝ) (s : ℝ),
    UniqueDiffWithinAt ℝ J (s / Q) →
    MDifferentiableWithinAt 𝓘(ℝ) (gI n) γ J (s / Q) →
    (show ahC n from
      mfderivWithin 𝓘(ℝ) (gI n)
        (show ℝ → P.realization.e9.Point from ccx Q γ)
        (cC6 Q J) s (show TangentSpace 𝓘(ℝ) s from (1 : ℝ))) =
      (1 / Q : ℝ) • (mfderivWithin 𝓘(ℝ) (gI n) γ J (s / Q)
        (show TangentSpace 𝓘(ℝ) (s / Q) from (1 : ℝ)))
  zse : ∀ (γ : ℝ → R.e9.Point) (J : Set ℝ) (τ : ℝ),
    UniqueDiffWithinAt ℝ J τ →
    MDifferentiableWithinAt 𝓘(ℝ) (gI n) γ J τ →
    HasDerivWithinAt (fun s ↦ R.e9.rW (γ s)) (-1) J τ →
    (cC7 R.e9 γ J τ).val =
      mfderivWithin 𝓘(ℝ) (gI n) γ J τ
        (show TangentSpace 𝓘(ℝ) τ from (1 : ℝ)) + R.e9.ajt (γ τ)
  velocity : ∀ (γ : ℝ → R.e9.Point) (J : Set ℝ) (s : ℝ),
    UniqueDiffWithinAt ℝ J (s / Q) →
    MDifferentiableWithinAt 𝓘(ℝ) (gI n) γ J (s / Q) →
    cC7 P.realization.e9 (ccx Q γ)
      (cC6 Q J) s =
      (1 / Q : ℝ) • P.horizontal (γ (s / Q))
        (cC7 R.e9 γ J (s / Q))
  energy : ∀ (γ : ℝ → R.e9.Point) (J : Set ℝ) (s : ℝ),
    UniqueDiffWithinAt ℝ J (s / Q) →
    MDifferentiableWithinAt 𝓘(ℝ) (gI n) γ J (s / Q) →
    P.realization.e9.q8.inner (γ (s / Q))
      (cC7 P.realization.e9 (ccx Q γ)
        (cC6 Q J) s)
      (cC7 P.realization.e9 (ccx Q γ)
        (cC6 Q J) s) =
      R.e9.q8.inner (γ (s / Q))
        (cC7 R.e9 γ J (s / Q))
        (cC7 R.e9 γ J (s / Q)) / Q
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
theorem ztr {I J : mO} (h : I.domain = J.domain) :
    I = J := by
  cases I
  cases J
  cases h
  rfl
noncomputable def moy (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) : mO where
  domain := am6 Q a '' I.domain
  ordConnected := by
    let : I.domain.OrdConnected := I.ordConnected
    exact Set.ordConnected_image (bLZ Q hQ a).symm
  nontrivial := I.nontrivial.image (bLZ Q hQ a).symm.injective
theorem qmR (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) :
    alD Q hQ a (moy Q hQ a I) = I := by
  apply ztr
  change afw Q a '' (am6 Q a '' I.domain) = I.domain
  ext t
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hst⟩
    rw [cgv Q hQ a] at hst
    exact hst ▸ hs
  · intro ht
    exact ⟨am6 Q a t, ⟨t, ht, rfl⟩,
      cgv Q hQ a t⟩
theorem drO (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    Function.Surjective (alD Q hQ a) := by
  intro I
  exact ⟨moy Q hQ a I,
    qmR Q hQ a I⟩
theorem ztl (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    {B : Type u} (J : B → mO) :
    ∃ K : B → mO, (fun b ↦ alD Q hQ a (K b)) = J := by
  exact ⟨fun b ↦ moy Q hQ a (J b),
    funext (fun b ↦ qmR Q hQ a (J b))⟩
theorem qmS (T : a83)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) (K : mO)
    (s : ℝ) (hs : s ∈ (alD Q hQ a K).domain) :
    (bI2 T Q hQ a).diffeomorph K
      ⟨am6 Q a s, (a4i Q hQ a K s).1 hs⟩ = ⟨s, hs⟩ := by
  apply Subtype.ext
  exact cgv Q hQ a s
theorem ztm (T : a83)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) (K L : mO)
    (h : L.domain ⊆ K.domain)
    (h' : (alD Q hQ a L).domain ⊆ (alD Q hQ a K).domain)
    (s : (T.interval (alD Q hQ a L)).Point) :
    ((bI2 T Q hQ a).diffeomorph K).symm
      (aGP _ _ h' s) =
        aGP _ _ h
          (((bI2 T Q hQ a).diffeomorph L).symm s) := rfl
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem j4Z (K : mO)
    (e : bwn (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K)))
    (s : ℝ) (hs : s ∈ (alD Q hQ a K).domain) :
    (gNs K e).curve
      ⟨am6 Q a s, (a4i Q hQ a K s).1 hs⟩ =
        e.curve ⟨s, hs⟩ := by
  change e.curve ((bI2 R.oZ Q hQ a).diffeomorph K _) = _
  rw [qmS]
theorem iGw {C : Type v} [TopologicalSpace C]
    (K : mO)
    (e : a7V (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K)) C)
    (s : ℝ) (hs : s ∈ (alD Q hQ a K).domain) (x : C) :
    (eX4 K e).tol9
      (⟨am6 Q a s, (a4i Q hQ a K s).1 hs⟩, x) =
        e.tol9 (⟨s, hs⟩, x) := by
  change e.tol9
    ((bI2 R.oZ Q hQ a).diffeomorph K _, x) = _
  rw [qmS]
theorem ztn {C : Type v} [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (K : mO)
    (e : auf (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K)) C)
    (s : ℝ) (hs : s ∈ (alD Q hQ a K).domain) (x : C) :
    (fqx K e).tol9
      (⟨am6 Q a s, (a4i Q hQ a K s).1 hs⟩, x) =
        e.tol9 (⟨s, hs⟩, x) :=
  iGw K e.toa7V s hs x
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
  {P : bJN R Q hQ a}
structure mok (D : cvL.{u, v} P) : Prop where
  zsz : ∀ (K : mO)
    (γ : bwn R.e9 (R.oZ.interval K)),
    Set.range (D.cUh K γ).curve = Set.range γ.curve
  zsA : ∀ (C : Type v) [TopologicalSpace C] (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C),
    Set.range (D.b7i C K e).tol9 = Set.range e.tol9
  zsB : ∀ (C : Type v) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C),
    Set.range (D.ccz C K e).tol9 = Set.range e.tol9
  zsC : ∀ (C : Type v) [TopologicalSpace C] (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C)
    (t : (R.oZ.interval K).Point) (source : C → R.e9.Point),
    (D.b7i C K e).cvJ (P.bQr.diffeomorph K t) source ↔
      e.cvJ t source
  zsD : ∀ (C : Type v) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C)
    (t : (R.oZ.interval K).Point) (source : C → R.e9.Point),
    (D.ccz C K e).toa7V.cvJ
        (P.bQr.diffeomorph K t) source ↔
      e.toa7V.cvJ t source
  zsE : ∀ (K L : mO) (h : L.domain ⊆ K.domain)
    (γ : bwn R.e9 (R.oZ.interval K))
    (η : bwn R.e9 (R.oZ.interval L)),
    (∀ t : (R.oZ.interval L).Point,
      η.curve t = γ.curve (aGP
        (R.oZ.interval L) (R.oZ.interval K) h t)) →
    ∀ s : (R.oZ.interval (alD Q hQ a L)).Point,
      (D.cUh L η).curve s = (D.cUh K γ).curve
        (aGP
          (R.oZ.interval (alD Q hQ a L))
          (R.oZ.interval (alD Q hQ a K))
          (cRX Q hQ a L K h) s)
  iGh : ∀ (C : Type v) [TopologicalSpace C]
    (K L : mO) (h : L.domain ⊆ K.domain)
    (e : a7V R.e9 (R.oZ.interval K) C)
    (r : a7V R.e9 (R.oZ.interval L) C),
    (∀ (t : (R.oZ.interval L).Point) (x : C),
      r.tol9 (t, x) = e.tol9
        (aGP
          (R.oZ.interval L) (R.oZ.interval K) h t, x)) →
    ∀ (s : (R.oZ.interval (alD Q hQ a L)).Point) (x : C),
      (D.b7i C L r).tol9 (s, x) = (D.b7i C K e).tol9
        (aGP
          (R.oZ.interval (alD Q hQ a L))
          (R.oZ.interval (alD Q hQ a K))
          (cRX Q hQ a L K h) s, x)
  fgq : ∀ (C : Type v) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (K L : mO) (h : L.domain ⊆ K.domain)
    (e : auf R.e9 (R.oZ.interval K) C)
    (r : auf R.e9 (R.oZ.interval L) C),
    (∀ (t : (R.oZ.interval L).Point) (x : C),
      r.tol9 (t, x) = e.tol9
        (aGP
          (R.oZ.interval L) (R.oZ.interval K) h t, x)) →
    ∀ (s : (R.oZ.interval (alD Q hQ a L)).Point) (x : C),
      (D.ccz C L r).tol9 (s, x) = (D.ccz C K e).tol9
        (aGP
          (R.oZ.interval (alD Q hQ a L))
          (R.oZ.interval (alD Q hQ a K))
          (cRX Q hQ a L K h) s, x)
  iGi : ∀ (C C' : Type v)
    [TopologicalSpace C] [TopologicalSpace C'] (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C)
    (r : a7V R.e9 (R.oZ.interval K) C') (j : C' → C),
    (∀ (t : (R.oZ.interval K).Point) (x : C'),
      r.tol9 (t, x) = e.tol9 (t, j x)) →
    ∀ (s : (R.oZ.interval (alD Q hQ a K)).Point) (x : C'),
      (D.b7i C' K r).tol9 (s, x) = (D.b7i C K e).tol9 (s, j x)
  fgr : ∀ (C : Type v) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C)
    (U : TopologicalSpace.Opens C)
    (r : auf R.e9 (R.oZ.interval K) U),
    (∀ (t : (R.oZ.interval K).Point) (x : U),
      r.tol9 (t, x) = e.tol9 (t, x.val)) →
    ∀ (s : (R.oZ.interval (alD Q hQ a K)).Point) (x : U),
      (D.ccz U K r).tol9 (s, x) = (D.ccz C K e).tol9 (s, x.val)
  j4U : ∀ K L : mO,
    IsOpen {s : (alD Q hQ a K).domain |
        s.val ∈ (alD Q hQ a L).domain} ↔
      IsOpen {t : K.domain | t.val ∈ L.domain}
  j4V : ∀ (K : mO) (B : Type u) (J : B → mO),
    (∀ s : (alD Q hQ a K).domain,
      ∃ b : B, s.val ∈ (alD Q hQ a (J b)).domain) ↔
      ∀ t : K.domain, ∃ b : B, t.val ∈ (J b).domain
  iGj : ∀ (C : Type v) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (K : mO) (B : Type u) (J : B → mO)
    (h : ∀ b, (J b).domain ⊆ K.domain)
    (e : auf R.e9 (R.oZ.interval K) C)
    (dGx : ∀ b, auf R.e9
      (R.oZ.interval (J b)) C),
    (∀ (b : B) (t : (R.oZ.interval (J b)).Point) (x : C),
      e.tol9 (aGP
        (R.oZ.interval (J b)) (R.oZ.interval K) (h b) t, x) =
        (dGx b).tol9 (t, x)) →
    ∀ (b : B) (s : (R.oZ.interval (alD Q hQ a (J b))).Point) (x : C),
      (D.ccz C K e).tol9 (aGP
        (R.oZ.interval (alD Q hQ a (J b)))
        (R.oZ.interval (alD Q hQ a K))
        (cRX Q hQ a (J b) K (h b)) s, x) =
        (D.ccz C (J b) (dGx b)).tol9 (s, x)
  zsF : ∀ (K : mO)
    (γ : bwn R.e9 (R.oZ.interval K)),
    (D.cUh K γ).IsMaximal R.oZ ↔ γ.IsMaximal R.oZ
  zsG : ∀ (C : Type v) [TopologicalSpace C] (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C),
    (D.b7i C K e).IsMaximal R.oZ ↔ e.IsMaximal R.oZ
  zsH : ∀ (C : Type v) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C),
    Nonempty (aPa (D.ccz C K e))
  d7P : ∀ (C : Type v) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C)
    (g : aPa e) (h : aPa (D.ccz C K e))
    (s : (R.oZ.interval (alD Q hQ a K)).Point)
    (x : C) (u v : TangentSpace (𝓡 n) x),
    (h.metric s.val).inner x u v =
      Q * (g.metric (am6 Q a s.val)).inner x u v
end PoincareMT
end
section
open CategoryTheory
universe w
namespace Poincare.Topology
theorem zX5
    (X : TopCat.{w}) (n : ℕ) (x : X)
    (e : (ModuleCat.of ℤ (ULift.{w} ℤ) ⟶
      (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)) ≃+ ℤ)
    (hbij : Function.Bijective
      (bX4 (ModuleCat.of ℤ (ULift.{w} ℤ)) X n x)) :
    Nonempty (HomotopyGroup.Pi (n + 1) X x ≃* Multiplicative ℤ) := by
  classical
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let F := r5H R X n x
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      apply hbij.1
      exact congrArg Multiplicative.toAdd hab
    · intro y
      obtain ⟨z, hz⟩ := hbij.2 (Multiplicative.toAdd y)
      refine ⟨z, ?_⟩
      apply Multiplicative.ext
      exact hz
  exact ⟨(MulEquiv.ofBijective F hF).trans (AddEquiv.toMultiplicative e)⟩
end Poincare.Topology
end
section
noncomputable section
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Topology
private theorem z2M
    {X : Type*} [TopologicalSpace X] {K A B : Set X}
    (hK : IsClosed K) (l7 : closure (interior K) = K)
    (cW : (frontier K).Nonempty)
    (hcover : A ∪ B = (frontier K)ᶜ)
    (hFA : frontier K ⊆ closure A) (hFB : frontier K ⊆ closure B)
    (hA : A ⊆ interior K ∨ A ⊆ Kᶜ) (hB : B ⊆ interior K ∨ B ⊆ Kᶜ) :
    K = closure A ∨ K = closure B := by
  have kH {P Q : Set X} (hPQ : P ∪ Q = (frontier K)ᶜ)
      (hFP : frontier K ⊆ closure P) (hP : P ⊆ interior K) (hQ : Q ⊆ Kᶜ) :
      K = closure P := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxf : x ∈ frontier K
      · exact hFP hxf
      · rcases hPQ.superset hxf with hp | hq
        · exact subset_closure hp
        · exact (hQ hq hx).elim
    · exact closure_minimal (hP.trans interior_subset) hK
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · have myh : K = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hxf : x ∈ frontier K
      · exact hK.frontier_subset hxf
      · exact (hcover.superset hxf).elim
          (fun hx => interior_subset (hA hx)) (fun hx => interior_subset (hB hx))
    have : frontier K = ∅ := by rw [myh, frontier_univ]
    exact (not_nonempty_empty (this ▸ cW)).elim
  · exact Or.inl (kH hcover hFA hA hB)
  · exact Or.inr (kH ((union_comm B A).trans hcover) hFB hB hA)
  · have hi : interior K = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxf : x ∉ frontier K := fun hf => disjoint_left.mp disjoint_interior_frontier hx hf
      exact (hcover.superset hxf).elim
        (fun ha => hA ha (interior_subset hx)) (fun hb => hB hb (interior_subset hx))
    have hKe : K = ∅ := by rw [← l7, hi, closure_empty]
    have : frontier K = ∅ := by rw [hKe, frontier_empty]
    exact (not_nonempty_empty (this ▸ cW)).elim
end Poincare.Topology
namespace PoincareMT.bYr
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => vG
theorem z2N
    (b : OpenPartialHomeomorph E3 S3) (hbs : closedBall 0 1 ⊆ b.source)
    (hb : ContMDiffOn (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (hBB : Disjoint (b '' closedBall 0 1) (Neg.neg '' (b '' closedBall 0 1))) :
    IsConnected (b '' closedBall 0 1 ∪ Neg.neg '' (b '' closedBall 0 1))ᶜ := by
  obtain ⟨_, U, V, _, hU, hV, D, _⟩ :=
    Poincare.qCh b hbs hb hbi hBB
  let : SimplyConnectedSpace S3 := Poincare.Topology.dbA 1
  have hcU : IsConnected (U : Set S3) := by
    rw [hU]
    exact Poincare.Topology.Manifold.zt8 (n := 1)
      ((finite_singleton (-(b 0))).insert (b 0)).countable
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hcU
  have hrange : range (fun x : U => (D x : S3)) = (V : Set S3) := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact (D x).property
    · intro y hy
      obtain ⟨x, hx⟩ := D.surjective (⟨y, hy⟩ : V)
      exact ⟨x, congrArg Subtype.val hx⟩
  rw [← hV, ← hrange]
  exact isConnected_range (continuous_subtype_val.comp D.continuous)
theorem z2J
    {L : Set S3} (hL : IsClosed L) (l7 : closure (interior L) = L)
    (hneg : ∀ x : S3, -x ∈ L ↔ x ∈ L)
    (b : OpenPartialHomeomorph E3 S3) (hbs : closedBall 0 1 ⊆ b.source)
    (hb : ContMDiffOn (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (hBB : Disjoint (b '' closedBall 0 1) (Neg.neg '' (b '' closedBall 0 1)))
    (cW : frontier L = b '' sphere 0 1 ∪ Neg.neg '' (b '' sphere 0 1)) :
    L = b '' closedBall 0 1 ∪ Neg.neg '' (b '' closedBall 0 1) ∨
      L = a2a b := by
  let A := b '' ball 0 1
  let P := A ∪ Neg.neg '' A
  let W := (b '' closedBall 0 1 ∪ Neg.neg '' (b '' closedBall 0 1))ᶜ
  obtain ⟨hD, hiD, z2O, hfD⟩ := qCg b hbs hBB
  have bhB : frontier L = frontier (a2a b) := cW.trans hfD.symm
  have hcover : P ∪ W = (frontier L)ᶜ := by
    rw [bhB, hD.isClosed.frontier_eq, hiD]
    ext x
    simp only [P, W, A, a2a, mem_union, mem_compl_iff, mem_sdiff]
    tauto
  have hAo : IsOpen A :=
    b.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hbs)
  have hPo : IsOpen P := hAo.union ((Homeomorph.neg S3).isOpenMap _ hAo)
  have hcA : IsPreconnected A := isPreconnected_ball.image b
    (b.continuousOn.mono (ball_subset_closedBall.trans hbs))
  have hcW : IsPreconnected W :=
    (z2N b hbs hb hbi hBB).isPreconnected
  have atG {R : Set S3} (hcR : IsPreconnected R) (hR : R ⊆ (frontier L)ᶜ) :
      R ⊆ interior L ∨ R ⊆ Lᶜ := by
    apply hcR.subset_or_subset isOpen_interior hL.isOpen_compl
      (disjoint_left.mpr (fun x hx hn => hn (interior_subset hx)))
    intro x hx
    by_cases hxL : x ∈ L
    · left
      by_contra hxi
      exact hR hx (hL.frontier_eq.symm ▸ ⟨hxL, hxi⟩)
    · exact Or.inr hxL
  have gy4 : P ⊆ interior L ∨ P ⊆ Lᶜ := by
    rcases atG hcA (fun _ hx => hcover.subset (Or.inl (Or.inl hx))) with hAi | hAc
    · left
      apply interior_maximal _ hPo
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact interior_subset (hAi hx)
      · exact (hneg y).mpr (interior_subset (hAi hy))
    · right
      rintro x (hx | ⟨y, hy, rfl⟩) hxL
      · exact hAc hx hxL
      · exact hAc hy ((hneg y).mp hxL)
  have z2P := atG hcW (fun _ hx => hcover.subset (Or.inr hx))
  have qCr : closure W = a2a b := by
    change closure (b '' closedBall 0 1 ∪ Neg.neg '' (b '' closedBall 0 1))ᶜ = _
    rw [← hiD]
    exact z2O
  have ctP : closure A = b '' closedBall 0 1 := by
    have h := (b.fqD (D := ball (0 : E3) 1) isOpen_ball
      (by simpa only [closure_ball (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)] using
        isCompact_closedBall                     (0 : E3) 1)
      (by simpa only [closure_ball (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)] using hbs)).2.2.1
    simpa only [closure_ball (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)] using h
  have z2Q : closure P = b '' closedBall 0 1 ∪ Neg.neg '' (b '' closedBall 0 1) := by
    have hncl : Neg.neg '' closure A = closure (Neg.neg '' A) :=
      (Homeomorph.neg S3).image_closure A
    rw [closure_union, ← hncl, ctP]
  have hFne : (frontier L).Nonempty := by
    rw [cW]
    exact ⟨b (Poincare.Topology.by8 0 : aZ),
      Or.inl (mem_image_of_mem b (Poincare.Topology.by8 0).property)⟩
  have hFP : frontier L ⊆ closure P := by
    rw [bhB, a2a, frontier_compl]
    exact frontier_subset_closure
  have hFW : frontier L ⊆ closure W := by
    rw [qCr, bhB]
    exact hD.isClosed.frontier_subset
  rcases Poincare.Topology.z2M hL l7 hFne hcover
      hFP hFW gy4 z2P with h | h
  · exact Or.inl (h.trans z2Q)
  · exact Or.inr (h.trans qCr)
end PoincareMT.bYr
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace Filter Classical
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bYr
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => vG
section Transport
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  {p : akp} {A : Set M}
  (S : ata M p A)
theorem z2x
    (U V : Opens S3) (hU : (U : Set S3) = {x : S3 | Quotient.mk' x ≠ p})
    (hV : (V : Set S3) ⊆ {x : S3 | Quotient.mk' x ≠ p})
    (D : Diffeomorph (𝓡 3) (𝓡 3) U V ∞)
    (hneg : ∀ x y : U, (y : S3) = -(x : S3) → (D y : S3) = -(D x : S3)) :
    ∃ T : ata M p (S.cover '' (V : Set S3)),
      ∀ x : U, T.cover x = S.cover (D x) := by
  let f : S3 → M := fun x => if hx : x ∈ U then S.cover (D ⟨x, hx⟩) else S.cover x
  have hf (x : U) : f x = S.cover (D x) := dif_pos x.property
  have himage : f '' {x : S3 | Quotient.mk' x ≠ p} = S.cover '' (V : Set S3) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      let y : U := ⟨x, hU.superset hx⟩
      rw [hf y]
      exact mem_image_of_mem S.cover (D y).property
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := D.surjective (⟨x, hx⟩ : V)
      refine ⟨y, hU.subset y.property, ?_⟩
      rw [hf]
      exact congrArg S.cover (congrArg Subtype.val hy)
  have hanti (x : U) : -(x : S3) ∈ U := by
    apply hU.superset
    exact (bev.antipode ⟨x, hU.subset x.property⟩).property
  have hfibers (x y : S3) (hx : Quotient.mk' x ≠ p) (hy : Quotient.mk' y ≠ p) :
      f x = f y ↔ x = y ∨ x = -y := by
    let X : U := ⟨x, hU.superset hx⟩
    let Y : U := ⟨y, hU.superset hy⟩
    let myd : U := ⟨-y, hanti Y⟩
    have hDY : (D myd : S3) = -(D Y : S3) := hneg Y myd rfl
    rw [hf X, hf Y, S.fibers _ _ (hV (D X).property) (hV (D Y).property)]
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val (D.injective (Subtype.ext h)))
      · right
        exact congrArg Subtype.val (D.injective (Subtype.ext (h.trans hDY.symm)))
    · rintro (h | h)
      · exact Or.inl (congrArg (fun z : U => (D z : S3)) (Subtype.ext h))
      · right
        exact (congrArg (fun z : U => (D z : S3)) (show X = myd from Subtype.ext h)).trans hDY
  have csl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : U => f x) := by
    intro x
    have hDv := (D.isLocalDiffeomorph x).comp (𝓡 3) S3
      (Poincare.auM (𝓡 3) V (D x))
    have hcomp := hDv.comp (𝓡 3) M (S.aHq ⟨D x, hV (D x).property⟩)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall hf)
  have hlocal : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f
      {x : S3 | Quotient.mk' x ≠ p} := by
    intro x
    let y : U := ⟨x, hU.superset x.property⟩
    exact (Poincare.auM (𝓡 3) U y).of_comp (csl y)
  exact ⟨⟨f, himage, hfibers, hlocal⟩, hf⟩
end Transport
section z2y
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [T2Space M]
  {p : akp} {A : Set M}
  (S : ata M p A)
theorem qB6
    (a : S3) (ha : Quotient.mk' a = p)
    (b : OpenPartialHomeomorph E3 S3)
    (hbs : closedBall 0 1 ⊆ b.source)
    (hb : ContMDiffOn (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (hb0 : b 0 = a)
    (hBB : Disjoint (b '' closedBall 0 1) (Neg.neg '' (b '' closedBall 0 1))) :
    ∃ (δ : ℝ) (F : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ Poincare.dsH ∞)
      (T : ata M p
        (interior (S.cover '' a2a b))),
      0 < δ ∧ StrictMono (fun t => (F t : ℝ)) ∧
      (∀ t, δ ≤ t → (F t : ℝ) = t) ∧
      (∀ (q : aZ) (t : ℝ), t ≤ 0 →
        T.cover (b (Real.exp t • (q : E3))) = S.cover (b (Real.exp (F t : ℝ) • (q : E3)))) ∧
      (∀ (q : aZ) (t : ℝ), t ≤ 0 →
        T.cover (-b (Real.exp t • (q : E3))) = S.cover (-b (Real.exp (F t : ℝ) • (q : E3)))) ∧
      ∀ x : S3, Quotient.mk' x ≠ p →
        x ∉ b '' closedBall 0 (Real.exp δ) ∪ Neg.neg '' (b '' closedBall 0 (Real.exp δ)) →
        T.cover x = S.cover x := by
  obtain ⟨δ, U, V, hδ, hU, hV, D, F, hmono, arE, hneg, hrad, z2z, nT⟩ :=
    Poincare.qCh b hbs hb hbi hBB
  have aqI : {x : S3 | Quotient.mk' x ≠ p} = {b 0, -(b 0)}ᶜ := by
    rw [hb0, ← ha]
    ext x
    exact not_congr Quotient.eq
  have hVp : (V : Set S3) ⊆ {x : S3 | Quotient.mk' x ≠ p} := by
    intro x hx
    apply iJY a ha b hb0
    exact (compl_subset_compl.mpr
      (union_subset_union (image_mono ball_subset_closedBall)
        (image_mono (image_mono ball_subset_closedBall)))) (hV.subset hx)
  obtain ⟨T, hT⟩ := z2x S U V
    (hU.trans aqI.symm) hVp D hneg
  have hi : interior (S.cover '' a2a b) = S.cover '' (V : Set S3) := by
    rw [hV]
    exact (iJX S a ha b hbs hb0 hBB).2.1
  let T' : ata M p
      (interior (S.cover '' a2a b)) :=
    { T with image_eq := T.image_eq.trans hi.symm }
  have hpoint (q : aZ) (t : ℝ) (ht : t ≤ 0) :
      b (Real.exp t • (q : E3)) ∈ U := by
    have apn : Real.exp t • (q : E3) ∈ closedBall (0 : E3) 1 := by
      simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t), norm_eq_of_mem_sphere q, mul_one]
      exact Real.exp_le_one_iff.mpr ht
    have dTd : b (Real.exp t • (q : E3)) ∈ b '' closedBall (0 : E3) 1 :=
      mem_image_of_mem b apn
    apply hU.superset
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨?_, ?_⟩
    · intro h
      exact smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere q)
        (b.injOn (hbs apn) (hbs (by simp)) h)
    · intro h
      exact disjoint_left.mp hBB dTd
        ⟨b 0, mem_image_of_mem b (by simp), h.symm⟩
  have z2A (q : aZ) (t : ℝ) (ht : t ≤ 0) :
      -b (Real.exp t • (q : E3)) ∈ U := by
    apply (hU.trans aqI.symm).superset
    exact (bev.antipode
      ⟨_, (hU.trans aqI.symm).subset (hpoint q t ht)⟩).property
  refine ⟨δ, F, T', hδ, hmono, arE, ?_, ?_, ?_⟩
  · intro q t ht
    let x : U := ⟨b (Real.exp t • (q : E3)), hpoint q t ht⟩
    change T.cover x = _
    rw [hT x, hrad q t x (by linarith) rfl]
  · intro q t ht
    let x : U := ⟨-b (Real.exp t • (q : E3)), z2A q t ht⟩
    change T.cover x = _
    rw [hT x, z2z q t x (by linarith) rfl]
  · intro x hx hxK
    let y : U := ⟨x, (hU.trans aqI.symm).superset hx⟩
    change T.cover y = _
    rw [hT y, nT y hxK]
end z2y
end PoincareMT.bYr
end
end
section
noncomputable section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Topology.a41
theorem ac6j
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (S : dFB (M := M)) (x : aZ) :
    ∃ e : OpenPartialHomeomorph M (ULift.{u} (EuclideanSpace ℝ (Fin 2)) × ℝ),
      S.sphere x ∈ e.source ∧ e (S.sphere x) = 0 ∧
        ∀ y ∈ e.source, y ∈ Set.range S.sphere ↔ (e y).2 = 0 := by
  obtain ⟨e, hx, he, sO⟩ :=
    S.fZy.nmV (by simp) x
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₜ
      (ULift.{u} (EuclideanSpace ℝ (Fin 2)) × ℝ) :=
    Homeomorph.ulift.symm.prodCongr (Homeomorph.refl ℝ)
  refine ⟨e.transHomeomorph L, hx, ?_, sO⟩
  change L (e (S.sphere x)) = 0
  rw [he]
  rfl
end PoincareMT.Topology.a41
end
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Topology.a41
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
theorem ac5M (S : dFB (M := M)) :
    Dense (Set.range S.sphere)ᶜ := by
  apply S.fZy.ac5N
  simp
theorem ac5J [Nonempty M]
    (S : dFB (M := M)) :
    (Set.univ \ Set.range S.sphere).Nonempty := by
  simpa only [Set.compl_eq_univ_sdiff] using (ac5M S).nonempty
end PoincareMT.Topology.a41
end
section
open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff
universe u v w
namespace PoincareMT.Topology.a41
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
def rOz (S : dFB (M := M)) :
    C(ULift.{u} aZ, M) :=
  ⟨fun x => S.sphere x.down,
    S.fZy.isEmbedding.continuous.comp continuous_uliftDown⟩
theorem ac53
    (S : dFB (M := M)) :
    ∃ y : M, (rOz S).Homotopic (ContinuousMap.const _ y) := by
  obtain ⟨afe, y, ⟨H⟩⟩ := S.eOE
  exact ⟨y, ⟨H.compContinuousMap ⟨ULift.down, continuous_uliftDown⟩⟩⟩
theorem ac54
    (S : dFB (M := M)) :
    ∃ y : M, ContinuousMap.Homotopic
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.range S.sphere, M))
      (ContinuousMap.const _ y) := by
  classical
  obtain ⟨y, ⟨H⟩⟩ := ac53 S
  let e := S.fZy.isEmbedding.toHomeomorph
  let r : C(Set.range S.sphere, ULift.{u} aZ) :=
    ⟨fun x => ULift.up (e.symm x), continuous_uliftUp.comp e.symm.continuous⟩
  have hcomp : (rOz S).comp r =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.range S.sphere, M)) := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨y, ?_⟩
  rw [← hcomp]
  exact ⟨H.compContinuousMap r⟩
theorem ac55
    {C : Type v} [Category.{w} C] [Preadditive C] [Limits.HasCoproducts.{u} C]
    [CategoryWithHomology C] (R : C)
    (S : dFB (M := M)) (n : Nat) (hn : n ≠ 0) :
    ((singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.range S.sphere, M))) =
        0 := by
  obtain ⟨y, ⟨H⟩⟩ := ac54 S
  exact TopCat.Homotopy.ac52
    (f := TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.range S.sphere, M)))
    (y := y) H R n hn
end PoincareMT.Topology.a41
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure esr : Prop where
  separation :
    ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [ConnectedSpace M],
      Nonempty (ac5L (M := M))
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nJ
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
theorem cSp {x y : M} (hx : x ∈ C.carrier)
    (hy : y ∈ C.carrier) :
    C.connection.aF y < C.aan * C.connection.aF x := by
  obtain ⟨b, hb, hratio⟩ := C.aKj
  exact (hratio x hx y hy).trans_lt
    (mul_lt_mul_of_pos_right hb (C.ahx x hx))
theorem jWE :
    BddAbove (range (fun y : C.carrier => C.connection.aF y.val)) := by
  obtain ⟨x, hx⟩ := C.aA1
  refine ⟨C.aan * C.connection.aF x, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (C.cSp (C.aWy hx) y.property).le
theorem fke {x : M} (hx : x ∈ C.carrier) :
    C.connection.aF x ≤ aem g C.connection C.carrier := by
  exact le_csSup C.jWE ⟨⟨x, hx⟩, rfl⟩
theorem c1T : 0 < aem g C.connection C.carrier := by
  obtain ⟨x, hx⟩ := C.aA1
  exact (C.ahx x (C.aWy hx)).trans_le
    (C.fke (C.aWy hx))
theorem adr6 {x : M} (hx : x ∈ C.carrier) :
    aog g C.carrier <
      ENNReal.ofReal (C.aan * C.connection.aF x ^ (-1 / 2 : ℝ)) := by
  apply C.aPT.trans_le
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (C.ahx x hx) (C.fke hx) (by norm_num))
    C.axN.le
theorem rWm {B : ℝ} (hB : C.aan ≤ B)
    {x : M} (hx : x ∈ C.carrier) :
    aog g C.carrier <
      ENNReal.ofReal (B * C.connection.aF x ^ (-1 / 2 : ℝ)) := by
  apply (C.adr6 hx).trans_le
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (C.ahx x hx).le _))
theorem jK5 {B : ℝ} (hB : C.aan ≤ B)
    {x y : M} (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) :
    g.edist x y <
      ENNReal.ofReal (B * C.connection.aF x ^ (-1 / 2 : ℝ)) := by
  have hdiam : adk g C.carrier x y ≤ aog g C.carrier :=
    le_sSup ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  exact ((g.bqQ C.carrier x y).trans hdiam).trans_lt
    (C.rWm hB hx)
theorem pes [T2Space M] {B : ℝ} (hB : C.aan ≤ B)
    {x y : M} (hx : x ∈ C.carrier) (hy : y ∈ closure C.carrier) :
    g.edist x y ≤
      ENNReal.ofReal (B * C.connection.aF x ^ (-1 / 2 : ℝ)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  exact closure_minimal (fun z hz => (C.jK5 hB hx hz).le)
    (isClosed_le (continuous_const.edist continuous_id) continuous_const) hy
theorem adr7 {x : M} (hx : x ∈ C.carrier) :
    (C.aan * C.connection.aF x) ^ (-1 / 2 : ℝ) <
      C.j9.scale := by
  rw [C.j9.aye, C.baK]
  have hc := C.aoh
    (C.j9.abQ C.j9.aay)
  apply Real.rpow_lt_rpow_of_neg
    (C.ahx _ hc) (C.cSp hx hc)
  norm_num
theorem adr8 {x : M} (hx : x ∈ C.carrier) :
    (C.aan * C.connection.aF x) ^ (-1 / 2 : ℝ) <
      C.tZ.scale := by
  rw [C.tZ.aye, C.bq1]
  have hc := C.aEz
    (C.tZ.abQ C.tZ.aay)
  apply Real.rpow_lt_rpow_of_neg
    (C.ahx _ hc) (C.cSp hx hc)
  norm_num
theorem l5s {B : ℝ} (hB : C.aan ≤ B)
    {x : M} (hx : x ∈ C.carrier) :
    (B * C.connection.aF x) ^ (-1 / 2 : ℝ) < C.j9.scale ∧
      (B * C.connection.aF x) ^ (-1 / 2 : ℝ) < C.tZ.scale := by
  have hpow := Real.rpow_le_rpow_of_nonpos
    (mul_pos C.axN (C.ahx x hx))
    (mul_le_mul_of_nonneg_right hB (C.ahx x hx).le)
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  exact ⟨hpow.trans_lt (C.adr7 hx),
    hpow.trans_lt (C.adr8 hx)⟩
theorem adr9 (D : aO g) {B : ℝ}
    (hB : C.aan ≤ B) {x : M} (hx : x ∈ C.carrier) :
    aog g C.carrier <
        ENNReal.ofReal (B * D.aF x ^ (-1 / 2 : ℝ)) ∧
      (B * D.aF x) ^ (-1 / 2 : ℝ) < C.j9.scale ∧
      (B * D.aF x) ^ (-1 / 2 : ℝ) < C.tZ.scale := by
  rw [← C.connection.aMm D x]
  exact ⟨C.rWm hB hx,
    C.l5s hB hx⟩
end PoincareMT.nJ
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bMj
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem frO
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (Y : Opens M) (P : bMj Y)
    (hcompact : IsCompact (Y : Set M))
    (xO : ∃ x : M, (Y : Set M) = connectedComponent x) :
    Nonempty (aDp .boG (Y : Set M)) := by
  classical
  have hY : Nonempty Y := by
    obtain ⟨x, hx⟩ := xO
    exact ⟨⟨x, hx.symm.subset mem_connectedComponent⟩⟩
  let inv : M → Y := fun x => if hx : x ∈ Y then ⟨x, hx⟩ else Classical.choice hY
  have hinv (x : M) (hx : x ∈ Y) : (inv x : M) = x := by simp [inv, hx]
  have fOu : ContMDiffOn (𝓡 3) (𝓡 3) ∞ inv (Y : Set M) := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff Y inv (Y : Set M) x).mp
    apply contMDiffWithinAt_id.congr
    · intro y hy
      exact hinv y hy
    · exact hinv x hx
  let S : bvX .boG (Y : Set M) := {
    model := Y
    az6 := inferInstance
    aEV := inferInstance
    aKT := inferInstance
    aXi := P.homeomorph
    aZO := ⟨P⟩
    forward := Subtype.val
    inverse := inv
    cBp := fun x => x.property
    tA := hinv
    z7 := fun x => Subtype.ext (hinv x x.property)
    aa6 := contMDiff_subtype_val
    yF := fOu }
  exact S.frO hcompact xO
end PoincareMT.bMj
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bhy
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
def adsO
    {Q : Type u} [TopologicalSpace Q] [ChartedSpace E3 Q]
    (hcompact : IsCompact (univ : Set Q)) (hconnected : IsConnected (univ : Set Q))
    {p₁ p₂ : akp} {U V : Set Q}
    (S₁ : ata Q p₁ U)
    (S₂ : ata Q p₂ V)
    (hdisjoint : Disjoint U V)
    (c : OpenPartialHomeomorph e8 Q)
    (hc : ContMDiffOn CylModel (𝓡 3) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hU : ∀ y ∈ c.target, y ∈ U ↔ (c.symm y).2 < 0)
    (hV : ∀ y ∈ c.target, y ∈ V ↔ 0 < (c.symm y).2)
    (hcover : U ∪ V ∪ c '' (univ ×ˢ ({0} : Set ℝ)) = univ) :
    bhy Q := by
  let R : Diffeomorph CylModel CylModel e8 e8 ∞ := {
    toEquiv := (Equiv.refl aZ).prodCongr
      (Homeomorph.smulOfNeZero δ hδ.ne').toEquiv
    contMDiff_toFun := by
      change ContMDiff CylModel CylModel ∞ (fun z : e8 => (z.1, δ * z.2))
      exact contMDiff_fst.prodMk
        (((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => δ)).mul contDiff_id).contMDiff.comp contMDiff_snd)
    contMDiff_invFun := by
      change ContMDiff CylModel CylModel ∞ (fun z : e8 => (z.1, δ⁻¹ * z.2))
      exact contMDiff_fst.prodMk
        (((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => δ⁻¹)).mul contDiff_id).contMDiff.comp contMDiff_snd) }
  let e := R.toHomeomorph.toOpenPartialHomeomorph.trans c
  have heq (z : e8) : e z = c (z.1, δ * z.2) := rfl
  have abK (z : e8) (hz : z ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      (z.1, δ * z.2) ∈ c.source := by
    apply hsource
    refine ⟨mem_univ _, ?_, ?_⟩
    · nlinarith [hz.2.1]
    · nlinarith [hz.2.2]
  have hes : univ ×ˢ Ioo (-1 : ℝ) 1 ⊆ e.source :=
    fun z hz => ⟨mem_univ _, abK z hz⟩
  have he : ContMDiffOn CylModel (𝓡 3) ∞ e e.source :=
    hc.comp R.contMDiff.contMDiffOn inter_subset_right
  have hei : ContMDiffOn (𝓡 3) CylModel ∞ e.symm e.target :=
    R.symm.contMDiff.comp_contMDiffOn (hci.mono inter_subset_left)
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ c.source :=
    hsource ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  have iXC : e '' (univ ×ˢ ({0} : Set ℝ)) = c '' (univ ×ˢ ({0} : Set ℝ)) := by
    apply image_congr
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    simp only [heq, mul_zero]
  let E : PartialDiffeomorph CylModel (𝓡 3) e8 Q ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hei }
  refine {
    compact := hcompact
    connected := hconnected
    sphere := c '' (univ ×ˢ ({0} : Set ℝ))
    ayh := U
    aGn := V
    bC6 := S₁.iJ1
    bAM := S₂.iJ1
    disjoint := hdisjoint
    bTw := ?_
    cover := hcover
    cI9 := p₁
    dDd := p₂
    cJa := S₁
    fSg := S₂
    collar := e
    dSY := fun z => ⟨E, hes z.property, fun _ _ => rfl⟩
    dck := e.injOn.mono hes
    bMk := e.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hes
    c1S := iXC
    dSZ := ?_
    do5 := ?_ }
  · apply disjoint_left.mpr
    rintro _ ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ (hy | hy)
    · have ht0 : t = 0 := ht
      subst t
      have h := (hU _ (c.map_source (hzero q))).mp hy
      simp only [c.left_inv (hzero q), lt_self_iff_false] at h
    · have ht0 : t = 0 := ht
      subst t
      have h := (hV _ (c.map_source (hzero q))).mp hy
      simp only [c.left_inv (hzero q), lt_self_iff_false] at h
  · rintro _ ⟨⟨q, t⟩, ⟨_, htl, htu⟩, rfl⟩
    have hz := abK (q, t) ⟨mem_univ _, htl, htu.trans (by norm_num)⟩
    rw [heq]
    apply (hU _ (c.map_source hz)).mpr
    rw [c.left_inv hz]
    exact mul_neg_of_pos_of_neg hδ htu
  · rintro _ ⟨⟨q, t⟩, ⟨_, htl, htu⟩, rfl⟩
    have hz := abK (q, t) ⟨mem_univ _, (by norm_num : (-1 : ℝ) < 0).trans htl, htu⟩
    rw [heq]
    apply (hV _ (c.map_source hz)).mpr
    rw [c.left_inv hz]
    exact mul_pos hδ htl
theorem frO
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (Y : Opens M) (P : bhy Y)
    (hcompact : IsCompact (Y : Set M))
    (xO : ∃ x : M, (Y : Set M) = connectedComponent x) :
    Nonempty (aDp .cmQ (Y : Set M)) := by
  classical
  have hY : Nonempty Y := by
    obtain ⟨x, hx⟩ := xO
    exact ⟨⟨x, hx.symm.subset mem_connectedComponent⟩⟩
  let inv : M → Y := fun x => if hx : x ∈ Y then ⟨x, hx⟩ else Classical.choice hY
  have hinv (x : M) (hx : x ∈ Y) : (inv x : M) = x := by simp [inv, hx]
  have fOu : ContMDiffOn (𝓡 3) (𝓡 3) ∞ inv (Y : Set M) := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff Y inv (Y : Set M) x).mp
    apply contMDiffWithinAt_id.congr
    · intro y hy
      exact hinv y hy
    · exact hinv x hx
  let S : bvX .cmQ (Y : Set M) := {
    model := Y
    az6 := inferInstance
    aEV := inferInstance
    aKT := inferInstance
    aXi := P.adsi
    aZO := ⟨P⟩
    forward := Subtype.val
    inverse := inv
    cBp := fun x => x.property
    tA := hinv
    z7 := fun x => Subtype.ext (hinv x x.property)
    aa6 := contMDiff_subtype_val
    yF := fOu }
  exact S.frO hcompact xO
theorem z1X
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (Y : Opens M) (hcompact : IsCompact (Y : Set M))
    (xO : ∃ x : M, (Y : Set M) = connectedComponent x)
    {p₁ p₂ : akp} {U V : Set M}
    (S₁ : ata M p₁ U)
    (S₂ : ata M p₂ V)
    (hUY : U ⊆ Y) (hVY : V ⊆ Y) (hdisjoint : Disjoint U V)
    (c : OpenPartialHomeomorph e8 M)
    (hc : ContMDiffOn CylModel (𝓡 3) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source) (htarget : c.target ⊆ Y)
    (hU : ∀ y ∈ c.target, y ∈ U ↔ (c.symm y).2 < 0)
    (hV : ∀ y ∈ c.target, y ∈ V ↔ 0 < (c.symm y).2)
    (hcover : U ∪ V ∪ c '' (univ ×ˢ ({0} : Set ℝ)) = (Y : Set M)) :
    Nonempty (aDp .cmQ (Y : Set M)) := by
  classical
  have hY : Nonempty Y := by
    obtain ⟨x, hx⟩ := xO
    exact ⟨⟨x, hx.symm.subset mem_connectedComponent⟩⟩
  let : Nonempty Y := hY
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hcompact
  have hconnected : IsConnected (Y : Set M) := by
    obtain ⟨x, hx⟩ := xO
    rw [hx]
    exact isConnected_connectedComponent
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp hconnected
  let i : OpenPartialHomeomorph Y M := Y.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  have hit : i.target = (Y : Set M) := by simp [i]
  have hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ i.symm i.target := by
    rw [hit]
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff Y i.symm (Y : Set M) x).mp
    apply contMDiffWithinAt_id.congr
    · intro y hy
      exact i.right_inv (hit.symm ▸ hy)
    · exact i.right_inv (hit.symm ▸ hx)
  let d := c.trans i.symm
  have hds : univ ×ˢ Ioo (-δ) δ ⊆ d.source := by
    intro z hz
    refine ⟨hsource hz, ?_⟩
    change c z ∈ i.target
    rw [hit]
    exact htarget (c.map_source (hsource hz))
  have hd : ContMDiffOn CylModel (𝓡 3) ∞ d d.source :=
    hi.comp (hc.mono inter_subset_left) inter_subset_right
  have hdi : ContMDiffOn (𝓡 3) CylModel ∞ d.symm d.target :=
    hci.comp contMDiff_subtype_val.contMDiffOn inter_subset_right
  have aSG (z : e8) (hz : z ∈ univ ×ˢ Ioo (-δ) δ) :
      (d z : M) = c z := i.right_inv (hit.symm ▸ htarget (c.map_source (hsource hz)))
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ univ ×ˢ Ioo (-δ) δ :=
    ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  have adsP : (Subtype.val : Y → M) ⁻¹' (c '' (univ ×ˢ ({0} : Set ℝ))) =
      d '' (univ ×ˢ ({0} : Set ℝ)) := by
    ext y
    constructor
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, hcy⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, Subtype.ext ((aSG _ (hzero q)).trans hcy)⟩
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, (aSG _ (hzero q)).symm⟩
  have ik0 (y : Y) (hy : y ∈ d.target) :
      y ∈ (Subtype.val : Y → M) ⁻¹' U ↔ (d.symm y).2 < 0 := hU y hy.2
  have eNd (y : Y) (hy : y ∈ d.target) :
      y ∈ (Subtype.val : Y → M) ⁻¹' V ↔ 0 < (d.symm y).2 := hV y hy.2
  have adsQ : (Subtype.val : Y → M) ⁻¹' U ∪ (Subtype.val : Y → M) ⁻¹' V ∪
      d '' (univ ×ˢ ({0} : Set ℝ)) = univ := by
    rw [← adsP, ← preimage_union, ← preimage_union, hcover]
    exact eq_univ_of_forall fun y => y.property
  let P := adsO isCompact_univ isConnected_univ (S₁.qCl Y hUY) (S₂.qCl Y hVY)
    (hdisjoint.preimage _) d hd hdi hδ hds ik0 eNd adsQ
  exact frO Y P hcompact xO
end PoincareMT.bhy
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
namespace nJ
variable (C : nJ g)
private theorem rWp {a b : ℝ}
    (ha : -C.tZ.epsilon⁻¹ ≤ a)
    (hb : b ≤ C.tZ.epsilon⁻¹) (hab : a < b)
    (hzero : b ≤ 0 ∨ 0 ≤ a) :
    C.tZ.region a b ⊆ C.core ∨
      C.tZ.region a b ⊆ C.j9.carrier := by
  have hd : Disjoint (C.tZ.region a b) C.aa4 := by
    rw [C.ar5]
    exact (C.tZ.ca3 a b hzero).symm
  rcases C.e6E
    (C.tZ.aXh ha hb hab).2 hd with h | h
  · exact Or.inl h
  · right
    intro x hx
    by_contra hn
    apply h hx
    rw [C.al8]
    exact ⟨C.aEz hx.1, hn⟩
theorem fZX :
    (C.tZ.region (-C.tZ.epsilon⁻¹) 0 ⊆ C.core ∧
      C.tZ.region 0 C.tZ.epsilon⁻¹ ⊆ C.j9.carrier) ∨
    (C.tZ.region 0 C.tZ.epsilon⁻¹ ⊆ C.core ∧
      C.tZ.region (-C.tZ.epsilon⁻¹) 0 ⊆ C.j9.carrier) := by
  have he : 0 < C.tZ.epsilon⁻¹ := inv_pos.mpr C.tZ.epsilon_pos
  have hn := C.rWp le_rfl he.le (neg_lt_zero.mpr he) (Or.inl le_rfl)
  have hp := C.rWp (neg_nonpos.mpr he.le) le_rfl he (Or.inr le_rfl)
  rcases hn with hn | hn <;> rcases hp with hp | hp
  · obtain ⟨x, hx, arW⟩ := C.rWi
    exfalso
    have hnot : x ∉ C.vQ :=
      fun hxc => Set.disjoint_left.mp C.byD hxc arW
    rcases C.tZ.c01 hx with
      (hneg | aaW) | hpos
    · exact hnot (C.aUF (hn hneg))
    · exact hnot (C.boX (C.ar5.symm ▸ aaW))
    · exact hnot (C.aUF (hp hpos))
  · exact Or.inl ⟨hn, hp⟩
  · exact Or.inr ⟨hp, hn⟩
  · obtain ⟨x, hx, aj8⟩ := C.rWh
    exfalso
    have hnot : x ∉ C.j9.carrier :=
      Set.disjoint_left.mp C.byD (C.aUF aj8)
    rcases C.tZ.c01 hx with
      (hneg | aaW) | hpos
    · exact hnot (hn hneg)
    · exact Set.disjoint_left.mp C.edj aj8
        (C.ar5.symm ▸ aaW)
    · exact hnot (hp hpos)
end nJ
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
theorem ae6.adt4 {J : Set ℤ} (hne : J.Nonempty)
    (hJ : OrdConnected J) : ∃ shape : ae6, shape.active = J := by
  by_cases hlo : BddBelow J
  · by_cases hhi : BddAbove J
    · exact ⟨.finite (sInf J) (sSup J),
        ((hne.ordConnected_iff_of_bdd hlo hhi).mp hJ).symm⟩
    · refine ⟨.forward (sInf J), Subset.antisymm ?_ ?_⟩
      · intro i hi
        obtain ⟨j, hj, hij⟩ := not_bddAbove_iff.mp hhi i
        exact hJ.out (Int.csInf_mem hne hlo) hj ⟨hi, hij.le⟩
      · intro i hi
        exact csInf_le hlo hi
  · by_cases hhi : BddAbove J
    · refine ⟨.backward (sSup J), Subset.antisymm ?_ ?_⟩
      · intro i hi
        obtain ⟨j, hj, hji⟩ := not_bddBelow_iff.mp hlo i
        exact hJ.out hj (Int.csSup_mem hne hhi) ⟨hji.le, hi⟩
      · intro i hi
        exact le_csSup hhi hi
    · refine ⟨.aD7, Subset.antisymm ?_ (subset_univ _)⟩
      intro i _
      obtain ⟨a, ha, hai⟩ := not_bddBelow_iff.mp hlo i
      obtain ⟨b, hb, hib⟩ := not_bddAbove_iff.mp hhi i
      exact hJ.out ha hb ⟨hai.le, hib.le⟩
namespace aaz
end aaz
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT
namespace ae6
def truncate (shape : ae6) (i : ℤ) (n : ℕ) : ae6 :=
  match shape with
  | .finite a b => .finite (max a (i - n)) (min b (i + n))
  | .forward a => .finite (max a (i - n)) (i + n)
  | .backward b => .finite (i - n) (min b (i + n))
  | .aD7 => .finite (i - n) (i + n)
theorem rWI (shape : ae6) (i : ℤ) (n : ℕ) :
    (shape.truncate i n).active = shape.active ∩ Icc (i - n) (i + n) := by
  cases shape <;> ext j <;> simp only [truncate, active, mem_Icc, mem_Ici,
    mem_Iic, mem_univ, true_and, mem_inter_iff, max_le_iff, le_min_iff] <;> omega
end ae6
namespace aaz
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
def restrict (C : aaz g ε) (shape : ae6)
    (hne : shape.active.Nonempty) (hsub : shape.active ⊆ C.shape.active) :
    aaz g ε where
  shape := shape
  b9 := C.b9
  axq := C.axq
  selected i hi := C.selected i (hsub hi)
  aBj := hne
  aaX i hi := C.aaX i (hsub hi)
  boJ := fun _ hi _ hj hij => C.boJ (hsub hi) (hsub hj) hij
  aX5 i hi hj := C.aX5 i (hsub hi) (hsub hj)
  aBY i hi hj := C.aBY i (hsub hi) (hsub hj)
  aGi i hi hj :=
    C.aGi i (hsub hi) (hsub hj)
  bcp i hi j hj hij :=
    C.bcp i (hsub hi) j (hsub hj) hij
  bkI i hi hj := C.bkI i (hsub hi) (hsub hj)
def truncate (C : aaz g ε) (i : ℤ) (hi : i ∈ C.shape.active)
    (n : ℕ) : aaz g ε :=
  C.restrict (C.shape.truncate i n)
    ⟨i, by rw [ae6.rWI]; exact ⟨hi, by constructor <;> omega⟩⟩
    (by rw [ae6.rWI]; exact inter_subset_left)
@[simp] theorem afDa (C : aaz g ε) (i : ℤ)
    (hi : i ∈ C.shape.active) (n : ℕ) : (C.truncate i hi n).b9 = C.b9 := rfl
@[simp] theorem afDb (C : aaz g ε) (i : ℤ)
    (hi : i ∈ C.shape.active) (n : ℕ) :
    (C.truncate i hi n).shape = C.shape.truncate i n := rfl
end aaz
namespace aaz
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
def dVj (C : aaz g ε) (hbi : C.shape = .aD7) (a : ℤ) :
    aaz g ε :=
  C.restrict (.forward a) ⟨a, by change a ≤ a; exact le_rfl⟩
    (by rw [hbi]; exact subset_univ _)
def dVk (C : aaz g ε) (hbi : C.shape = .aD7) (a : ℤ) :
    aaz g ε :=
  C.restrict (.backward a) ⟨a, by change a ≤ a; exact le_rfl⟩
    (by rw [hbi]; exact subset_univ _)
@[simp] theorem afDc (C : aaz g ε)
    (hbi : C.shape = .aD7) (a : ℤ) : (C.dVj hbi a).b9 = C.b9 := rfl
@[simp] theorem afDd (C : aaz g ε)
    (hbi : C.shape = .aD7) (a : ℤ) : (C.dVk hbi a).b9 = C.b9 := rfl
@[simp] theorem afDe (C : aaz g ε)
    (hbi : C.shape = .aD7) (a : ℤ) : (C.dVj hbi a).shape = .forward a := rfl
@[simp] theorem afDf (C : aaz g ε)
    (hbi : C.shape = .aD7) (a : ℤ) : (C.dVk hbi a).shape = .backward a := rfl
theorem pWu (C : aaz g ε)
    (hbi : C.shape = .aD7) (a : ℤ) :
    (C.b9 a).carrier ⊆ (C.dVj hbi a).aeA := by
  intro x hx
  exact mem_iUnion.mpr ⟨⟨a, by change a ≤ a; exact le_rfl⟩, hx⟩
theorem pWv (C : aaz g ε)
    (hbi : C.shape = .aD7) (a : ℤ) :
    (C.b9 a).carrier ⊆ (C.dVk hbi a).aeA := by
  intro x hx
  exact mem_iUnion.mpr ⟨⟨a, by change a ≤ a; exact le_rfl⟩, hx⟩
theorem pWw (C : aaz g ε)
    (hbi : C.shape = .aD7) (a : ℤ) :
    ((C.dVj hbi a).aeA : Set M) ∪ (C.dVk hbi a).aeA =
      C.aeA := by
  ext x
  constructor
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i.1, by rw [hbi]; trivial⟩, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i.1, by rw [hbi]; trivial⟩, hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases le_total a i.1 with hai | hia
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i.1, hai⟩, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i.1, hia⟩, hi⟩)
end aaz
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
theorem adhg
    {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    (projection : M → auS) (hp : Continuous projection)
    (j : OpenPartialHomeomorph M (aZ × auS))
    (W : Set auS) (hW : IsOpen W)
    (htarget : j.target = univ ×ˢ W)
    (hs : ContMDiffOn (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ j j.source)
    (hi : ContMDiffOn ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ j.symm j.target)
    (kJ : ∀ x ∈ j.source, (j x).2 = projection x)
    {b : auS} (hb : b ∈ W)
    (aiS : projection ⁻¹' {b} ⊆ j.source) :
    ∃ V : Set auS, IsOpen V ∧ b ∈ V ∧ V ⊆ W ∧
      ∃ T : OpenPartialHomeomorph M (aZ × auS),
        T.source = projection ⁻¹' V ∧ T.target = univ ×ˢ V ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ T T.source ∧
        ContMDiffOn ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ T.symm T.target ∧
        ∀ x ∈ T.source, (T x).2 = projection x := by
  let B : Set auS := projection '' j.sourceᶜ
  have hB : IsClosed B :=
    (j.open_source.isClosed_compl.isCompact.image hp).isClosed
  let V : Set auS := W \ B
  have hV : IsOpen V := hW.inter hB.isOpen_compl
  have hbV : b ∈ V := by
    refine ⟨hb, ?_⟩
    rintro ⟨x, hx, hxb⟩
    exact hx (aiS hxb)
  have hVW : V ⊆ W := sdiff_subset
  have hpre : projection ⁻¹' V ⊆ j.source := by
    intro x hx
    by_contra hout
    exact hx.2 ⟨x, hout, rfl⟩
  have yQ (y : aZ × auS) (hy : y ∈ j.target) :
      projection (j.symm y) = y.2 :=
    (kJ _ (j.map_target hy)).symm.trans (congrArg Prod.snd (j.right_inv hy))
  let T := j.restrOpen (projection ⁻¹' V) (hV.preimage hp)
  have hsource : T.source = projection ⁻¹' V := by
    exact inter_eq_right.mpr hpre
  have dRu : T.target = univ ×ˢ V := by
    ext y
    change (y ∈ j.target ∧ projection (j.symm y) ∈ V) ↔
      (y.1 ∈ univ ∧ y.2 ∈ V)
    constructor
    · rintro ⟨hy, hpV⟩
      exact ⟨mem_univ _, yQ y hy ▸ hpV⟩
    · rintro ⟨_, hyV⟩
      have hy : y ∈ j.target := htarget.symm ▸ ⟨mem_univ _, hVW hyV⟩
      exact ⟨hy, (yQ y hy).symm ▸ hyV⟩
  refine ⟨V, hV, hbV, hVW, T, hsource, dRu, ?_, ?_, ?_⟩
  · exact hs.mono (fun _ hx => hx.1)
  · exact hi.mono (fun _ hy => hy.1)
  · intro x hx
    exact kJ x hx.1
end PoincareMT.M25
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
theorem adgH
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {eta : ℝ} (jh : 0 < eta)
    (e : Fin 3 → OpenPartialHomeomorph e8 M)
    (hsource : ∀ i : Fin 3,
      (e i).source = univ ×ˢ Ioo (-eta) (1 + eta))
    (hsmooth : ∀ i : Fin 3,
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i) (e i).source ∧
      ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm (e i).target)
    (fq : ∀ i : Fin 3,
      range (fun q : aZ => e i (q, 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)))
    (hinter : ∀ i : Fin 3,
      (e i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
          (e (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)))
    (hcover : (⋃ i : Fin 3, e i '' (univ ×ˢ Icc (0 : ℝ) 1)) = univ) :
    let K : Fin 3 → Set M := fun i => e i '' (univ ×ˢ Icc (0 : ℝ) 1)
    ∃ delta : ℝ, 0 < delta ∧ delta < eta ∧ delta < 1 / 8 ∧
      (∀ (i : Fin 3) (q : aZ) (s : ℝ),
        s ∈ Ioo (-delta) delta →
          e i (q, s) ∈ (e (i - 1)).target ∧
          (e i (q, s) ∈ K i ↔ 0 ≤ s) ∧
          (e i (q, s) ∈ K (i - 1) ↔ s ≤ 0) ∧
          e i (q, s) ∉ K (i + 1)) ∧
      (∀ (i : Fin 3) (q : aZ) (s : ℝ),
        s ∈ Ioo (1 - delta) (1 + delta) →
          e i (q, s) ∈ (e (i + 1)).target ∧
          0 < deriv (fun t : ℝ => ((e (i + 1)).symm (e i (q, t))).2) s) := by
  classical
  dsimp only
  let C : Set e8 := univ ×ˢ Icc (0 : ℝ) 1
  let K : Fin 3 → Set M := fun i => e i '' C
  have hC (i : Fin 3) : C ⊆ (e i).source := by
    intro z hz
    rw [hsource i]
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hC0 (q : aZ) : (q, (0 : ℝ)) ∈ C := by simp [C]
  have hC1 (q : aZ) : (q, (1 : ℝ)) ∈ C := by simp [C]
  have hcompact : IsCompact C := isCompact_univ.prod isCompact_Icc
  have hclosed (i : Fin 3) : IsClosed (K i) :=
    (hcompact.image_of_continuousOn ((e i).continuousOn.mono (hC i))).isClosed
  have aeH (i : Fin 3) (q : aZ) : e i (q, 0) ∈ K (i - 1) := by
    have hb := fq (i - 1)
    rw [sub_add_cancel] at hb
    have hx : e i (q, 0) ∈ range (fun p : aZ => e (i - 1) (p, 1)) := by
      rw [hb]
      exact ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hx
    exact ⟨(p, 1), hC1 p, hp⟩
  have adg1 (i : Fin 3) (q : aZ) :
      e i (q, 0) ∈ (e (i - 1)).target := by
    obtain ⟨z, hz, hzx⟩ := aeH i q
    exact hzx ▸ (e (i - 1)).map_source (hC (i - 1) hz)
  have kO (i : Fin 3) (q : aZ) : e i (q, 0) ∉ K (i + 1) := by
    intro hx
    have hboth : e i (q, 0) ∈ K i ∩ K (i + 1) :=
      ⟨⟨(q, 0), hC0 q, rfl⟩, hx⟩
    change e i (q, 0) ∈
      (e i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
        (e (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) at hboth
    rw [hinter i, ← fq i] at hboth
    obtain ⟨p, hp⟩ := hboth
    have hpq := (e i).injOn (hC i (hC1 p)) (hC i (hC0 q)) hp
    have hbad : (1 : ℝ) = 0 := congrArg Prod.snd hpq
    norm_num at hbad
  let O : Fin 3 → Set e8 := fun i =>
    (e i).source ∩ (e i) ⁻¹' ((e (i - 1)).target ∩ (K (i + 1))ᶜ)
  have hopen (i : Fin 3) : IsOpen (O i) :=
    (e i).continuousOn.isOpen_inter_preimage (e i).open_source
      ((e (i - 1)).open_target.inter (hclosed (i + 1)).isOpen_compl)
  have sO (i : Fin 3) : (univ : Set aZ) ×ˢ {(0 : ℝ)} ⊆ O i := by
    rintro ⟨q, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst s
    exact ⟨hC i (hC0 q), adg1 i q, kO i q⟩
  have jG (i : Fin 3) :
      ∃ a : ℝ, 0 < a ∧ univ ×ˢ Ioo (-a) a ⊆ O i := by
    obtain ⟨U, V, _, hV, hU, hV0, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton (hopen i) (sO i)
    have h0V : (0 : ℝ) ∈ V := hV0 (mem_singleton 0)
    obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
    refine ⟨a, ha, ?_⟩
    intro z hz
    have hzV : z.2 ∈ V := hball (by simpa [Real.dist_eq] using abs_lt.mpr hz.2)
    exact hUV ⟨hU (mem_univ z.1), hzV⟩
  choose a ha sW using jG
  have j4 (i : Fin 3) :=
    OpenPartialHomeomorph.adcU
      (e i) (e (i + 1)) (hC i) (hC (i + 1))
      (hsmooth i).1 (hsmooth i).2 (hsmooth (i + 1)).1 (hsmooth (i + 1)).2
      (fq i) (hinter i)
  choose r hr _hrquarter cKl _hrzero epP using j4
  let m : Fin 3 → ℝ := fun i => min (a i) (r i)
  have hm (i : Fin 3) : 0 < m i := lt_min (ha i) (hr i)
  have hmin : 0 < min eta (min (1 / 8 : ℝ) (min (m 0) (min (m 1) (m 2)))) :=
    lt_min jh (lt_min (by norm_num) (lt_min (hm 0) (lt_min (hm 1) (hm 2))))
  obtain ⟨delta, hd, cQ⟩ := exists_between hmin
  obtain ⟨bHO, cQ⟩ := lt_min_iff.mp cQ
  obtain ⟨nqA, cQ⟩ := lt_min_iff.mp cQ
  obtain ⟨hd0, cQ⟩ := lt_min_iff.mp cQ
  obtain ⟨hd1, hd2⟩ := lt_min_iff.mp cQ
  have hdm (i : Fin 3) : delta < m i := by
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hda (i : Fin 3) : delta < a i := (hdm i).trans_le (min_le_left _ _)
  have hdr (i : Fin 3) : delta < r i := (hdm i).trans_le (min_le_right _ _)
  refine ⟨delta, hd, bHO, nqA, ?_, ?_⟩
  · intro i q s hs
    have hsa : s ∈ Ioo (-(a i)) (a i) := by
      constructor <;> linarith [hs.1, hs.2, hda i]
    have hO : (q, s) ∈ O i := sW i ⟨mem_univ _, hsa⟩
    have kxq : (q, s) ∈ (e i).source := hO.1
    have b9Z : e i (q, s) ∈ K i ↔ 0 ≤ s := by
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hzs := congrArg Prod.snd ((e i).injOn (hC i hz) kxq hzx)
        change z.2 = s at hzs
        rw [← hzs]
        exact hz.2.1
      · intro hs0
        exact ⟨(q, s), ⟨mem_univ _, hs0, by linarith [hs.2]⟩, rfl⟩
    have b4o : e i (q, s) ∈ K (i - 1) ↔ s ≤ 0 := by
      constructor
      · intro hx
        by_contra hnot
        have agR : 0 < s := lt_of_not_ge hnot
        have hboth : e i (q, s) ∈ K (i - 1) ∩ K i :=
          ⟨hx, b9Z.mpr agR.le⟩
        have hi := hinter (i - 1)
        rw [sub_add_cancel] at hi
        change K (i - 1) ∩ K i = range (fun p : aZ => e i (p, 0)) at hi
        rw [hi] at hboth
        obtain ⟨p, hp⟩ := hboth
        have hzero : (0 : ℝ) = s :=
          congrArg Prod.snd ((e i).injOn (hC i (hC0 p)) kxq hp)
        linarith
      · intro nqQ
        by_cases hs0 : s = 0
        · simpa only [hs0] using aeH i q
        · have bLj : s < 0 := lt_of_le_of_ne nqQ hs0
          have adg2 : e i (q, s) ∉ K i := fun hx => (not_le_of_gt bLj) (b9Z.mp hx)
          have oL : e i (q, s) ∈ ⋃ j : Fin 3, K j := by
            change e i (q, s) ∈ ⋃ j : Fin 3, e j '' (univ ×ˢ Icc (0 : ℝ) 1)
            rw [hcover]
            exact mem_univ _
          obtain ⟨j, hj⟩ := mem_iUnion.mp oL
          have hcases : j = i ∨ j = i - 1 ∨ j = i + 1 := by
            fin_cases i <;> fin_cases j <;> decide
          rcases hcases with hji | hji | hji
          · exact False.elim (adg2 (hji ▸ hj))
          · exact hji ▸ hj
          · exact False.elim (hO.2.2 (hji ▸ hj))
    exact ⟨hO.2.1, b9Z, b4o, hO.2.2⟩
  · intro i q s hs
    have hsr : s ∈ Ioo (1 - r i) (1 + r i) := by
      constructor <;> linarith [hs.1, hs.2, hdr i]
    have aNA : (q, s) ∈ ((e i).trans (e (i + 1)).symm).source :=
      cKl i ⟨mem_univ _, hsr⟩
    exact ⟨aNA.2, epP i q s hsr⟩
end PoincareMT.M25
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T3Space M]
  {g : RiemannianMetric 3 M} {H : avV g}
theorem cIv.zt2
    (D : cIv g H) (oL : H.jJI) :
    Nonempty (fjI g H.epsilon H.aan) := by
  change H.X = Set.univ at oL
  rcases D with ⟨region, compatible⟩
  cases region with
  | cRN kind as9 azi component union_eq aCA =>
    rcases compatible with ⟨hε₁, hε₂, hC₁, hC₂⟩
    refine ⟨.closed _ kind component ?_ (.cRN as9 azi union_eq hε₁ hε₂ hC₁ hC₂)⟩
    simpa only [oL] using aCA
  | cRO certificate kind component aCA =>
    rcases compatible with ⟨hε₁, hε₂, hεt, hC₁, hC₂⟩
    refine ⟨.closed _ kind component ?_
      (.cRO certificate rfl hε₁ hε₂ hεt hC₁ hC₂)⟩
    simpa only [oL] using aCA
  | dCc cap aCA =>
    rcases compatible with ⟨hε, hC⟩
    refine ⟨.noncompact ⟨cap.carrier, Or.inl ⟨cap, rfl, hε, hC, ?_⟩, ?_⟩⟩
    · cases cap.aqJ <;> simp
    · simpa only [oL] using aCA
  | dRQ certificate aCA =>
    rcases compatible with ⟨hεc, hεt, hC, _⟩
    refine ⟨.noncompact ⟨certificate.carrier,
      Or.inr ⟨certificate, rfl, hεc, hεt, hC, ?_⟩, ?_⟩⟩
    · cases certificate.cap.aqJ <;> simp
    · simpa only [oL] using aCA
  | iG iG =>
    have an4 : Set.univ ⊆ iG.carrier := by
      simpa only [oL] using iG.aCA
    exact ⟨.iG { iG with aCA := an4 } compatible
      (Set.eq_univ_of_univ_subset an4)⟩
  | fibration fibration =>
    rcases compatible with ⟨hε, an4⟩
    have evh : Set.univ ⊆ fibration.carrier := by
      simpa only [oL] using an4
    exact ⟨.fibration { fibration with aCA := evh } hε
      (Set.eq_univ_of_univ_subset evh)⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem nJ.kwA
    (C : nJ g) {V : Set M}
    (hV : IsPreconnected V) (kO : Disjoint V C.aa4)
    (nZ : (closure V ∩ C.core).Nonempty) :
    V ⊆ C.core := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have hclosed : IsClosed C.vQ := C.aCB.isClosed
  have hopen : IsOpen C.core := by
    rw [C.ar6]
    exact isOpen_interior
  have hcover : V ⊆ interior C.vQ ∪ C.vQᶜ := by
    intro x hx
    by_cases bty : x ∈ C.vQ
    · left
      by_contra aga
      have eJ3 : x ∈ C.aa4 := by
        rw [← C.aFw]
        exact ⟨subset_closure bty, aga⟩
      exact Set.disjoint_left.mp kO hx eJ3
    · exact Or.inr bty
  rcases hV.subset_or_subset isOpen_interior hclosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with hin | hout
  · rw [C.ar6]
    exact hin
  · have hcomp : V ⊆ C.coreᶜ := by
      intro x hx aj8
      rw [C.ar6] at aj8
      exact hout hx (interior_subset aj8)
    have hclosure : closure V ⊆ C.coreᶜ := closure_minimal hcomp hopen.isClosed_compl
    obtain ⟨x, cEr, aj8⟩ := nZ
    exact (hclosure cEr aj8).elim
theorem aKh.ac7D
    (K : aKh g) (C : nJ g)
    (nZ : (closure K.carrier ∩ C.core).Nonempty)
    (hno : ¬ (K.cap.carrier \
      K.cap.j9.region (K.cap.epsilon⁻¹ / 2) K.cap.epsilon⁻¹ ⊆ C.core)) :
    (K.carrier ∩ C.aa4).Nonempty := by
  classical
  by_contra hnone
  have kO : Disjoint K.carrier C.aa4 := by
    rw [Set.disjoint_left]
    intro x hxK eJ3
    exact hnone ⟨x, hxK, eJ3⟩
  have hsub := C.kwA K.connected.isPreconnected kO nZ
  exact hno (fun _ hx => hsub (K.dbn hx.1))
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
attribute [local instance] dcw.bXs
  dcw.fj9 dcw.fka
theorem ac74
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {g : RiemannianMetric 3 M} {X : Set M}
    (W : TopologicalSpace.Opens M)
    (hconnected : IsConnected (W : Set M))
    (hcompact : IsCompact (W : Set M)) (hX : X ⊆ (W : Set M))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (adbI : epsilon ≤ 1 / 200)
    (p : W → auS) (hp : Continuous p) (hsurj : Function.Surjective p)
    (i5m : ContMDiff (𝓡 3) (𝓡 1) ∞ p)
    (abp : ∀ b : auS, ∃ V : Set auS, IsOpen V ∧ b ∈ V ∧
      ∃ T : OpenPartialHomeomorph W (aZ × auS),
        T.source = p ⁻¹' V ∧ T.target = univ ×ˢ V ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ T T.source ∧
        ContMDiffOn ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ T.symm T.target ∧
        ∀ x ∈ T.source, (T x).2 = p x)
    (vP : Set (d9 g))
    (aHH : ∀ N ∈ vP, N.epsilon = epsilon)
    (hcover : (W : Set M) = ⋃ N : {N // N ∈ vP}, N.1.carrier)
    (bvO : ∀ N ∈ vP, ∃ b : auS,
      at2 (W : Set M) N.lK
        ((Subtype.val : W → M) '' (p ⁻¹' {b}))) :
    ∃ F : bW5 g X,
      F.carrier = (W : Set M) ∧ F.epsilon = epsilon := by
  classical
  obtain ⟨x₀, hx₀⟩ := hconnected.nonempty
  have hclopen : IsClopen (W : Set M) := ⟨hcompact.isClosed, W.isOpen⟩
  have xO : ∃ x : M, (W : Set M) = connectedComponent x := by
    refine ⟨x₀, ?_⟩
    apply Subset.antisymm
    · exact hconnected.subset_connectedComponent hx₀
    · exact hclopen.connectedComponent_subset hx₀
  let bxy : Nonempty W := ⟨⟨x₀, hx₀⟩⟩
  let forward : M → W := fun x =>
    if hx : x ∈ (W : Set M) then ⟨x, hx⟩ else Classical.choice bxy
  have kwS (x : W) : forward x.1 = x := by
    simp only [forward]
    split
    · rename_i hx
      exact Subtype.ext (by rfl)
    · rename_i hx
      exact False.elim (hx x.property)
  have gMJ :
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ forward (W : Set M) := by
    have hcomp : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (Subtype.val ∘ forward) (W : Set M) := by
      refine contMDiff_id.contMDiffOn.congr ?_
      intro x hx
      change (forward x).1 = x
      exact congrArg Subtype.val (kwS ⟨x, hx⟩)
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff W forward (W : Set M) x).mp
      (hcomp x hx)
  let model : dcw.{u} := {
    carrier := W
    bXs := inferInstance
    fj9 := inferInstance
    fka := inferInstance
    projection := p
    cSw := hp
    dGF := hsurj
    a12 := i5m
    dTl := by
      intro b
      obtain ⟨V, hV, hb, T, hTs, hTt, noF, adbJ, hTp⟩ := abp b
      refine ⟨V, hV, hb, T, T.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hTs, ← hTt]
        exact T.image_source_eq_target
      · rw [← hTs]
        exact T.leftInvOn
      · rw [← hTt]
        exact T.rightInvOn
      · rwa [← hTs]
      · rwa [← hTt]
      · rwa [← hTs] }
  have aiS (b : auS) :
      {x : M | x ∈ (W : Set M) ∧ p (forward x) = b} =
        (Subtype.val : W → M) '' (p ⁻¹' {b}) := by
    ext x
    constructor
    · rintro ⟨hx, hpx⟩
      let y : W := ⟨x, hx⟩
      have hfy : forward x = y := kwS y
      have hy : y ∈ p ⁻¹' {b} := by
        change p y ∈ ({b} : Set auS)
        rw [mem_singleton_iff]
        rw [← hfy]
        exact hpx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hpy : p y = b := by
        simpa [mem_singleton_iff] using hy
      refine ⟨y.property, ?_⟩
      rw [kwS y]
      exact hpy
  refine ⟨{
    epsilon := epsilon
    epsilon_pos := hepsilon
    rOG := adbI
    carrier := (W : Set M)
    aCA := hX
    connected := hconnected
    compact := hcompact
    component := xO
    model := model
    homeomorph := Homeomorph.refl W
    forward := forward
    inverse := Subtype.val
    ew2 := ?_
    inverse_eq := ?_
    aa6 := gMJ
    yF := contMDiff_subtype_val
    vP := vP
    aR8 := aHH
    lpm := hcover
    rOH := ?_ }, rfl, rfl⟩
  · intro x
    exact kwS x
  · intro y
    rfl
  · intro N hN
    obtain ⟨b, hb⟩ := bvO N hN
    refine ⟨b, ?_⟩
    rw [aiS b]
    simpa [model] using hb
end PoincareMT.M25
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aDp
theorem kwk
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (kind : bay) (U : TopologicalSpace.Opens M)
    (hcompact : IsCompact (U : Set M))
    (hconnected : IsConnected (U : Set M))
    (aXi :
      match kind with
      | .bFK => U ≃ₜ vG
      | .boG => U ≃ₜ akp
      | .cmQ =>
          gCq U
            (inferInstance : TopologicalSpace U))
    (aZO :
      match kind with
      | .bFK =>
          Nonempty (Diffeomorph (𝓡 3) (𝓡 3) U vG ∞)
      | .boG =>
          Nonempty (bMj U)
      | .cmQ =>
          Nonempty (bhy U)) :
    Nonempty (aDp kind (U : Set M)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hconnected.nonempty
  let p : U := ⟨x₀, hx₀⟩
  let r : M → U := fun x => if hx : x ∈ (U : Set M) then ⟨x, hx⟩ else p
  have hleft (x : M) (hx : x ∈ (U : Set M)) : (r x).val = x := by
    simp only [r, dif_pos hx]
  have hright (y : U) : r y.val = y := Subtype.ext (hleft y.val y.property)
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconnected
  have hclopen : IsClopen (U : Set M) := ⟨hcompact.isClosed, U.isOpen⟩
  have xO : (U : Set M) = connectedComponent x₀ :=
    Subset.antisymm (hconnected.isPreconnected.subset_connectedComponent hx₀)
      (hclopen.connectedComponent_subset hx₀)
  have ie9 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ r (U : Set M) := by
    have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ r) (U : Set M) :=
      contMDiff_id.contMDiffOn.congr (fun x hx => hleft x hx)
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff U r (U : Set M) x).mp (hc x hx)
  let ac7a : lB6.{u} kind :=
    { carrier := U
      bXs := inferInstance
      compact := inferInstance
      connected := isConnected_univ
      aXi := aXi }
  let ac7b : bvX kind (U : Set M) :=
    { model := U
      az6 := inferInstance
      aEV := inferInstance
      aKT := inferInstance
      aXi := aXi
      aZO := by cases kind <;> exact aZO
      forward := Subtype.val
      inverse := r
      cBp := fun y => y.property
      tA := hleft
      z7 := hright
      aa6 := contMDiff_subtype_val
      yF := ie9 }
  exact ⟨{
    model := ac7a
    homeomorph := Homeomorph.refl U
    connected := hconnected
    compact := hcompact
    component := ⟨x₀, xO⟩
    bI9 := ac7b
    dS0 := ⟨Homeomorph.refl U, fun x => (hright x).symm⟩ }⟩
end PoincareMT.aDp
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem ac7c
    (H : avV g) (C1 C2 : nJ g)
    (kind : bay)
    (xO : Nonempty (aDp kind
      (C1.carrier ∪ C2.carrier)))
    (an4 : H.X ⊆ C1.carrier ∪ C2.carrier)
    (hε1 : C1.epsilon = H.epsilon) (hε2 : C2.epsilon = H.epsilon)
    (hC1 : C1.aan ≤ H.aan)
    (hC2 : C2.aan ≤ H.aan) :
    Nonempty (cIv g H) := by
  rcases xO with ⟨component⟩
  exact ⟨{
    region := .cRN kind C1 C2 component rfl an4
    compatible := ⟨hε1, hε2, hC1, hC2⟩ }⟩
theorem ac7d
    (H : avV g) (D : cgx g)
    (kind : bay)
    (xO : Nonempty (aDp kind D.carrier))
    (an4 : H.X ⊆ D.carrier)
    (hε1 : D.as9.epsilon = H.epsilon)
    (hε2 : D.azi.epsilon = H.epsilon)
    (hεT : D.iG.epsilon = H.epsilon)
    (hC1 : D.as9.aan ≤ H.aan)
    (hC2 : D.azi.aan ≤ H.aan) :
    Nonempty (cIv g H) := by
  rcases xO with ⟨component⟩
  exact ⟨{
    region := .cRO D kind component an4
    compatible := ⟨hε1, hε2, hεT, hC1, hC2⟩ }⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bMj
theorem rPe
    {Q : Type u} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
    (C : PoincareMT.bMj Q) :
    ∃ e : Q ≃ₜ PoincareMT.akp,
      (∀ x : PoincareMT.vG,
        e (C.cover x) =
          (Quotient.mk' x : PoincareMT.akp)) ∧
      (∀ x : PoincareMT.vG,
        e.symm (Quotient.mk' x) = C.cover x) := by
  have hloc := C.aHq.isLocalHomeomorph
  let f : C(PoincareMT.vG, Q) := ⟨C.cover, hloc.continuous⟩
  let g : C(PoincareMT.vG, PoincareMT.akp) :=
    ⟨Quotient.mk', continuous_quotient_mk'⟩
  have hf : Topology.IsQuotientMap f :=
    hloc.isOpenMap.isQuotientMap hloc.continuous C.surjective
  have hg : Topology.IsQuotientMap g := isQuotientMap_quotient_mk'
  have hfg : ∀ x y, f x = f y ↔ g x = g y := by
    intro x y
    change C.cover x = C.cover y ↔
      (Quotient.mk' x : PoincareMT.akp) = Quotient.mk' y
    exact (C.fibers x y).trans
      (@Quotient.eq PoincareMT.vG
        PoincareMT.cby x y).symm
  let e := hf.fj7 hg hfg
  have hcomm (x : PoincareMT.vG) :
      e (C.cover x) = (Quotient.mk' x : PoincareMT.akp) :=
    hf.fSQ hg hfg x
  refine ⟨e, hcomm, ?_⟩
  intro x
  rw [← hcomm x]
  exact e.symm_apply_apply (C.cover x)
end PoincareMT.bMj
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
def aAL (p : akp) : Set vG :=
  {x | Quotient.mk' x ≠ p}
theorem nqa (x : vG) :
    (Quotient.mk' (-x) : akp) = Quotient.mk' x :=
  Quotient.sound (Or.inr rfl)
theorem dKR (p : akp) (x : vG) :
    -x ∈ aAL p ↔ x ∈ aAL p := by
  simp only [aAL, mem_ofPred_eq, nqa]
theorem i6q {p : akp}
    (x : vG) (hx : Quotient.mk' x = p) :
    aAL p = ({x, -x} : Set vG)ᶜ := by
  ext y
  change (Quotient.mk' y : akp) ≠ p ↔ ¬ (y = x ∨ y = -x)
  rw [← hx]
  exact not_congr (@Quotient.eq vG cby y x)
theorem i5M (p : akp) :
    IsOpen (aAL p) := by
  obtain ⟨x, hx⟩ := Quotient.mk'_surjective p
  rw [i6q x hx]
  exact ((finite_singleton (-x)).insert x).isClosed.isOpen_compl
noncomputable def ggy (p : akp) :
    aAL p ≃ₜ aAL p where
  toFun x := ⟨-x.1, (dKR p x.1).mpr x.2⟩
  invFun x := ⟨-x.1, (dKR p x.1).mpr x.2⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _
namespace ata
variable {Q : Type u} [TopologicalSpace Q]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
  (C : PoincareMT.ata Q p U)
theorem g1c {x : vG} (hx : x ∈ aAL p) :
    C.cover x ∈ U :=
  C.image_eq.subset (mem_image_of_mem C.cover hx)
def a0h (x : aAL p) : U :=
  ⟨C.cover x.1, g1c C x.2⟩
theorem e6i : Function.Surjective (a0h C) := by
  intro y
  obtain ⟨x, hx, hxy⟩ := C.image_eq.symm.subset y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
theorem nqq (x y : aAL p) :
    a0h C x = a0h C y ↔
      x = y ∨ x = ggy p y := by
  rw [Subtype.ext_iff]
  change C.cover x.1 = C.cover y.1 ↔ _
  rw [C.fibers x.1 y.1 x.2 y.2]
  simp only [Subtype.ext_iff, ggy]
  rfl
theorem d07 {x : vG} (hx : x ∈ aAL p) :
    C.cover (-x) = C.cover x :=
  (C.fibers (-x) x ((dKR p x).mpr hx) hx).mpr (Or.inr rfl)
theorem kxh :
    IsLocalHomeomorph (fun x : aAL p => C.cover x.1) := by
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  have hval := (i5M p).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact C.aHq.isLocalHomeomorphOn.comp hval.isLocalHomeomorphOn
    (fun x _ => x.2)
include C
theorem a5F : IsOpen U := by
  have heq : range (fun x : aAL p => C.cover x.1) = U := by
    apply Eq.trans _ C.image_eq
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← heq]
  exact (kxh C).isOpenMap.isOpen_range
theorem dHj : IsLocalHomeomorph (a0h C) := by
  apply IsLocalHomeomorph.of_comp
    (g := (Subtype.val : U → Q)) (f := a0h C)
  · exact kxh C
  · exact (a5F C).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  · exact (kxh C).continuous.subtype_mk _
theorem adfH (F : Set (aAL p)) :
    a0h C ⁻¹' (a0h C '' F) =
      F ∪ ggy p ⁻¹' F := by
  ext x
  constructor
  · rintro ⟨y, hy, heq⟩
    rcases (nqq C y x).mp heq with h | h
    · exact Or.inl (h ▸ hy)
    · exact Or.inr (show ggy p x ∈ F from h ▸ hy)
  · rintro (hx | hx)
    · exact ⟨x, hx, rfl⟩
    · refine ⟨ggy p x, hx, ?_⟩
      exact (nqq C _ _).mpr (Or.inr rfl)
theorem i6F : IsClosedMap (a0h C) := by
  have hloc := dHj C
  have hq := hloc.isOpenMap.isQuotientMap hloc.continuous (e6i C)
  intro F hF
  apply hq.isCoinducing.isClosed_preimage.mp
  rw [adfH C]
  exact hF.union (hF.preimage (ggy p).continuous)
theorem i6G (y : U) :
    (a0h C ⁻¹' {y}).Finite := by
  obtain ⟨x, rfl⟩ := e6i C y
  have heq : a0h C ⁻¹' {a0h C x} =
      ({x, ggy p x} : Set (aAL p)) := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, nqq C,
      mem_insert_iff]
  rw [heq]
  exact (finite_singleton _).insert _
theorem i6B : IsCoveringMap (a0h C) := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact (i6F C).isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => i6G C y)
    (dHj C).isLocalHomeomorphOn
theorem kxc : IsProperMap (a0h C) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨(dHj C).continuous, i6F C,
      fun y => (i6G C y).isCompact⟩
end ata
end PoincareMT.M25.abJ
end
section
set_option autoImplicit true
open Poincare.Manifold.kG.Plane
local macro "hp.exists_local_two_sides_within" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.exists_local_two_sides_within) $(Lean.mkIdent `hp))
local macro "hp.exists_local_region_sides_within" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.exists_local_region_sides_within) $(Lean.mkIdent `hp))
set_option autoImplicit false
open Set
namespace PoincareMT.M25.abJ
private theorem rVF {X : Type*} {W C I O A B : Set X}
    (hdis : Disjoint I O) (hcover : I ∪ O = Cᶜ) (hlocal : A ∪ B = W \ C)
    (hAI : A ⊆ I) (hBO : B ⊆ O) : A = W ∩ I ∧ B = W ∩ O := by
  constructor
  · ext x
    constructor
    · intro hx
      exact ⟨(show x ∈ W \ C from hlocal ▸ Or.inl hx).1, hAI hx⟩
    · rintro ⟨hxW, hxI⟩
      have hxC : x ∈ Cᶜ := hcover ▸ Or.inl hxI
      have ee3 : x ∈ A ∪ B := hlocal.symm ▸ (show x ∈ W \ C from ⟨hxW, hxC⟩)
      exact ee3.resolve_right fun hxB => Set.disjoint_left.mp hdis hxI (hBO hxB)
  · ext x
    constructor
    · intro hx
      exact ⟨(show x ∈ W \ C from hlocal ▸ Or.inr hx).1, hBO hx⟩
    · rintro ⟨hxW, xQ⟩
      have hxC : x ∈ Cᶜ := hcover ▸ Or.inr xQ
      have ee3 : x ∈ A ∪ B := hlocal.symm ▸ (show x ∈ W \ C from ⟨hxW, hxC⟩)
      exact ee3.resolve_left fun hxA => Set.disjoint_left.mp hdis (hAI hxA) xQ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n m : ℕ} {p : Polygon E n} {q : Polygon E m}
theorem amq.exists_local_two_sides_within (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) (x : E) (hx : x ∈ p.boundary ℝ)
    (V : Set E) (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ W A B : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ IsConnected A ∧ IsConnected B ∧
      A ∪ B = W \ p.boundary ℝ ∧ p.boundary ℝ ∩ W ⊆ closure A ∧
      p.boundary ℝ ∩ W ⊆ closure B := by
  obtain ⟨a, b, ha, hb, hinter, U, hU, hxU, hUC⟩ := hp.qsg x hx
  obtain ⟨e, g, hg, U', hU', hxU', r7⟩ :=
    qsj hdim ha hb hinter
  let e' := e.trans (mpq g hg)
  have aQu (z : E) (hz : z ∈ U ∩ U') :
      z ∈ p.boundary ℝ ↔ (e' z).2 = 0 := by
    change z ∈ p.boundary ℝ ↔ (e z).2 - g (e z).1 = 0
    rw [sub_eq_zero]
    exact (hUC z hz.1).trans (r7 z hz.2)
  obtain ⟨W, A, B, hW, hxW, hWV, hA, hB, hlocal, hCA, hCB⟩ :=
    adlR e' (hU.inter hU')
      ⟨hxU, hxU'⟩ hx aQu hV hxV
  exact ⟨W, A, B, hW, hxW, fun _ hz => (hWV hz).2, hA, hB, hlocal, hCA, hCB⟩
theorem amq.exists_local_region_sides_within (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) (x : E) (hx : x ∈ p.boundary ℝ)
    (V : Set E) (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      IsConnected (W ∩ awZ p) ∧ IsConnected (W ∩ aHy p) ∧
      (W ∩ awZ p) ∪ (W ∩ aHy p) = W \ p.boundary ℝ := by
  obtain ⟨W, A, B, hW, hxW, hWV, hA, hB, hlocal, _, _⟩ :=
    hp.exists_local_two_sides_within hdim x hx V hV hxV
  obtain ⟨hI, hO, _, _, hdis, hcover, _, _, hIf, hOf⟩ := hp.cK2 hdim
  have hxOf : x ∈ frontier (aHy p) := hOf.symm ▸ hx
  obtain ⟨y, hyW, hyO⟩ := mem_closure_iff.mp (frontier_subset_closure hxOf) W hW hxW
  have nsz : y ∈ A ∪ B :=
    hlocal.symm ▸ (show y ∈ W \ p.boundary ℝ from ⟨hyW, hyO.1⟩)
  have ax8 (A B : Set E) (hA : IsConnected A) (hB : IsConnected B)
      (hlocal : A ∪ B = W \ p.boundary ℝ) (hyB : y ∈ B) :
      IsConnected (W ∩ awZ p) ∧ IsConnected (W ∩ aHy p) ∧
        (W ∩ awZ p) ∪ (W ∩ aHy p) = W \ p.boundary ℝ := by
    obtain ⟨hAI, hBO⟩ := iIo hI hO hdis hcover
      hW hxW (hIf.symm ▸ hx) hA.isPreconnected hB.isPreconnected hlocal ⟨y, hyB, hyO⟩
    obtain ⟨hAe, hBe⟩ := rVF hdis hcover hlocal hAI hBO
    exact ⟨hAe ▸ hA, hBe ▸ hB, hAe ▸ hBe ▸ hlocal⟩
  refine ⟨W, hW, hxW, hWV, ?_⟩
  rcases nsz with hyA | hyB
  · exact ax8 B A hB hA ((union_comm B A).trans hlocal) hyA
  · exact ax8 A B hA hB hlocal hyB
theorem amq.exists_local_regions_eq_of_boundary_agreement
    (hp : amq p) (hq : amq q) (hdim : Module.finrank ℝ E = 2)
    (fq : q.boundary ℝ ⊆ closure (awZ p))
    (x : E) (hx : x ∈ p.boundary ℝ) (V : Set E) (hV : IsOpen V) (hxV : x ∈ V)
    (heq : ∀ z ∈ V, z ∈ p.boundary ℝ ↔ z ∈ q.boundary ℝ) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      W ∩ awZ p = W ∩ awZ q ∧
      W ∩ aHy p = W ∩ aHy q := by
  obtain ⟨W, hW, hxW, hWV, hA, hB, hlocal⟩ :=
    hp.exists_local_region_sides_within hdim x hx V hV hxV
  obtain ⟨hIq, hOq, _, _, hdis, hcover, _, _, hIf, _⟩ := hq.cK2 hdim
  have rVG : (W ∩ awZ p) ∪ (W ∩ aHy p) =
      W \ q.boundary ℝ := by
    rw [hlocal]
    ext z
    constructor
    · rintro ⟨hzW, hzC⟩
      exact ⟨hzW, fun hz => hzC ((heq z (hWV hzW)).mpr hz)⟩
    · rintro ⟨hzW, hzC⟩
      exact ⟨hzW, fun hz => hzC ((heq z (hWV hzW)).mp hz)⟩
  have abY := hp.qsQ
    hq hdim fq
  obtain ⟨y, hyW, hyO⟩ := hB.nonempty
  obtain ⟨hAI, hBO⟩ := iIo hIq hOq hdis hcover
    hW hxW (hIf.symm ▸ (heq x hxV).mp hx) hA.isPreconnected hB.isPreconnected
    rVG ⟨y, ⟨hyW, hyO⟩, abY hyO⟩
  exact ⟨W, hW, hxW, hWV, rVF hdis hcover rVG hAI hBO⟩
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped ContDiff Manifold NNReal Topology
namespace PoincareMT.M25.abJ
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem adre [CompleteSpace E]
    (V : ℝ × E → E) {K L : ℝ≥0}
    (hK : LipschitzWith K (bHm V)) (hL : ∀ p, ‖bHm V p‖ ≤ L)
    (A : E →L[ℝ] F) (hA : ∀ p, A (V p) = 0) (s t : ℝ) (x : E) :
    A (cjL V hK hL s t x) = A x :=
  adqI (bHm V) hK hL
    (A.comp (ContinuousLinearMap.snd ℝ ℝ E)) hA (s, x) (t - s)
theorem adrf [FiniteDimensional ℝ E]
    {Q : Type*} {K U : Set (ℝ × E)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (V : ℝ × E → E) (hV : ContDiffOn ℝ ∞ V U)
    (A : E →L[ℝ] F) (hA : ∀ p ∈ U, A (V p) = 0)
    (c : ℝ → Q → E) {a b s : ℝ} (hs : s ∈ Ioo a b)
    (dd3 : ∀ q t, t ∈ Ioo a b → (t, c t q) ∈ K)
    (hc : ∀ q t, t ∈ Ioo a b → HasDerivAt (fun z => c z q) (V (t, c t q)) t) :
    ∃ Φ : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧
      (∀ x, Φ s x = x) ∧
      (∀ q t, t ∈ Ioo a b → Φ t (c s q) = c t q) ∧
      (∃ C : Set E, IsCompact C ∧ C ⊆ Prod.snd '' U ∧ ∀ t x, x ∉ C → Φ t x = x) ∧
      ∀ t x, A (Φ t x) = A x := by
  obtain ⟨W, hW, hWs, jZy, iJ, hWA⟩ :=
    adqg hK hU hKU V hV (fun _ => A) hA
  have hagree (p : ℝ × E) (hp : p ∈ K) : W p = V p :=
    (eventually_nhdsSet_iff_forall.mp iJ p hp).self_of_nhds
  obtain ⟨k, l, hk, hl⟩ := adp6 W hW hWs
  let Φ : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    fun t => adqa W hk hl hW hWs s t
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (nsU W hk hl hW hWs).comp
      (((contDiff_const (c := s)).prodMk contDiff_fst).prodMk contDiff_snd)
  · intro x
    exact nsW W hk hl s x
  · intro q t ht
    apply rVS W hk hl (fun z => c z q) hs ?_ ht
    intro z hz
    rw [hagree (z, c z q) (dd3 q z hz)]
    exact hc q z hz
  · refine ⟨Prod.snd '' tsupport W, hWs.isCompact.image continuous_snd,
      image_mono jZy, ?_⟩
    intro t x hx
    apply adqj W hk hl x ?_ s t
    intro u
    apply image_eq_zero_of_notMem_tsupport
    intro hp
    exact hx ⟨(u, x), hp, rfl⟩
  · intro t x
    exact adre W hk hl A hWA s t x
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
theorem zR8
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (d : OpenPartialHomeomorph E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real} (hpb : h p < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, h (d x) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = p)
    {ε : Real} (hε : 0 < ε) (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hTs : T.source = univ ×ˢ Ioo (-ε) ε)
    (hTh : ∀ q t, t ∈ Ioo (-ε) ε → h (T (q, t)) = b + t)
    (hTc : range (fun q : S1 => T (q, 0)) = d '' sphere (0 : E2) 1)
    (bwA : ∀ q : S1, ∀ t ∈ Ioo (-ε) 0, T (q, t) ∈ d '' ball 0 1) :
    ∃ δ : Real, 0 < δ ∧ δ < ε ∧
      ∀ t ∈ Icc (-δ) 0,
        (d '' closedBall 0 1) ∩ h ⁻¹' {b + t} = range (fun q : S1 => T (q, t)) := by
  let K := d '' closedBall (0 : E2) 1
  have hK : IsCompact K :=
    (isCompact_closedBall 0 1).image_of_continuousOn (d.continuousOn.mono hds)
  obtain ⟨_, _, _, hlt⟩ :=
    eAs hh d hds hp hpb fq hunique
  have cW : frontier K ⊆ T.target := by
    rw [← d.bF5 hds rfl, ← hTc]
    rintro _ ⟨q, rfl⟩
    apply T.map_source
    rw [hTs]
    exact ⟨mem_univ _, ⟨neg_lt_zero.mpr hε, hε⟩⟩
  have nW (x : S2) (hx : x ∈ K \ T.target) : h x < b := by
    apply hlt
    rw [d.cbD hds rfl]
    exact (mem_interior_iff_notMem_frontier hx.1).mpr (fun hxf => hx.2 (cW hxf))
  have o8 : ∃ η : Real, 0 < η ∧ ∀ x ∈ K, b - η ≤ h x → x ∈ T.target := by
    by_cases hne : (K \ T.target).Nonempty
    · obtain ⟨q, hq, c7X⟩ := (hK.diff T.open_target).exists_isMaxOn hne hh.continuous.continuousOn
      have hqb := nW q hq
      refine ⟨(b - h q) / 2, by linarith, ?_⟩
      intro x hx hxh
      by_contra hxt
      have : h x ≤ h q := c7X ⟨hx, hxt⟩
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx _
      by_contra hxt
      exact hne ⟨x, hx, hxt⟩
  obtain ⟨η, hη, hηT⟩ := o8
  let δ := min η ε / 2
  have hδ : 0 < δ := half_pos (lt_min hη hε)
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_right η ε]
  have hδη : δ ≤ η := by dsimp [δ]; linarith [min_le_left η ε]
  refine ⟨δ, hδ, hδε, ?_⟩
  intro t ht
  have htε : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  ext x
  constructor
  · rintro ⟨hx, hxh⟩
    change h x = b + t at hxh
    have hxt := hηT x hx (by linarith [ht.1])
    have ax7 := T.map_target hxt
    rw [hTs] at ax7
    have hhx := hTh (T.symm x).1 (T.symm x).2 ax7.2
    rw [T.right_inv hxt] at hhx
    have htime : (T.symm x).2 = t := by linarith
    refine ⟨(T.symm x).1, ?_⟩
    rw [← htime]
    exact T.right_inv hxt
  · rintro ⟨q, rfl⟩
    refine ⟨?_, hTh q t htε⟩
    rcases lt_or_eq_of_le ht.2 with htn | rfl
    · exact image_mono ball_subset_closedBall (bwA q t ⟨htε.1, htn⟩)
    · exact image_mono sphere_subset_closedBall (hTc ▸ mem_range_self q)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing.Model
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open Saddle.Nested
theorem zOz (p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height p = 0) :
    ∃ e : OpenPartialHomeomorph E2 S2, ∃ σ : Fin 2 → Real,
      (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, Saddle.Nested.height (e x) =
        Saddle.Nested.height p + ∑ i : Fin 2, σ i * x i ^ 2 := by
  classical
  obtain ⟨hy, hc⟩ := c3K hp
  have hn : ((p : E3) 0)^2 = 1-((p : E3) 2)^2 := by
    have hh := EuclideanSpace.norm_sq_eq (p : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy] at hh
    linarith
  have hx : (p : E3) 0 ≠ 0 := by
    intro hx
    rw [hx] at hc
    have hz : (p : E3) 2 = 0 := by linarith
    rw [hx, hz] at hn
    norm_num at hn
  have hz : 0 < 1-((p : E3) 2)^2 := by nlinarith [sq_pos_of_ne_zero hx]
  let positive : Bool := decide (0 < (p : E3) 0)
  let a : Real := if positive then 3/10 else -(3/10)
  have ha : a = -(3/10 : Real) ∨ a = 3/10 := by
    dsimp [a]
    split_ifs <;> simp
  have hroot : a0b ((p : E3) 2) = |(p : E3) 0| := by
    unfold a0b
    rw [← hn, Real.sqrt_sq_eq_abs]
  have cKq : (if positive then a0b ((p : E3) 2)
      else -a0b ((p : E3) 2)) = (p : E3) 0 := by
    rw [hroot]
    by_cases hpos : 0 < (p : E3) 0
    · simp [positive, hpos, abs_of_pos hpos]
    · simp [positive, hpos, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hx)]
  have aqb : a0b ((p : E3) 2) * (2*(p : E3) 2-1) = -a*(p : E3) 2 := by
    rw [hroot]
    by_cases hpos : 0 < (p : E3) 0
    · simp only [a, positive, hpos, decide_true, ↓reduceIte, abs_of_pos hpos]
      linarith
    · simp only [a, positive, hpos, decide_false, Bool.false_eq_true, ↓reduceIte,
        abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hx)]
      nlinarith
  let C := dWD positive ((p : E3) 2)
  have hC0 : C 0 = p := by
    apply Subtype.ext
    rw [qxg positive hz, cKq]
    ext i
    fin_cases i <;> simp [hy]
  obtain ⟨Q, s, t, hs, ht, hQ0, hQz, hQU, hQ, hQi, zF⟩ :=
    zOA ha hz aqb
  let e := Q.trans C
  have he (x : E2) : e x = C (Q x) := rfl
  have hCs : C.source = bhL ((p : E3) 2) := mvj _ _
  let σ : Fin 2 → Real := ![s, t]
  refine ⟨e, σ, ?_, ⟨hQ0, hCs ▸ hQU hQ0⟩,
    by rw [he, hQz, hC0], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hs
    · exact ht
  · exact (qxh positive _).comp
      (hQ.contMDiffOn.mono inter_subset_left) (fun _ hx => hx.2)
  · exact hQi.contMDiffOn.comp ((qxi positive _).mono inter_subset_left)
      (fun _ hx => hx.2)
  · intro x hx
    have hbase : cv0 a ((p : E3) 2) 0 = Saddle.Nested.height p := by
      rw [← qxo positive (by simpa [bhL] using hz)]
      exact congrArg Saddle.Nested.height hC0
    change Saddle.Nested.height (C (Q x)) = _
    rw [qxo positive (hQU hx.1), zF x hx.1, hbase]
    simp only [σ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
end Poincare.Manifold.kG.Saddle.af4.Closing.Model
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
def agC (r : Real) : Set E2 := {x | |x 0| ≤ r ∧ |x 1| ≤ r}
def aiU (r : Real) : Set E2 := {x | |x 0| < r ∧ |x 1| < r}
def contact (r : Real) (i : Fin 2 × Fin 2) : E2 :=
  WithLp.toLp 2 ![if i.1 = 0 then r else -r, if i.2 = 0 then r else -r]
theorem zLc (r : Real) : IsClosed (agC r) :=
  (isClosed_le ((EuclideanSpace.proj 0).continuous.abs) continuous_const).inter
    (isClosed_le ((EuclideanSpace.proj 1).continuous.abs) continuous_const)
theorem drY (r : Real) : IsOpen (aiU r) :=
  (isOpen_lt ((EuclideanSpace.proj 0).continuous.abs) continuous_const).inter
    (isOpen_lt ((EuclideanSpace.proj 1).continuous.abs) continuous_const)
theorem bJP (r : Real) : aiU r ⊆ agC r :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩
theorem mur {r : Real} (hr : 0 < r) : (0 : E2) ∈ aiU r := by
  simpa [aiU] using And.intro hr hr
theorem eeB {r : Real} (hr : 0 ≤ r) :
    agC r ⊆ closedBall 0 (2 * r) := by
  intro x hx
  have h0 := (sq_le_sq₀ (abs_nonneg (x 0)) hr).mpr hx.1
  have h1 := (sq_le_sq₀ (abs_nonneg (x 1)) hr).mpr hx.2
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x
  rw [sq_abs] at h0 h1
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg x]
theorem gNM {r : Real} (hr : 0 ≤ r) : IsCompact (agC r) :=
  (isCompact_closedBall (0 : E2) (2 * r)).of_isClosed_subset
    (zLc r) (eeB hr)
theorem c3N {r : Real} (hr : 0 < r) (i : Fin 2 × Fin 2) :
    contact r i ∈ agC r \ aiU r ∧
      (contact r i) 0 ^ 2 = (contact r i) 1 ^ 2 := by
  rcases i with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [contact, agC, aiU, abs_of_pos hr]
theorem qvA {r : Real} (hr : 0 < r) : Function.Injective (contact r) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have h0 := congrArg (fun x : E2 => x 0) h
  have h1 := congrArg (fun x : E2 => x 1) h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [contact] at h0 h1 ⊢ <;> linarith
theorem iG1 {r : Real} (hr : 0 < r) :
    (agC r \ aiU r) ∩ {x : E2 | x 0 ^ 2 = x 1 ^ 2} =
      range (contact r) := by
  ext x
  constructor
  · rintro ⟨⟨hx, hxo⟩, heq⟩
    have habs : |x 0| = |x 1| :=
      (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
        (by simpa only [sq_abs, mem_ofPred_eq] using heq)
    have h0 : |x 0| = r := by
      by_contra hne
      have hlt := lt_of_le_of_ne hx.1 hne
      exact hxo ⟨hlt, habs ▸ hlt⟩
    have h1 : |x 1| = r := habs ▸ h0
    rcases (abs_eq hr.le).mp h0 with h0 | h0 <;>
      rcases (abs_eq hr.le).mp h1 with h1 | h1
    · refine ⟨(0, 0), ?_⟩
      ext i
      fin_cases i <;> simp [contact, h0, h1]
    · refine ⟨(0, 1), ?_⟩
      ext i
      fin_cases i <;> simp [contact, h0, h1]
    · refine ⟨(1, 0), ?_⟩
      ext i
      fin_cases i <;> simp [contact, h0, h1]
    · refine ⟨(1, 1), ?_⟩
      ext i
      fin_cases i <;> simp [contact, h0, h1]
  · rintro ⟨i, rfl⟩
    exact c3N hr i
theorem zLb {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph E2 M) (he0 : 0 ∈ e.source) :
    ∃ r : Real, 0 < r ∧ agC r ⊆ e.source := by
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he0)
  refine ⟨R / 4, by positivity, ?_⟩
  intro x hx
  apply hRs
  have hn := eeB (show 0 ≤ R / 4 by positivity) hx
  rw [mem_closedBall_zero_iff] at hn
  rw [mem_ball_zero_iff]
  linarith
theorem muq {M : Type*} [TopologicalSpace M]
    {h : M → Real} (e : OpenPartialHomeomorph E2 M) {r c : Real}
    (hr : 0 < r) (hrs : agC r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2) :
    e '' (agC r ∩ {x : E2 | x 0 ^ 2 = x 1 ^ 2}) ⊆
      connectedComponentIn (h ⁻¹' {c}) (e 0) := by
  let K := agC r ∩ {x : E2 | x 0 ^ 2 = x 1 ^ 2}
  have hzero : (0 : E2) ∈ K := by simp [K, agC, hr.le]
  have ab8 : StarConvex Real (0 : E2) K := by
    intro x hx a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    simp only [smul_zero, zero_add]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change |b * x 0| ≤ r
      rw [abs_mul, abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_left hx.1.1 hb).trans (by nlinarith)
    · change |b * x 1| ≤ r
      rw [abs_mul, abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_left hx.1.2 hb).trans (by nlinarith)
    · change (b * x 0) ^ 2 = (b * x 1) ^ 2
      rw [mul_pow, mul_pow, hx.2]
  have hconn : IsPreconnected (e '' K) :=
    (ab8.isPathConnected hzero).isConnected.isPreconnected.image e
      (e.continuousOn.mono (inter_subset_left.trans hrs))
  apply hconn.subset_connectedComponentIn (mem_image_of_mem e hzero)
  rintro q ⟨x, hx, rfl⟩
  change h (e x) = c
  rw [zF x (hrs hx.1), hx.2]
  ring
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem mpZ {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8)) :
    height p < (41 / 40 : Real) := by
  obtain ⟨hy, hc⟩ := c3K hp
  have hn : ((p : E3) 0)^2 + ((p : E3) 2)^2 = 1 := by
    have hn := EuclideanSpace.norm_sq_eq (p : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy] at hn
    exact hn.symm
  have hx : (p : E3) 0 < 0 := by
    by_contra hh
    have hmul : 0 ≤ (p : E3) 0 * (2 * (p : E3) 2 - 1) :=
      mul_nonneg (le_of_not_gt hh) (by linarith [hz.1])
    nlinarith [hz.1]
  have hxb : (p : E3) 0 < -(3 / 4 : Real) := by nlinarith [hz.1, hz.2]
  rw [bga, hy]
  nlinarith [sq_nonneg ((p : E3) 2 - 1 / 2)]
theorem gNO {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0)
    (hpz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8))
    (q : S2) (hq : height q ∈ Icc (1 : Real) (13 / 10)) :
    mfderiv (𝓡 2) 𝓘(Real, Real) height q = 0 ↔ q = p := by
  constructor
  · intro de0
    exact gNP de0 hp
      (Ioo_subset_Icc_self (qqM de0 hq))
      (Ioo_subset_Icc_self hpz)
  · rintro rfl
    exact hp
theorem f2Y :
    ∃ p : S2,
      (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8) ∧
      height p ∈ Ioo (1 : Real) (41 / 40) ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 ∧
      ∀ q : S2, height q ∈ Icc (1 : Real) (13 / 10) →
        (mfderiv (𝓡 2) 𝓘(Real, Real) height q = 0 ↔ q = p) := by
  obtain ⟨p, hl, hu, _, _, hp, hh⟩ := quN
  exact ⟨p, ⟨hl, hu⟩, ⟨hh, mpZ hp ⟨hl, hu⟩⟩,
    hp, gNO hp ⟨hl, hu⟩⟩
theorem zKS (q : S2) (hq : height q = 1 ∨ height q = 13 / 10) :
    mfderiv (𝓡 2) 𝓘(Real, Real) height q ≠ 0 := by
  obtain ⟨p, _, hh, _, hunique⟩ := f2Y
  intro aqb
  have sW : height q ∈ Icc (1 : Real) (13 / 10) := by
    rcases hq with hq | hq <;> rw [hq] <;> constructor <;> norm_num
  have he := (hunique q sW).mp aqb
  subst q
  rcases hq with hq | hq <;> linarith [hh.1, hh.2]
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
open Set
namespace Poincare.Manifold.kG.Plane
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
def aBo (p : Polygon E n) (k : Fin n) : Set E :=
  convexHull ℝ {p k, p ((finRotate n).symm k), p (finRotate n k)}
def eez (p : Polygon E n) (k : Fin n) : Prop :=
  aBo p k ∩ p.boundary ℝ =
    segment ℝ (p k) (p ((finRotate n).symm k)) ∪ segment ℝ (p k) (p (finRotate n k))
end Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ}
theorem msu (p : Polygon E n) (k : Fin n) :
    segment ℝ (p k) (p ((finRotate n).symm k)) ∪ segment ℝ (p k) (p (finRotate n k)) ⊆
      aBo p k ∩ p.boundary ℝ := by
  have hk : p k ∈ ({p k, p ((finRotate n).symm k), p (finRotate n k)} : Set E) := by simp
  have hpred : p ((finRotate n).symm k) ∈
      ({p k, p ((finRotate n).symm k), p (finRotate n k)} : Set E) := by simp
  have hsucc : p (finRotate n k) ∈
      ({p k, p ((finRotate n).symm k), p (finRotate n k)} : Set E) := by simp
  intro x hx
  rcases hx with hx | hx
  · refine ⟨segment_subset_convexHull hk hpred hx, ?_⟩
    apply bGN p ((finRotate n).symm k)
    rw [aRu, Equiv.apply_symm_apply, segment_symm]
    exact hx
  · refine ⟨segment_subset_convexHull hk hsucc hx, ?_⟩
    apply bGN p k
    rw [aRu]
    exact hx
theorem amq.zE9 [FiniteDimensional ℝ E]
    {p : Polygon E n} {q : Polygon E m} (hq : amq q)
    (hdim : Module.finrank ℝ E = 2) (k : Fin m) (l : Fin n)
    (hk : q k = p l)
    (hpred : q ((finRotate m).symm k) = p ((finRotate n).symm l))
    (hsucc : q (finRotate m k) = p (finRotate n l))
    (hI : awZ q ⊆ awZ p)
    (hT : aBo q k ⊆ closure (awZ q))
    (had : eez q k) :
    eez p l ∧ aBo p l ⊆ closure (awZ p) := by
  have hTeq : aBo q k = aBo p l := by
    unfold aBo
    rw [hk, hpred, hsucc]
  refine ⟨?_, ?_⟩
  · change aBo p l ∩ p.boundary ℝ = _
    apply subset_antisymm _ (msu p l)
    rintro x ⟨hxT, hxB⟩
    have qsz : x ∈ aBo q k := hTeq.symm ▸ hxT
    have hxq := hT qsz
    rw [hq.frf hdim] at hxq
    rcases hxq with hxq | hxq
    · exact ((hI hxq).1 hxB).elim
    · have hxC : x ∈ aBo q k ∩ q.boundary ℝ := ⟨qsz, hxq⟩
      change aBo q k ∩ q.boundary ℝ = _ at had
      rw [had] at hxC
      simpa only [hk, hpred, hsucc] using hxC
  · rw [← hTeq]
    exact hT.trans (closure_mono hI)
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {n : ℕ}
theorem qsv (a : Fin n) (m : ℕ) (j : Fin (m + 1))
    (hj : j ≠ Fin.last m) :
    aN4 a m (finRotate (m + 1) j) = finRotate n (aN4 a m j) := by
  revert hj
  refine Fin.lastCases ?_ (fun i => ?_) j
  · intro h
    exact (h rfl).elim
  · intro _
    rw [show finRotate (m + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt,
      ez6]
theorem zEZ (a : Fin n) (m : ℕ) (j : Fin (m + 1)) (hj : j ≠ 0) :
    aN4 a m ((finRotate (m + 1)).symm j) =
      (finRotate n).symm (aN4 a m j) := by
  have hlast : (finRotate (m + 1)).symm j ≠ Fin.last m := by
    intro h
    have heq := congrArg (finRotate (m + 1)) h
    rw [Equiv.apply_symm_apply, finRotate_last] at heq
    exact hj heq
  have h := qsv a m ((finRotate (m + 1)).symm j) hlast
  rw [Equiv.apply_symm_apply] at h
  simpa only [Equiv.symm_apply_apply] using (congrArg (finRotate n).symm h).symm
theorem qsw (a b : Fin n) (hab : b ≠ a)
    (j : Fin (atr a b + 1)) (hj0 : j ≠ 0)
    (bIF : j ≠ Fin.last (atr a b)) (i : Fin n)
    (hi : atr b i < atr b a) :
    aN4 a (atr a b) j ≠ i ∧
      aN4 a (atr a b) j ≠ finRotate n i := by
  have hinj := iIh a (cK1 a b)
  have hlast : aN4 a (atr a b) (Fin.last (atr a b)) = b := by
    rw [f3w, cUs]
  have hna : aN4 a (atr a b) j ≠ a := by
    intro h
    exact hj0 (hinj (h.trans (msk a _).symm))
  have hnb : aN4 a (atr a b) j ≠ b := by
    intro h
    exact bIF (hinj (h.trans hlast.symm))
  have hout : aN4 a (atr a b) j ∉
      range (aN4 b (atr b a)) := by
    intro h
    have rP : aN4 a (atr a b) j ∈ ({a, b} : Set (Fin n)) :=
      qst a b hab ▸ ⟨⟨j, rfl⟩, h⟩
    exact rP.elim hna hnb
  obtain ⟨t, ht⟩ :=
    (fre b _ (cK1 b a) i).mpr hi
  change aN4 b (atr b a) t.castSucc = i at ht
  have hiA : i ∈ range (aN4 b (atr b a)) := ⟨t.castSucc, ht⟩
  have hrA : finRotate n i ∈ range (aN4 b (atr b a)) := by
    refine ⟨t.succ, ?_⟩
    rw [ez6, ht]
  exact ⟨fun h => hout (h.symm ▸ hiA), fun h => hout (h.symm ▸ hrA)⟩
theorem amq.zE0 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Polygon E n} (hp : amq p) (a b : Fin n)
    (hq : amq (ez8 p a b)) (hdim : Module.finrank ℝ E = 2)
    (acW : segment ℝ (p a) (p b) ⊆ closure (awZ p)) :
    awZ (ez8 p a b) ⊆ awZ p ∧
      closure (awZ (ez8 p a b)) ⊆ closure (awZ p) := by
  apply hp.msp hq hdim
  rw [zET]
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨_, biI⟩ := mem_iUnion.mp hi
    rw [hp.frf hdim]
    exact Or.inr (bGN p i biI)
  · exact acW hx
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Topology
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
theorem amq.zFN {p : Polygon E n}
    (hp : amq p) (k : Fin n) :
    ∃ U : Set E, IsOpen U ∧ p k ∈ U ∧ ∀ z ∈ U,
      z ∈ p.boundary ℝ ↔ z ∈ segment ℝ (p k) (p ((finRotate n).symm k)) ∪
        segment ℝ (p k) (p (finRotate n k)) := by
  classical
  let j := (finRotate n).symm k
  have hjk : finRotate n j = k := (finRotate n).apply_symm_apply k
  obtain ⟨U, hU, hkU, hlocal⟩ := gOj
    (p.edgeSet ℝ) (fun i => (eYH p i).isClosed) {j, k} (p k) (by
      intro i hi
      rcases (hp.aVV k i).mp hi with hki | hki
      · exact Or.inr hki.symm
      · exact Or.inl ((finRotate n).injective (hki.symm.trans hjk.symm)))
  have fqH : segment ℝ (p k) (p j) = p.edgeSet ℝ j := by
    rw [aRu, hjk, segment_symm]
  have fqI : segment ℝ (p k) (p (finRotate n k)) = p.edgeSet ℝ k :=
    (aRu p k).symm
  refine ⟨U, hU, hkU, ?_⟩
  intro z hz
  change z ∈ ⋃ i, p.edgeSet ℝ i ↔ _
  rw [hlocal z hz, fqH, fqI]
  simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, mem_union]
theorem amq.qsy [FiniteDimensional ℝ E]
    {p : Polygon E n} (hp : amq p) (hdim : Module.finrank ℝ E = 2)
    (k : Fin n)
    (hli : LinearIndependent ℝ
      ![p ((finRotate n).symm k) - p k, p (finRotate n k) - p k])
    (X : E →L[ℝ] ℝ) (hX : Function.Surjective X)
    (hsupport : ∀ j, X (p k) ≤ X (p j)) :
    ∃ f : E ≃ᴬ[ℝ] (ℝ × ℝ),
      f (p k) = (0, 0) ∧ f (p ((finRotate n).symm k)) = (1, 0) ∧
      f (p (finRotate n k)) = (0, 1) ∧ ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      f ⁻¹' (Ioo 0 r ×ˢ Ioo 0 r) ⊆ awZ p ∧
      f ⁻¹' (Icc 0 r ×ˢ Icc 0 r) ⊆ closure (awZ p) := by
  let q := p k
  let a := p ((finRotate n).symm k)
  let b := p (finRotate n k)
  obtain ⟨U, hU, hqU, hlocal⟩ := hp.zFN k
  obtain ⟨f, hfq, hfa, hfb⟩ := msH hdim hli
  change f q = (0, 0) at hfq
  change f a = (1, 0) at hfa
  change f b = (0, 1) at hfb
  have himage (c : E) : f '' segment ℝ q c = segment ℝ (0, 0) (f c) := by
    have hi := image_segment ℝ f.toAffineEquiv.toAffineMap q c
    change f '' segment ℝ q c = segment ℝ (f q) (f c) at hi
    simpa only [hfq] using hi
  have hmem (c z : E) : z ∈ segment ℝ q c ↔ f z ∈ segment ℝ (0, 0) (f c) := by
    rw [← himage]
    constructor
    · exact mem_image_of_mem f
    · rintro ⟨w, hw, hew⟩
      exact f.injective hew ▸ hw
  have qsS (z : E) (hz : z ∈ U) : z ∈ p.boundary ℝ ↔ f z ∈ by5 := by
    exact (hlocal z hz).trans (by
      simpa only [by5, mem_union, hfa, hfb] using or_congr (hmem a z) (hmem b z))
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp (f.toHomeomorph.isOpenMap U hU) (0, 0)
    (by rw [← hfq]; exact mem_image_of_mem f hqU)
  let r := min ρ 1
  have hr : 0 < r := lt_min hρ zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  let W0 : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
  let A0 : Set (ℝ × ℝ) := Ioo 0 r ×ˢ Ioo 0 r
  let B0 : Set (ℝ × ℝ) :=
    (Ioo (-r) 0 ×ˢ Ioo (-r) r) ∪ (Ioo (-r) r ×ˢ Ioo (-r) 0)
  have eAa := zFO hr hr1
  change IsOpen W0 ∧ (0, 0) ∈ W0 ∧ IsPreconnected A0 ∧ IsPreconnected B0 ∧
    A0 ∪ B0 = W0 \ by5 at eAa
  obtain ⟨hW0, h0W, hA0, hB0, msI⟩ := eAa
  have dVJ : W0 = ball (0, 0) r := by
    rw [← ball_prod_same, Real.ball_zero_eq_Ioo]
  have hWU : f ⁻¹' W0 ⊆ U := by
    intro z hz
    have him : f z ∈ f '' U := hρU
      (ball_subset_ball (min_le_left ρ 1) (dVJ ▸ hz))
    obtain ⟨w, hw, hew⟩ := him
    exact f.injective hew ▸ hw
  have hAB : (f ⁻¹' A0) ∪ (f ⁻¹' B0) = (f ⁻¹' W0) \ p.boundary ℝ := by
    ext z
    change f z ∈ A0 ∪ B0 ↔ f z ∈ W0 ∧ z ∉ p.boundary ℝ
    rw [msI]
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨hz, fun hzC => hc ((qsS z (hWU hz)).mp hzC)⟩
    · rintro ⟨hz, hc⟩
      exact ⟨hz, fun hzC => hc ((qsS z (hWU hz)).mpr hzC)⟩
  have hu : 0 ≤ X (a - q) := by
    simpa only [map_sub, sub_nonneg] using hsupport ((finRotate n).symm k)
  have hv : 0 ≤ X (b - q) := by
    simpa only [map_sub, sub_nonneg] using hsupport (finRotate n k)
  have hpos : 0 < X (a - q) ∨ 0 < X (b - q) := by
    rcases lt_or_eq_of_le hu with h | h
    · exact Or.inl h
    rcases lt_or_eq_of_le hv with h' | h'
    · exact Or.inr h'
    have hspan : Submodule.span ℝ (range ![a - q, b - q]) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank' (by simp [hdim])
    have hker : Submodule.span ℝ (range ![a - q, b - q]) ≤ X.toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro w ⟨i, rfl⟩
      fin_cases i
      · exact h.symm
      · exact h'.symm
    rw [hspan] at hker
    obtain ⟨w, hw⟩ := hX 1
    have hzero : X w = 0 := hker (Submodule.mem_top : w ∈ (⊤ : Submodule ℝ E))
    rw [hw] at hzero
    exact (one_ne_zero hzero).elim
  have qsT (c : E) (t : ℝ) :
      f (AffineMap.lineMap q c t) = AffineMap.lineMap (0, 0) (f c) t := by
    have h := f.toAffineEquiv.toAffineMap.apply_lineMap q c t
    change f (AffineMap.lineMap q c t) = AffineMap.lineMap (f q) (f c) t at h
    simpa only [hfq] using h
  have w8 (c : E) (hc : 0 < X (c - q)) :
      X (AffineMap.lineMap q c (-r / 2)) < X q := by
    rw [AffineMap.lineMap_apply_module', map_add, map_smul]
    change (-r / 2) * X (c - q) + X q < X q
    have hneg : (-r / 2) * X (c - q) < 0 :=
      mul_neg_of_neg_of_pos (show -r / 2 < 0 by linarith) hc
    linarith
  have hBO : ((f ⁻¹' B0) ∩ aHy p).Nonempty := by
    have hmid : -r < -r / 2 ∧ -r / 2 < 0 := by constructor <;> linarith
    have hneg : -r < 0 := neg_neg_of_pos hr
    rcases hpos with ha | hb
    · let z := AffineMap.lineMap q a (-r / 2)
      have hfz : f z = (-r / 2, 0) := by
        rw [qsT, hfa]
        ext <;> simp [AffineMap.lineMap_apply_module]
      refine ⟨z, ?_, j60 p X hX (X q) hsupport (w8 a ha)⟩
      change f z ∈ B0
      rw [hfz]
      exact Or.inl ⟨hmid, hneg, hr⟩
    · let z := AffineMap.lineMap q b (-r / 2)
      have hfz : f z = (0, -r / 2) := by
        rw [qsT, hfb]
        ext <;> simp [AffineMap.lineMap_apply_module]
      refine ⟨z, ?_, j60 p X hX (X q) hsupport (w8 b hb)⟩
      change f z ∈ B0
      rw [hfz]
      exact Or.inr ⟨⟨hneg, hr⟩, hmid⟩
  obtain ⟨hI, hO, _, _, hIO, hcover, _, _, cW, _⟩ := hp.cK2 hdim
  have aCe : q ∈ frontier (awZ p) := by
    rw [cW]
    exact cDn p k
  have hqW : q ∈ f ⁻¹' W0 := by
    change f q ∈ W0
    rw [hfq]
    exact h0W
  have hAI := (iIo hI hO hIO hcover
    (hW0.preimage f.continuous) hqW aCe
    (f.toHomeomorph.isPreconnected_preimage.mpr hA0)
    (f.toHomeomorph.isPreconnected_preimage.mpr hB0) hAB hBO).1
  refine ⟨f, hfq, hfa, hfb, r, hr, hr1, hAI, ?_⟩
  have hclosure := closure_mono hAI
  rw [← f.toHomeomorph.preimage_closure] at hclosure
  change f ⁻¹' closure A0 ⊆ closure (awZ p) at hclosure
  simpa only [A0, closure_prod_eq, closure_Ioo hr.ne] using hclosure
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {p : Polygon E n}
theorem amq.zFA
    (hp : amq p) (hdim : Module.finrank ℝ E = 2) {C : Set E}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (hbounded : Bornology.IsBounded C)
    (hint : (interior C).Nonempty) (cW : p.boundary ℝ = frontier C) :
    awZ p = interior C := by
  have aJM : interior C ∪ Cᶜ = (p.boundary ℝ)ᶜ := by
    rw [cW, hclosed.frontier_eq]
    ext x
    simp only [mem_union, mem_compl_iff, mem_sdiff]
    tauto
  have dG0 : Disjoint (interior C) Cᶜ :=
    Set.disjoint_left.mpr fun _ hx hnot => hnot (interior_subset hx)
  obtain ⟨hI, hO, _, hOp, hdis, hcover, _, hOb, _⟩ := hp.cK2 hdim
  have b0w : aHy p ⊆ Cᶜ := by
    have f1d : aHy p ⊆ interior C ∪ Cᶜ := by
      rw [aJM]
      exact fun _ hx => hx.1
    rcases hOp.isConnected.isPreconnected.subset_or_subset isOpen_interior hclosed.isOpen_compl
        dG0 f1d with h | h
    · exact (hOb (hbounded.subset (h.trans interior_subset))).elim
    · exact h
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hdim]
    norm_num
  have hCc : IsPathConnected Cᶜ := by
    simpa only [hclosed.closure_eq] using
      zFB hrank hconv hint hbounded
  have btb : Cᶜ ⊆ awZ p ∪ aHy p := by
    rw [hcover]
    intro x hx hxB
    exact hx (hclosed.frontier_subset (cW ▸ hxB))
  obtain ⟨z, hz⟩ := hOp.isConnected.nonempty
  have zFC : Cᶜ ⊆ aHy p :=
    hCc.isConnected.isPreconnected.subset_right_of_subset_union
      hI hO hdis btb ⟨z, b0w hz, hz⟩
  apply subset_antisymm
  · intro x hx
    have bci : x ∈ interior C ∪ Cᶜ := aJM.symm ▸ hx.1
    exact bci.resolve_right fun hxc => Set.disjoint_left.mp hdis hx (zFC hxc)
  · intro x hx
    have hxB : x ∉ p.boundary ℝ := by
      change x ∈ (p.boundary ℝ)ᶜ
      rw [← aJM]
      exact Or.inl hx
    have bci : x ∈ awZ p ∪ aHy p := hcover.symm ▸ hxB
    exact bci.resolve_right fun xQ => b0w xQ (interior_subset hx)
theorem amq.zFD {p : Polygon E 3}
    (hp : amq p) (hdim : Module.finrank ℝ E = 2) :
    awZ p = interior (convexHull ℝ (range p)) := by
  have hcompact := (finite_range p).isCompact_convexHull ℝ
  exact hp.zFA hdim hcompact.isClosed
    (convex_convexHull ℝ _) hcompact.isBounded
    ⟨_, (hp.msE hdim).centroid_mem_interior_convexHull⟩
    (hp.zFE hdim)
theorem amq.msv {p : Polygon E 3}
    (hp : amq p) (hdim : Module.finrank ℝ E = 2) :
    closure (awZ p) = convexHull ℝ (range p) := by
  rw [hp.zFD hdim,
    (convex_convexHull ℝ (range p)).closure_interior_eq_closure_of_nonempty_interior
      ⟨_, (hp.msE hdim).centroid_mem_interior_convexHull⟩,
    ((finite_range p).isCompact_convexHull ℝ).isClosed.closure_eq]
end Poincare.Manifold.kG.Plane
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
private instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
theorem zvp {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (aqC : δ < 2 / 9)
    (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ)
    (hρ : ContDiff ℝ ∞ ρ) (hder : ∀ t, |deriv ρ t| ≤ 1) :
    ∃ R : sphere (0 : ℂ) 1 → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ R ∧
      (∀ q, R q ∈ Icc (1 / 4 : ℝ) 1) ∧
      range (aFU ρ aP2) =
        range (fun q : sphere (0 : ℂ) 1 => R q • (q : ℂ)) := by
  have aiw : δ < 1 / 4 := by linarith
  have hτ : 0 < 2 * Real.pi := by positivity
  have hγ := qn6 hδ aiw htail hbound hρ
  have hγ0 (s : ℝ) : aFU ρ aP2 s ≠ 0 := by
    have h := (qn7 aiw htail hbound s).1
    intro hz
    rw [hz, norm_zero] at h
    linarith
  obtain ⟨β, hβ, hαβ, hβα, ezt⟩ :=
    zvq hδ aqC htail hbound hρ hder
  let H : ℝ → ℝ := fun s => ‖aFU ρ aP2 (β s)‖
  have hH : ContDiff ℝ ∞ H := (hγ.comp hβ).norm ℝ (fun s => hγ0 (β s))
  have fIe : Periodic H (2 * Real.pi) := by
    intro s
    dsimp only [H]
    rw [ezt, qn8 ρ]
  let e := LinearIsometryEquiv.refl ℝ ℂ
  let R : sphere (0 : ℂ) 1 → ℝ := dV9 (2 * Real.pi) e H
  have hR : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ R := by
    have h := j5m (V := ℝ) hτ e
      (fun _ => H) (hH.comp contDiff_snd) (fun _ => fIe)
    have hj : ContMDiff (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (fun q : sphere (0 : ℂ) 1 => ((0 : ℝ), q)) :=
      contMDiff_const.prodMk contMDiff_id
    exact h.comp (f := fun q : sphere (0 : ℂ) 1 => ((0 : ℝ), q)) hj
  have zvr (s : ℝ) : R (aSl e s) = H s := by
    simpa only [div_self hτ.ne', one_mul] using
      f2L hτ e fIe s
  have oA (s : ℝ) : aFU ρ aP2 (β s) =
      R (aSl e s) • (aSl e s : ℂ) := by
    have h := zvs (aFU ρ aP2 (β s))
      (2 * Real.pi / 3 * β s)
    change (‖aFU ρ aP2 (β s)‖ : ℂ) *
      (Circle.exp (deV ρ (β s)) : ℂ) = _ at h
    rw [hαβ] at h
    rw [zvr]
    exact h.symm
  refine ⟨R, hR, (fun q => qn7 aiw htail hbound _), ?_⟩
  apply Subset.antisymm
  · rintro z ⟨t, rfl⟩
    exact ⟨aSl e (deV ρ t),
      (oA (deV ρ t)).symm.trans (congrArg _ (hβα t))⟩
  · rintro z ⟨q, rfl⟩
    obtain ⟨s, rfl⟩ := fqJ e q
    exact ⟨β s, oA s⟩
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.rfk
    (hf : K.n9 f) (hinj : InjOn f K.space)
    {s : Finset E} (hs : s ∈ K.faces) (v : F)
    (w8 : ∀ x ∈ s, ∃ r : ℝ, f x = r • v) : s.card ≤ 2 := by
  classical
  have hind : AffineIndependent ℝ ((↑) : (s.image f) → F) := by
    change AffineIndependent ℝ ((↑) : ↥((s.image f : Finset F) : Set F) → F)
    rw [Finset.coe_image]
    exact hf.gWD hinj hs
  have hspan : (s.image f : Set F) ⊆
      (affineSpan ℝ (({0, v} : Finset F) : Set F) : Set F) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr⟩ := w8 x hx
    rw [hr]
    rw [Finset.coe_pair]
    change r • v ∈ affineSpan ℝ ({0, v} : Set F)
    simpa only [AffineMap.lineMap_apply_module,
      smul_zero, zero_add] using AffineMap.lineMap_mem_affineSpan_pair r (0 : F) v
  have kmz : InjOn f (s : Set E) :=
    hinj.mono ((subset_convexHull ℝ _).trans (K.convexHull_subset_space hs))
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injOn kmz).symm
    _ ≤ ({0, v} : Finset F).card := hind.card_le_card_of_subset_affineSpan hspan
    _ ≤ 2 := by
      calc
        ({0, v} : Finset F).card ≤ ({v} : Finset F).card + 1 :=
          Finset.card_insert_le _ _
        _ = 2 := by simp
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Finset
variable {E : Type*}
noncomputable def cWB (s : Finset E) (A : Set E) (v : E) : ℝ := by
  classical
  exact if (s.filter (fun x => x ∈ A)).Nonempty ∧
      (s.filter (fun x => x ∉ A)).Nonempty then
    if v ∈ A then (1 / 2 : ℝ) * ((s.filter (fun x => x ∈ A)).card : ℝ)⁻¹
    else (1 / 2 : ℝ) * ((s.filter (fun x => x ∉ A)).card : ℝ)⁻¹
  else (s.card : ℝ)⁻¹
theorem rfj (s : Finset E) (hs : s.Nonempty) (A : Set E) (v : E) :
    0 < s.cWB A v := by
  classical
  by_cases hm : (s.filter (fun x => x ∈ A)).Nonempty ∧
      (s.filter (fun x => x ∉ A)).Nonempty
  · have hp : (0 : ℝ) < (s.filter (fun x => x ∈ A)).card := by
      exact_mod_cast hm.1.card_pos
    have hn : (0 : ℝ) < (s.filter (fun x => x ∉ A)).card := by
      exact_mod_cast hm.2.card_pos
    by_cases hv : v ∈ A
    · simpa only [cWB, if_pos hm, if_pos hv] using
        mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (inv_pos.mpr hp)
    · simpa only [cWB, if_pos hm, if_neg hv] using
        mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (inv_pos.mpr hn)
  · simp only [cWB, if_neg hm, inv_pos]
    exact_mod_cast hs.card_pos
theorem m1T (s : Finset E) (hs : s.Nonempty) (A : Set E) :
    (∑ v ∈ s, s.cWB A v) = 1 := by
  classical
  by_cases hm : (s.filter (fun x => x ∈ A)).Nonempty ∧
      (s.filter (fun x => x ∉ A)).Nonempty
  · have hp : ((s.filter (fun x => x ∈ A)).card : ℝ) ≠ 0 := by
      exact_mod_cast hm.1.card_pos.ne'
    have hn : ((s.filter (fun x => x ∉ A)).card : ℝ) ≠ 0 := by
      exact_mod_cast hm.2.card_pos.ne'
    simp only [cWB, if_pos hm, Finset.sum_ite,
      Finset.sum_const, nsmul_eq_mul]
    calc
      _ = (1 / 2 : ℝ) * (((s.filter (fun x => x ∈ A)).card : ℝ) *
            ((s.filter (fun x => x ∈ A)).card : ℝ)⁻¹) +
          (1 / 2 : ℝ) * (((s.filter (fun x => x ∉ A)).card : ℝ) *
            ((s.filter (fun x => x ∉ A)).card : ℝ)⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hp, mul_inv_cancel₀ hn]; norm_num
  · have hs0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    simpa only [cWB, if_neg hm, Finset.sum_const, nsmul_eq_mul] using
      mul_inv_cancel₀ hs0
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def br3 (s : Finset E) (A : Set E) : E :=
  ∑ v ∈ s, s.cWB A v • v
theorem abyf (s : Finset E) (hs : s.Nonempty) (A : Set E)
    (huniform : (∀ v ∈ s, v ∈ A) ∨ (∀ v ∈ s, v ∉ A)) :
    s.br3 A = s.centroid ℝ id := by
  classical
  have hm : ¬ ((s.filter (fun x => x ∈ A)).Nonempty ∧
      (s.filter (fun x => x ∉ A)).Nonempty) := by
    intro hm
    rcases huniform with h | h
    · obtain ⟨v, hv⟩ := hm.2
      exact (Finset.mem_filter.mp hv).2 (h v (Finset.mem_filter.mp hv).1)
    · obtain ⟨v, hv⟩ := hm.1
      exact h v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
  rw [s.e33 hs]
  simp only [br3, cWB, if_neg hm, Finset.smul_sum, id_eq]
end Finset
namespace Geometry.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem eD3 (K : SimplicialComplex ℝ E) (A : Set E)
    (s : K.faces) :
    ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧ (∑ v ∈ s.val, w v) = 1 ∧
      (∑ v ∈ s.val, w v • v) = s.val.br3 A :=
  ⟨s.val.cWB A,
    fun v _ => s.val.rfj (K.nonempty_of_mem_faces s.property) A v,
    s.val.m1T (K.nonempty_of_mem_faces s.property) A, rfl⟩
end Geometry.SimplicialComplex
end
section
open Set bnj
open scoped BigOperators
namespace bnj
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem dHJ {s : Finset ι} {i : ι} (hi : i ∈ s) :
    Pi.single i (1 : ℝ) ∈ aSo s := by
  refine ⟨single_mem_stdSimplex ℝ i, ?_⟩
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  simp [hij]
end bnj
namespace PreAbstractSimplicialComplex
variable {ι : Type*} [Fintype ι]
def bEf (A : PreAbstractSimplicialComplex ι) (i : ι) :
    Set A.asf := {q | 0 < q.val i}
theorem gUD (A : PreAbstractSimplicialComplex ι) (i : ι) :
    IsOpen (A.bEf i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
theorem f9d (A : PreAbstractSimplicialComplex ι)
    (q : A.asf) : ∃ i, q ∈ A.bEf i := by
  obtain ⟨s, _, hqs⟩ := mem_iUnion₂.mp q.property
  by_contra h
  have atw (i : ι) : q.val i ≤ 0 := le_of_not_gt (fun hi => h ⟨i, hi⟩)
  have hsum := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => atw i)
  rw [hqs.1.2] at hsum
  norm_num at hsum
theorem fvy (A : PreAbstractSimplicialComplex ι)
    {q : A.asf} {s : Finset ι}
    (hqs : q.val ∈ aSo s) {i : ι} (hi : q ∈ A.bEf i) :
    i ∈ s := by
  by_contra his
  have hpos : 0 < q.val i := hi
  rw [hqs.2 i his] at hpos
  exact lt_irrefl _ hpos
theorem q8i (A : PreAbstractSimplicialComplex ι)
    (q : A.asf) :
    ∃ s ∈ A.faces, ∀ i, q ∈ A.bEf i → i ∈ s := by
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp q.property
  exact ⟨s, hs, fun _ hi => A.fvy hqs hi⟩
def cWh [DecidableEq ι] (A : PreAbstractSimplicialComplex ι) (i : ι)
    (hi : {i} ∈ A.faces) : A.asf :=
  ⟨Pi.single i 1, A.efV hi
    (dHJ (Finset.mem_singleton_self i))⟩
theorem q8x [DecidableEq ι] (A : PreAbstractSimplicialComplex ι)
    (i : ι) (hi : {i} ∈ A.faces) :
    A.cWh i hi ∈ A.bEf i := by
  simp [cWh, bEf]
theorem abkX [DecidableEq ι]
    (A : PreAbstractSimplicialComplex ι) (i : ι) :
    StarConvex ℝ (Pi.single i (1 : ℝ))
      (A.asf ∩ {q | 0 < q i}) := by
  intro q hq a b ha hb hab
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hq.1
  have hi : i ∈ s := A.fvy (q := ⟨q, hq.1⟩) hqs hq.2
  refine ⟨A.efV hs
    (e1c s (dHJ hi) hqs ha hb hab), ?_⟩
  change 0 < a * (Pi.single i (1 : ℝ) : ι → ℝ) i + b * q i
  simp only [Pi.single_eq_same, mul_one]
  rcases hb.eq_or_lt with hb0 | hbpos
  · have ha1 : a = 1 := by linarith
    simp [← hb0, ha1]
  · exact add_pos_of_nonneg_of_pos ha (mul_pos hbpos hq.2)
theorem abhd (A : PreAbstractSimplicialComplex ι)
    (i : ι) (hi : {i} ∈ A.faces) : IsPathConnected (A.bEf i) := by
  classical
  have hcenter : Pi.single i (1 : ℝ) ∈ A.asf ∩ {q | 0 < q i} :=
    ⟨(A.cWh i hi).property, by simp⟩
  have hconn := (A.abkX i).isPathConnected hcenter
  have hpre := hconn.preimage_coe inter_subset_left
  have heq : (Subtype.val : A.asf → (ι → ℝ)) ⁻¹'
      (A.asf ∩ {q | 0 < q i}) = A.bEf i := by
    ext q
    exact and_iff_right q.property
  rwa [heq] at hpre
theorem abhe
    (A : PreAbstractSimplicialComplex ι) {s : Finset ι} (hs : s ∈ A.faces)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    (A.bEf i ∩ A.bEf j).Nonempty := by
  classical
  let q : ι → ℝ := (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single j 1
  have hq : q ∈ A.asf :=
    A.efV hs
      (e1c s (dHJ hi)
        (dHJ hj) (by norm_num) (by norm_num) (by norm_num))
  refine ⟨⟨q, hq⟩, ?_, ?_⟩
  · change 0 < q i
    by_cases hij : i = j
    · subst j
      norm_num [q]
    · simp [q, Ne.symm hij]
  · change 0 < q j
    by_cases hij : i = j
    · subst j
      norm_num [q]
    · simp [q, hij]
end PreAbstractSimplicialComplex
end
section
open Set Metric
namespace OpenPartialHomeomorph
theorem mV4
    {E X ι : Type*} [MetricSpace E] [TopologicalSpace X] [T2Space X] [Finite ι]
    (Q : OpenPartialHomeomorph E X) {C : Set E}
    (hC : IsCompact C) (hCQ : C ⊆ Q.source)
    (A U : ι → Set X) (hA : ∀ i, IsCompact (A i))
    (hU : ∀ i, IsOpen (U i)) (hAU : ∀ i, A i ⊆ U i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (H : E → E) (g : X → X),
      EqOn g (Q ∘ H ∘ Q.symm) Q.target → EqOn g id (Q '' C)ᶜ →
      (∀ z ∈ C, dist (H z) z < ε) → ∀ i, MapsTo g (A i) (U i) := by
  classical
  have hB : IsCompact (Q '' C) :=
    hC.image_of_continuousOn (Q.continuousOn.mono hCQ)
  have htarget (i : ι) : A i ∩ Q '' C ⊆ Q.target := by
    rintro x ⟨_, z, hz, rfl⟩
    exact Q.map_source (hCQ hz)
  let T (i : ι) : Set E := Q.symm '' (A i ∩ Q '' C)
  have hT (i : ι) : IsCompact (T i) :=
    ((hA i).inter_right hB.isClosed).image_of_continuousOn
      (Q.symm.continuousOn.mono (htarget i))
  have hTU (i : ι) : T i ⊆ Q.source ∩ Q ⁻¹' U i := by
    rintro z ⟨x, hx, rfl⟩
    refine ⟨Q.map_target (htarget i hx), ?_⟩
    change Q (Q.symm x) ∈ U i
    rw [Q.right_inv (htarget i hx)]
    exact hAU i hx.1
  choose δ hδ hδU using fun i =>
    (hT i).exists_thickening_subset_open (Q.isOpen_inter_preimage (hU i)) (hTU i)
  obtain ⟨ε, hε, o8⟩ := (Set.toFinite (univ : Set ι)).eit
    δ (by norm_num : (0 : ℝ) < 1)
  refine ⟨ε, hε.1, ?_⟩
  intro H g lC hout cQ i x hxA
  by_cases hxC : x ∈ Q '' C
  · obtain ⟨z, hz, rfl⟩ := hxC
    have hzT : z ∈ T i :=
      ⟨Q z, ⟨hxA, mem_image_of_mem Q hz⟩, Q.left_inv (hCQ hz)⟩
    have hzU := hδU i (mem_thickening_iff.mpr
      ⟨z, hzT, (cQ z hz).trans (o8 i (mem_univ i) (hδ i))⟩)
    rw [lC (Q.map_source (hCQ hz))]
    change Q (H (Q.symm (Q z))) ∈ U i
    rw [Q.left_inv (hCQ hz)]
    exact hzU.2
  · rw [hout hxC]
    exact hAU i hxA
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}
noncomputable def n9.gTk (hf : K.n9 f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) :
    K.space ≃ₜ (hf.afc hinj).space :=
  (hf.homeomorphImage hK hinj).trans (Homeomorph.setCongr (hf.akX hinj).symm)
theorem n9.ac0O (hf : K.n9 f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) (y : (hf.afc hinj).space) :
    ((hf.gTk hinj hK).symm y : E) = Function.invFunOn f K.space (y : F) := by
  let e := hf.gTk hinj hK
  have he : f (e.symm y) = (y : F) := congrArg Subtype.val (e.apply_symm_apply y)
  have hleft := hinj.leftInvOn_invFunOn (e.symm y).property
  rw [he] at hleft
  exact hleft.symm
theorem n9.iYx [FiniteDimensional ℝ F]
    (hf : K.n9 f) (hinj : InjOn f K.space) {g : F → E}
    (hleft : LeftInvOn g f K.space) : (hf.afc hinj).n9 g := by
  classical
  apply hf.acXS hleft
  intro t ht
  rw [hf.aq0 hinj] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact ⟨s, hs, Finset.coe_image.symm⟩
theorem n9.f70 [FiniteDimensional ℝ F]
    (hf : K.n9 f) (hinj : InjOn f K.space) :
    (hf.afc hinj).n9 (Function.invFunOn f K.space) :=
  hf.iYx hinj hinj.leftInvOn_invFunOn
end Geometry.SimplicialComplex
end
section
open Set Metric
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [Fintype K.faces] in
private theorem rNF (s : K.faces) :
    ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧ (∑ v ∈ s.val, w v) = 1 ∧
      (∑ v ∈ s.val, w v • v) = s.val.centroid ℝ id := by
  have hs := K.nonempty_of_mem_faces s.property
  refine ⟨s.val.centroidWeights ℝ, ?_,
    s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩
  · intro v _
    simp only [Finset.centroidWeights_apply, inv_pos]
    exact_mod_cast hs.card_pos
  · rw [Finset.e33 _ hs]
    simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]
noncomputable def aaB : SimplicialComplex ℝ E :=
  K.aK3 (fun s => s.val.centroid ℝ id) K.rNF
theorem buk : K.aaB.faces.Finite :=
  K.fxf _ _
theorem azA : K.aaB.aqi K :=
  K.kmQ _ _
theorem ks9 {N : ℕ}
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∀ s ∈ K.aaB.faces, s.card ≤ N + 1 :=
  K.rNB _ _ hN
theorem ac3a {N : ℕ}
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ D) :
    ∀ s ∈ K.aaB.faces,
      diam (convexHull ℝ (s : Set E)) ≤ (N : ℝ) / ((N : ℝ) + 1) * D := by
  classical
  intro t ht
  obtain ⟨s, _, hchain, rfl⟩ :=
    (K.bwX _ K.rNF t).mp ht
  rw [convexHull_diam]
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rcases hchain i hi j hj with hij | hji
  · exact Finset.rIP (K.nonempty_of_mem_faces i.property) hij
      (hN j.val j.property) hD (hdiam j.val j.property)
  · rw [dist_comm]
    exact Finset.rIP (K.nonempty_of_mem_faces j.property) hji
      (hN i.val i.property) hD (hdiam i.val i.property)
end Geometry.SimplicialComplex
end
section
open Set unitInterval
open scoped BigOperators
namespace bnj
variable {ι : Type*} [Fintype ι]
theorem gfm {s : Finset ι} {q : ι → ℝ}
    (hq : q ∈ aSo s) : ∑ i ∈ s, q i = 1 := by
  classical
  rw [Fintype.sum_subset (fun i hi => by_contra fun hn => hi (hq.2 i hn))]
  exact hq.1.2
end bnj
namespace PreAbstractSimplicialComplex
open bnj
variable {ι : Type*} [Fintype ι]
theorem acOd
    (A : PreAbstractSimplicialComplex ι) (s : Finset ι)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    let N : Set (ι → ℝ) := {q | q ∈ A.asf ∧ c ≤ ∑ i ∈ s, q i}
    let D : Set (ι → ℝ) := A.asf ∩ aSo s
    IsCompact N ∧ D ⊆ N ∧
      ∃ U : Set (ι → ℝ), IsOpen U ∧ D ⊆ U ∧ U ∩ A.asf ⊆ N ∧
        ∃ H : C(I × N, (ι → ℝ)),
          (∀ z, H z ∈ N) ∧
          (∀ q : N, H (0, q) = (q : ι → ℝ)) ∧
          (∀ q : N, H (1, q) ∈ D) ∧
          (∀ (t : I) (q : N), (q : ι → ℝ) ∈ D → H (t, q) = (q : ι → ℝ)) ∧
          (∀ (t : I) (q : N) (u : Finset ι),
            (q : ι → ℝ) ∈ aSo u → H (t, q) ∈ aSo u) ∧
          ∀ (t : I) (q : N), (∑ i ∈ s, H (t, q) i) =
            (1 - (t : ℝ)) * (∑ i ∈ s, (q : ι → ℝ) i) + (t : ℝ) := by
  classical
  let N : Set (ι → ℝ) := {q | q ∈ A.asf ∧ c ≤ ∑ i ∈ s, q i}
  let D : Set (ι → ℝ) := A.asf ∩ aSo s
  let m : (ι → ℝ) → ℝ := fun q => ∑ i ∈ s, q i
  have hmc : Continuous m := continuous_finsetSum s (fun i _ => continuous_apply i)
  have hm (q : N) : 0 < m q := hc.trans_le q.property.2
  have hr (q : N) : cFr s 0 q ∈ D := by
    obtain ⟨f, hf, hqf⟩ := mem_iUnion₂.mp q.property.1
    exact ⟨A.efV hf
      (nmu hqf (hm q)),
      rNI s hqf.1.1 (hm q)⟩
  have hDN : D ⊆ N := fun q hq => ⟨hq.1, by
    rw [gfm hq.2]
    exact hc1.le⟩
  let U : Set (ι → ℝ) := {q | c < m q}
  have hU : IsOpen U := isOpen_lt continuous_const hmc
  have hDU : D ⊆ U := by
    intro q hq
    change c < ∑ i ∈ s, q i
    rw [gfm hq.2]
    exact hc1
  have hUN : U ∩ A.asf ⊆ N := fun _ hq => ⟨hq.2, hq.1.le⟩
  let H : I × N → (ι → ℝ) := fun z =>
    (1 - (z.1 : ℝ)) • (z.2 : ι → ℝ) + (z.1 : ℝ) • cFr s 0 z.2
  have hqc : Continuous (fun z : I × N => (z.2 : ι → ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have htc : Continuous (fun z : I × N => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hrc : Continuous (fun z : I × N => cFr s 0 z.2) :=
    (ac3c s).comp_continuous hqc (fun z => (hm z.2).ne')
  have hHc : Continuous H := ((continuous_const.sub htc).smul hqc).add (htc.smul hrc)
  have hHN (z : I × N) : H z ∈ N := by
    obtain ⟨f, hf, hqf⟩ := mem_iUnion₂.mp z.2.property.1
    refine ⟨A.efV hf
      (e1c f hqf (nmu hqf (hm z.2))
        (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)), ?_⟩
    have hsum : (∑ i ∈ s, H z i) = (1 - (z.1 : ℝ)) * m z.2 + (z.1 : ℝ) := by
      simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, gfm (hr z.2).2, mul_one, m]
    rw [hsum]
    have hnonneg := mul_nonneg (sub_nonneg.mpr z.1.property.2)
      (sub_nonneg.mpr z.2.property.2)
    have hrest := mul_nonneg z.1.property.1 (sub_nonneg.mpr hc1.le)
    dsimp only [m] at hnonneg ⊢
    nlinarith
  refine ⟨A.rNJ.inter_right
    (isClosed_le continuous_const hmc), hDN, U, hU, hDU, hUN, ⟨H, hHc⟩, hHN,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change H (0, q) = (q : ι → ℝ)
    simp only [H, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · intro q
    change H (1, q) ∈ D
    simpa only [H, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] using hr q
  · intro t q hq
    have hfix : cFr s 0 (q : ι → ℝ) = (q : ι → ℝ) :=
      acOj s 0 q (gfm hq.2) hq.2.2 (by simp)
    change (1 - (t : ℝ)) • (q : ι → ℝ) + (t : ℝ) • cFr s 0 q = q
    rw [hfix, ← add_smul]
    simp
  · intro t q u hqu
    exact e1c u hqu (nmu hqu (hm q))
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  · intro t q
    change (∑ i ∈ s, H (t, q) i) = _
    simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, gfm (hr q).2, mul_one]
end PreAbstractSimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
open PoincareMT.Proofs.M02.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
omit [Fintype K.faces] in
include hc in
theorem du0 [Finite K.faces] : Function.Injective c := by
  classical
  let : Fintype K.faces := Fintype.ofFinite K.faces
  let e := f4k K Subtype.val (fun s => s.property)
    (fun _ _ => Iff.rfl) c hc
  have hmem (s : K.faces) : Pi.single s (1 : ℝ) ∈ (aJm K.faces).space := by
    apply vertices_subset_space
    apply (c33 K.faces _).mpr
    refine ⟨{s}, Finset.singleton_nonempty s, ?_, ?_⟩
    · intro i hi j hj
      have hi' := Finset.mem_singleton.mp hi
      have hj' := Finset.mem_singleton.mp hj
      subst i
      subst j
      exact Or.inl le_rfl
    · rw [Finset.image_singleton]
      congr 1
      funext i
      by_cases h : i = s <;> simp [h]
  have hval (s : K.faces) : (e ⟨Pi.single s (1 : ℝ), hmem s⟩ : E) = c s := by
    change (∑ i, (Pi.single s (1 : ℝ) : K.faces → ℝ) i • c i) = c s
    simp [Pi.single_apply, ite_smul]
  intro s t hst
  have heq : e ⟨Pi.single s (1 : ℝ), hmem s⟩ =
      e ⟨Pi.single t (1 : ℝ), hmem t⟩ :=
    Subtype.ext ((hval s).trans (hst.trans (hval t).symm))
  exact (Pi.linearIndependent_single_one K.faces ℝ).injective
    (congrArg Subtype.val (e.injective heq))
omit [Fintype K.faces] in
include hc in
theorem i43 {p : E} (hp : {p} ∈ K.faces) :
    c ⟨{p}, hp⟩ = p := by
  obtain ⟨w, _, hsum, hval⟩ := hc ⟨{p}, hp⟩
  have hw : w p = 1 := by simpa only [Finset.sum_singleton] using hsum
  simpa only [Finset.sum_singleton, hw, one_smul] using hval.symm
theorem nmr [DecidableEq E]
    {p : E} (hp : {p} ∈ K.faces) (t : Finset E) :
    t ∈ ((K.aK3 c hc).jZ p).faces ↔
      ∃ a : Finset K.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        t = a.image c ∧ ∀ s ∈ a, p ∈ s.val := by
  classical
  let p₀ : K.faces := ⟨{p}, hp⟩
  have hcp : c p₀ = p := K.i43 c hc hp
  have bbZ := K.du0 c hc
  constructor
  · intro ht
    obtain ⟨a, ha, hchain, hat⟩ := (K.bwX c hc t).mp ht.1
    obtain ⟨b, _, nmt, hbt⟩ :=
      (K.bwX c hc (insert p t)).mp ht.2
    have hpb : p₀ ∈ b := by
      have hmem : c p₀ ∈ b.image c := by
        rw [hcp, ← hbt]
        exact Finset.mem_insert_self p t
      obtain ⟨j, hj, hjp⟩ := Finset.mem_image.mp hmem
      exact bbZ hjp ▸ hj
    refine ⟨a, ha, hchain, hat, ?_⟩
    intro s hs
    have bSy : c s ∈ insert p t := by
      apply Finset.mem_insert_of_mem
      rw [hat]
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    obtain ⟨j, hj, hjs⟩ := Finset.mem_image.mp (hbt ▸ bSy)
    have hsb : s ∈ b := bbZ hjs ▸ hj
    rcases nmt p₀ hpb s hsb with h | h
    · exact h (Finset.mem_singleton_self p)
    · obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces s.property
      have hzp : z = p := Finset.mem_singleton.mp (h hz)
      exact hzp ▸ hz
  · rintro ⟨a, ha, hchain, rfl, hall⟩
    refine ⟨(K.bwX c hc _).mpr ⟨a, ha, hchain, rfl⟩, ?_⟩
    apply (K.bwX c hc _).mpr
    refine ⟨insert p₀ a, Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl le_rfl
        · exact Or.inl (Finset.singleton_subset_iff.mpr (hall j hj))
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inr (Finset.singleton_subset_iff.mpr (hall i hi))
        · exact hchain i hi j hj
    · simp only [Finset.image_insert, hcp]
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem nmq (c : Finset E → E)
    (hc : ∀ s ∈ K.faces, ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = c s) (t : Finset E) :
    t ∈ (K.aK3 (fun s => c s.val) (fun s => hc s.val s.property)).faces ↔
      ∃ a : Finset (Finset E), a.Nonempty ∧ (∀ s ∈ a, s ∈ K.faces) ∧
        (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c := by
  classical
  rw [K.bwX]
  constructor
  · rintro ⟨a, ha, hchain, rfl⟩
    refine ⟨a.image Subtype.val, ha.image _, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact i.property
    · intro s hs u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact hchain i hi j hj
    · rw [Finset.image_image]
      rfl
  · rintro ⟨a, ha, q7, hchain, rfl⟩
    let v : a → K.faces := fun s => ⟨s.val, q7 s.val s.property⟩
    refine ⟨a.attach.image v, ha.attach.image v, ?_, ?_⟩
    · intro i hi j hj
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
      exact hchain s.val s.property u.val u.property
    · rw [Finset.image_image]
      change a.image c = a.attach.image (c ∘ ((↑) : a → Finset E))
      rw [← Finset.image_image, Finset.attach_image_val]
omit [DecidableEq E] in
theorem ac24 {L : SimplicialComplex ℝ E} [Fintype L.faces]
    (hKL : K ≤ L) (c : Finset E → E)
    (hc : ∀ s ∈ L.faces, ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = c s) :
    K.aK3 (fun s => c s.val) (fun s => hc s.val (hKL s.property)) ≤
      L.aK3 (fun s => c s.val) (fun s => hc s.val s.property) := by
  classical
  change K.faces ⊆ L.faces at hKL
  intro t ht
  change t ∈ (K.aK3 (fun s => c s.val)
    (fun s => hc s.val (hKL s.property))).faces at ht
  change t ∈ (L.aK3 (fun s => c s.val)
    (fun s => hc s.val s.property)).faces
  obtain ⟨a, ha, q7, hchain, rfl⟩ :=
    (K.nmq c
      (fun s hs => hc s (hKL hs)) t).mp ht
  apply (L.nmq c hc (a.image c)).mpr
  exact ⟨a, ha, fun s hs => hKL (q7 s hs), hchain, rfl⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def aTV (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) : Prop :=
  ∀ s ∈ K.faces,
    (∀ x ∈ convexHull ℝ (s : Set E), A x ≤ 0) ∨
      (∀ x ∈ convexHull ℝ (s : Set E), 0 ≤ A x)
theorem aqi.eEk {K L : SimplicialComplex ℝ E}
    (hKL : K.aqi L) {A : E →ᵃ[ℝ] ℝ} (hA : L.aTV A) :
    K.aTV A := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hKL.bDU s hs
  exact (hA t ht).imp (fun h x hx => h x (hst hx)) (fun h x hx => h x (hst hx))
theorem i4S (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    (A : E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧ L.aTV A := by
  classical
  let : Fintype K.faces := hfinite.fintype
  have akf (s : K.faces) : ∃ c : E,
      (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
        (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c) ∧
      ((∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
        (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = z) ∧ A z = 0) →
        A c = 0) := by
    by_cases hz : ∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = z) ∧ A z = 0
    · obtain ⟨z, hw, hAz⟩ := hz
      exact ⟨z, hw, fun _ => hAz⟩
    · have hs := K.nonempty_of_mem_faces s.property
      refine ⟨s.val.centroid ℝ id, ⟨s.val.centroidWeights ℝ, ?_,
        s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩, fun h => (hz h).elim⟩
      · intro v _
        simp only [Finset.centroidWeights_apply, inv_pos]
        exact_mod_cast hs.card_pos
      · rw [Finset.e33 _ hs]
        simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]
  choose c hc hzero using akf
  refine ⟨K.aK3 c hc, K.fxf c hc,
    K.kmQ c hc, K.rNB c hc hN, ?_⟩
  intro s hs
  obtain ⟨t, _, hchain, rfl⟩ := (K.bwX c hc s).mp hs
  have hpair (i : K.faces) (hi : i ∈ t) (j : K.faces) (hj : j ∈ t) :
      (A (c i) ≤ 0 ∧ A (c j) ≤ 0) ∨ (0 ≤ A (c i) ∧ 0 ≤ A (c j)) := by
    rcases hchain i hi j hj with h | h
    · exact Finset.kvY h A (hc i) (hc j) (hzero j)
    · exact (Finset.kvY h A (hc j) (hc i) (hzero i)).imp
        And.symm And.symm
  by_cases hpos : ∃ i ∈ t, 0 < A (c i)
  · obtain ⟨i, hi, hAi⟩ := hpos
    right
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage A)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rcases hpair i hi j hj with h | h
    · exact (not_lt_of_ge h.1 hAi).elim
    · exact h.2
  · left
    apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage A)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact le_of_not_gt (fun h => hpos ⟨j, hj, h⟩)
theorem bNi (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    (H : Finset (E →ᵃ[ℝ] ℝ)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ A ∈ H, L.aTV A := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨K, hfinite, aqi.refl K, hN, by simp⟩
  | @insert A H _ ih =>
    obtain ⟨L, hL, hLK, hLN, hLH⟩ := ih
    obtain ⟨R, hR, hRL, hRN, hRA⟩ := L.i4S hL hLN A
    refine ⟨R, hR, hRL.trans hLK, hRN, ?_⟩
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hRA
    · exact hRL.eEk (hLH B hB)
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
open PoincareMT.Proofs.M02.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
include hc in
theorem qRc :
    range (a3o K.faces c) = K.space := by
  classical
  rw [← K.e4e c hc]
  ext x
  rw [eZm]
  simp only [← Finset.coe_image]
  constructor
  · rintro ⟨a, ha, hchain, hx⟩
    exact convexHull_subset_space
      ((K.bwX c hc _).mpr ⟨a, ha, hchain, rfl⟩) hx
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hchain, rfl⟩ := (K.bwX c hc s).mp hs
    exact ⟨a, ha, hchain, hxs⟩
include c hc in
theorem acIN (hconn : IsConnected K.space) :
    IsConnected (aJm K.faces).space := by
  let e := f4k K Subtype.val (fun s => s.property)
    (fun _ _ => Iff.rfl) c hc
  have c7w : IsConnected (range (a3o K.faces c)) := by
    rwa [K.qRc c hc]
  exact isConnected_iff_connectedSpace.mpr
    (e.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp c7w))
end Geometry.SimplicialComplex
end
