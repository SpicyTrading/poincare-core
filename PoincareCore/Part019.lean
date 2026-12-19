/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Polygon.Basic
import Mathlib.Analysis.Convex.Between
import PoincareCore.Part013
import PoincareCore.Part014
import PoincareCore.Part012
import PoincareCore.Part011
import PoincareCore.Part016
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => ContDiff
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => IsManifold
local notation:max "Qk" => Continuous
local notation:max "Ql" => HasDerivAt
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => TendstoUniformlyOn
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => ContMDiffAt
local notation:max "Qq" => Diffeomorph
local notation:max "Qr" => HasFDerivAt
local notation:max "Qs" => DifferentiableAt
local notation:max "Qt" => IsContinuousRiemannianBundle
local notation:max "Qu" => ContDiffAt
local notation:max "Qv" => ContDiffOn
local notation:max "Qw" => MDifferentiableAt
local notation:max "Qx" => MeasurableSpace
local notation:max "Qy" => ModelWithCorners
local notation:max "Qz" => IsCompact
local notation:max "Ja" => InnerProductSpace
local notation:max "Jb" => EuclideanHalfSpace
local notation:max "Jc" => SmoothBumpFunction
local notation:max "Jd" => Multiplicative
local notation:max "Je" => LocallyPathConnectedSpace
local notation:max "Jf" => EMetricSpace
local notation:max "Jg" => LipschitzWith
local notation:max "Jh" => IntervalIntegrable
local notation:max "Ji" => BorelSpace
local notation:max "Jj" => IsPathConnected
local notation:max "Jk" => PreconnectedSpace
local notation:max "Jl" => HasCompactSupport
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Set Function Filter
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.au6.Transport
section Topological
variable {E F M N : Type*}
  [Qb M] [Qb N]
  [Qd E] [Qf ℝ E]
  [Qd F] [Qf ℝ F]
def bB1 (e : Qe M E)
    (h : Qe N F) (ρ : M → ℝ) (f : M → N) (G : E → F) :
    M → F := fun x => ρ x • (G (e x) - h (f x))
theorem jZu
    (e : Qe M E) (h : Qe N F)
    (ρ : M → ℝ) (f : M → N) (G : E → F) :
    tsupport (bB1 e h ρ f G) ⊆ tsupport ρ :=
  tsupport_smul_subset_left _ _
noncomputable def cre (e : Qe M E)
    (h : Qe N F) (U : Set M) (ρ : M → ℝ)
    (f : M → N) (G : E → F) : M → N :=
  b9c h U f (bB1 e h ρ f G)
theorem gmV
    (e : Qe M E) (h : Qe N F)
    (U : Set M) (ρ : M → ℝ) (f : M → N) (G : E → F)
    {x : M} (hx : x ∈ U) :
    cre e h U ρ f G x =
      h.symm (aVn ρ (h ∘ f) (G ∘ e) x) := by
  rw [cre, c7K h U f _ hx]
  congr 1
  dsimp [bB1, aVn]
  module
theorem enQ
    (e : Qe M E) (h : Qe N F)
    (U : Set M) (ρ : M → ℝ) (f : M → N) (G : E → F)
    (hfU : MapsTo f U h.source) {x : M} (hx : x ∉ tsupport ρ) :
    cre e h U ρ f G =ᶠ[𝓝 x] f :=
  g9k h U f _ hfU
    (fun hs => hx (jZu e h ρ f G hs))
theorem p2D
    (e : Qe M E) (h : Qe N F)
    {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    {ρ : M → ℝ} {f : M → N} {G : E → F}
    (hρ : Qk ρ) (hf : Qk f) (hG : Qk G)
    (hsupp : tsupport ρ ⊆ U) (hfU : MapsTo f U h.source) :
    Qk (bB1 e h ρ f G) := by
  have hc : Qm (bB1 e h ρ f G) U := by
    intro x hx
    exact (hρ.continuousAt.smul
      ((hG.continuousAt.comp (e.continuousAt (hUe hx))).sub
        ((h.continuousAt (hfU hx)).comp hf.continuousAt))).continuousWithinAt
  exact hc.continuous_of_tsupport_subset hU
    ((jZu e h ρ f G).trans hsupp)
theorem gnb
    (e : Qe M E) (h : Qe N F)
    {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    {ρ : M → ℝ} {f : M → N} {G : E → F}
    (hρ : Qk ρ) (hf : Qk f) (hG : Qk G)
    (hsupp : tsupport ρ ⊆ U) (hfU : MapsTo f U h.source)
    (hrange : ∀ x ∈ U,
      h (f x) + bB1 e h ρ f G x ∈ h.target) :
    Qk (cre e h U ρ f G) :=
  mbO h hU hf
    (p2D e h hU hUe hρ hf hG hsupp hfU)
    ((jZu e h ρ f G).trans hsupp) hfU hrange
noncomputable def gmU
    (e : Qe M E) (h : Qe N F)
    {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    (ρ : M → ℝ) (f : C(M, N)) (G : E → F)
    (hρ : Qk ρ) (hG : Qk G)
    (hsupp : tsupport ρ ⊆ U) (hfU : MapsTo f U h.source)
    (hrange : ∀ (t : unitInterval) (x : M), x ∈ U →
      h (f x) + (t : ℝ) • bB1 e h ρ f G x ∈ h.target) :
    f.Homotopy ⟨cre e h U ρ f G,
      gnb e h hU hUe hρ f.continuous hG
        hsupp hfU (fun x hx => by simpa using hrange 1 x hx)⟩ :=
  yv8                              h hU f (bB1 e h ρ f G)
    (p2D e h hU hUe hρ f.continuous hG hsupp hfU)
    ((jZu e h ρ f G).trans hsupp) hfU hrange
end Topological
section Smooth
variable {E H F K M N : Type*}
  [Qd E] [Qf ℝ E] [Qb H]
  [Qd F] [Qf ℝ F] [Qb K]
  [Qb M] [Qg H M]
  [Qb N] [Qg K N]
  {I : Qy ℝ E H} {J : Qy ℝ F K}
theorem gmT
    (e : Qe M E) (h : Qe N F)
    {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    {ρ : M → ℝ} {f : M → N} {G : E → F}
    (hρ : Qo I 𝓘(ℝ) ∞ ρ) (hG : Qh ℝ ∞ G)
    (he : Qi I 𝓘(ℝ, E) ∞ e e.source)
    (hh : Qi J 𝓘(ℝ, F) ∞ h h.source)
    (hh' : Qi 𝓘(ℝ, F) J ∞ h.symm h.target)
    (hsupp : tsupport ρ ⊆ U) (hfU : MapsTo f U h.source)
    (hrange : ∀ x ∈ U,
      h (f x) + bB1 e h ρ f G x ∈ h.target)
    {x : M} (hf : Qp I J ∞ f x) :
    Qp I J ∞ (cre e h U ρ f G) x := by
  by_cases hx : x ∈ U
  · have he' := (he x (hUe hx)).contMDiffAt (e.open_source.mem_nhds (hUe hx))
    have hhf := ((hh (f x) (hfU hx)).contMDiffAt
      (h.open_source.mem_nhds (hfU hx))).comp x hf
    have hGe := hG.contMDiff.contMDiffAt.comp x he'
    exact faz h hU hx
      (hhf.add ((hρ x).smul (hGe.sub hhf))) hh' (hrange x hx)
  · exact hf.congr_of_eventuallyEq
      (enQ e h U ρ f G hfU (fun hs => hx (hsupp hs)))
theorem gmS
    (e : Qe M E) (h : Qe N F)
    {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    {ρ : M → ℝ} {f : M → N} {G : E → F}
    (hG : Qh ℝ ∞ G) (he : Qi I 𝓘(ℝ, E) ∞ e e.source)
    (hh' : Qi 𝓘(ℝ, F) J ∞ h.symm h.target)
    (hsupp : tsupport ρ ⊆ U)
    (hrange : ∀ x ∈ U,
      h (f x) + bB1 e h ρ f G x ∈ h.target)
    {x : M} (hρx : ρ =ᶠ[𝓝 x] 1) :
    Qp I J ∞ (cre e h U ρ f G) x := by
  have mbD : ρ x = 1 := hρx.self_of_nhds
  have hx : x ∈ U := hsupp (subset_tsupport ρ (by simp [mem_support, mbD]))
  have he' := (he x (hUe hx)).contMDiffAt (e.open_source.mem_nhds (hUe hx))
  apply faz h hU hx ?_ hh' (hrange x hx)
  apply (hG.contMDiff.contMDiffAt.comp x he').congr_of_eventuallyEq
  filter_upwards [hρx] with y hy
  simp only [bB1, hy, Pi.one_apply, one_smul]
  abel
end Smooth
section Distance
end Distance
end PoincareMT.au6.Transport
end
section
open Set Metric
open scoped Topology unitInterval
universe u
namespace PoincareMT.au6.Topology
noncomputable section
theorem yvi (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have h : Cube.boundary (Fin n) =
      ⋃ i : Fin n, {z : Fin n → unitInterval | z i = 0 ∨ z i = 1} := by
    ext z
    simp [Cube.boundary]
  rw [h]
  apply isClosed_iUnion_of_finite
  intro i
  exact (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)
theorem yvj (n : ℕ) :
    Qk (fun p : unitInterval × (Fin n → unitInterval) =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → unitInterval)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd
theorem p2u
    {Y : Type u} [Qb Y] (n : ℕ)
    (f : C((Fin n → unitInterval), Y))
    (H : C(unitInterval × Cube.boundary (Fin n), Y))
    (h0 : ∀ z : Cube.boundary (Fin n), H (0, z) = f z.val) :
    ∃ F : C(unitInterval × (Fin n → unitInterval), Y),
      (∀ z, F (0, z) = f z) ∧
      (∀ (t : unitInterval) (z : Cube.boundary (Fin n)), F (t, z.val) = H (t, z)) := by
  obtain ⟨e, he⟩ := Poincare.Topology.edG n
  let b : C(sphere (0 : Fin n → ℝ) 1, Cube.boundary (Fin n)) :=
    ⟨fun z => ⟨e.symm ⟨z.val, sphere_subset_closedBall z.property⟩, by
      apply (he _).mpr
      rw [e.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp z.property⟩, by fun_prop⟩
  let f' := f.comp ⟨e.symm, e.symm.continuous⟩
  let H' : C(unitInterval × sphere (0 : Fin n → ℝ) 1, Y) :=
    H.comp ⟨fun p => (p.1, b p.2), by fun_prop⟩
  obtain ⟨F, hF0, hFs⟩ := Poincare.Topology.p2v f' H'
    (fun z => h0 (b z))
  refine ⟨F.comp ⟨fun p => (p.1, e p.2), by fun_prop⟩, ?_, ?_⟩
  · intro z
    exact (hF0 (e z)).trans (congrArg f (e.symm_apply_apply z))
  · intro t z
    let s : sphere (0 : Fin n → ℝ) 1 :=
      ⟨(e z.val).val, mem_sphere_zero_iff_norm.mpr ((he z.val).mp z.property)⟩
    have hb : b s = z := Subtype.ext (e.symm_apply_apply z.val)
    exact (hFs t s).trans (congrArg H (Prod.ext rfl hb))
theorem g9p
    {Y : Type u} [Qb Y] {n : ℕ} {y : Y}
    (a b : GenLoop (Fin n) Y y) (H : a.val.Homotopy b.val)
    (p : Path y y) (hp : ∀ (t : unitInterval) (z : Cube.boundary (Fin n)),
      H (t, z.val) = p t) (J : p.Homotopy (Path.refl y)) :
    GenLoop.Homotopic a b := by
  classical
  let tail (z : Fin (n + 1) → unitInterval) : Fin n → unitInterval := fun i => z i.succ
  have fGI : Qk tail := continuous_pi fun i => continuous_apply i.succ
  let B (q : unitInterval × Cube.boundary (Fin (n + 1))) : Y :=
    if q.2.val 0 = 0 then a (tail q.2.val)
    else if q.2.val 0 = 1 then b (tail q.2.val)
    else J (q.1, q.2.val 0)
  let A0 : Set (unitInterval × Cube.boundary (Fin (n + 1))) := {q | q.2.val 0 = 0}
  let A1 : Set (unitInterval × Cube.boundary (Fin (n + 1))) := {q | q.2.val 0 = 1}
  let As : Set (unitInterval × Cube.boundary (Fin (n + 1))) :=
    {q | tail q.2.val ∈ Cube.boundary (Fin n)}
  have htime : Qk (fun q : unitInterval × Cube.boundary (Fin (n + 1)) =>
      q.2.val 0) := (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  have hA0 : IsClosed A0 := isClosed_eq htime continuous_const
  have hA1 : IsClosed A1 := isClosed_eq htime continuous_const
  have hAs : IsClosed As := (yvi n).preimage
    (fGI.comp (continuous_subtype_val.comp continuous_snd))
  have hcover : A0 ∪ (A1 ∪ As) = Set.univ := by
    ext q
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := q.2.property
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · intro h
      exact h.elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr ⟨j, hj⟩)
  have hcont : Qk B := by
    rw [← continuousOn_univ, ← hcover]
    apply (continuousOn_union_iff_of_isClosed hA0 (hA1.union hAs)).mpr
    constructor
    · apply (a.val.continuous.comp
        (fGI.comp (continuous_subtype_val.comp continuous_snd))).continuousOn.congr
      intro q hq
      simp [B, show q.2.val 0 = 0 from hq]
    · apply (continuousOn_union_iff_of_isClosed hA1 hAs).mpr
      constructor
      · apply (b.val.continuous.comp
          (fGI.comp (continuous_subtype_val.comp continuous_snd))).continuousOn.congr
        intro q hq
        simp [B, show q.2.val 0 = 1 from hq]
      · apply (J.continuous.comp (continuous_fst.prodMk htime)).continuousOn.congr
        intro q hq
        change B q = J (q.1, q.2.val 0)
        dsimp only [B]
        split_ifs with h0 h1
        · rw [h0, J.source]
          exact a.property _ hq
        · rw [h1, J.target]
          exact b.property _ hq
        · rfl
  let H' : C((Fin (n + 1) → unitInterval), Y) :=
    H.toContinuousMap.comp ⟨fun z => (z 0, tail z), (continuous_apply 0).prodMk fGI⟩
  have hB0 (z : Cube.boundary (Fin (n + 1))) : B (0, z) = H' z.val := by
    dsimp only [B, H', ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split_ifs with h0 h1
    · rw [h0]
      exact (H.apply_zero (tail z.val)).symm
    · rw [h1]
      exact (H.apply_one (tail z.val)).symm
    · rw [J.apply_zero]
      apply (hp (z.val 0) ⟨tail z.val, ?_⟩).symm
      obtain ⟨i, hi⟩ := z.property
      refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
      exact fun h => (h.elim h0 h1).elim
  obtain ⟨F, _, hFs⟩ := p2u (n + 1) H' ⟨B, hcont⟩ hB0
  refine ⟨{ toFun := fun q => F (1, Fin.cons q.1 q.2)
            continuous_toFun := F.continuous.comp
              (continuous_const.prodMk (yvj n))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    have h := hFs 1 ⟨Fin.cons 0 z, ⟨0, Or.inl rfl⟩⟩
    simpa [B, tail] using h
  · intro z
    have h := hFs 1 ⟨Fin.cons 1 z, ⟨0, Or.inr rfl⟩⟩
    simpa [B, tail] using h
  · intro t z hz
    have hz' : Fin.cons t z ∈ Cube.boundary (Fin (n + 1)) := by
      obtain ⟨i, hi⟩ := hz
      exact ⟨i.succ, hi⟩
    have h := hFs 1 ⟨Fin.cons t z, hz'⟩
    change F (1, Fin.cons t z) = a z
    rw [h]
    change (if t = 0 then a z else if t = 1 then b z else J (1, t)) = a z
    split_ifs
    · rfl
    · exact (b.property z hz).trans (a.property z hz).symm
    · exact (J.apply_one t).trans (a.property z hz).symm
theorem p2t
    {Y : Type u} [Qb Y] [SimplyConnectedSpace Y]
    {n : ℕ} {y : Y} (a b : GenLoop (Fin n) Y y)
    (H : a.val.Homotopy b.val) (p : Path y y)
    (hp : ∀ (t : unitInterval) (z : Cube.boundary (Fin n)), H (t, z.val) = p t) :
    GenLoop.Homotopic a b := by
  obtain ⟨J⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl y)
  exact g9p a b H p hp J
end
end PoincareMT.au6.Topology
end
section
noncomputable section
set_option maxRecDepth 4000
open scoped BigOperators
attribute [local simp] Matrix.cons_val_two
namespace PoincareMT.bJD
private theorem yds : (2 : Fin 3) ≠ 0 := by decide
private theorem ydt : (2 : Fin 3) ≠ 1 := by decide
private theorem ydu : (0 : Fin 3) ≠ 2 := by decide
private theorem ydv : (1 : Fin 3) ≠ 2 := by decide
attribute [local simp] yds ydt ydu ydv
def eyk : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
def foD : Matrix (Fin 3) (Fin 3) ℝ :=
  !![21 / 200, 7 / 100, 17 / 500;
     7 / 100, 21 / 200, 17 / 500;
     17 / 500, 17 / 500, 13 / 200]
theorem ydw (a b : Fin 3) :
    (∑ i, ∑ j, byW i j * cca a i b j) =
      eyk a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_three, byW, a3j,
      cca, eyk, Matrix.diagonal_apply]
theorem ydp
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1)
    (d7 : ∀ i j, |A i j - a6L i j| ≤ 1 / 100)
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ a b j, R a a b j = 0) (hlast : ∀ a i b, R a i b b = 0)
    (hR : ∀ a i b j, |R a i b j - cca a i b j| ≤ 63 / 1000)
    (a b : Fin 3) :
    |(∑ i, ∑ j, B i j * R a i b j) - eyk a b| ≤
      foD a b := by
  let E (i j : Fin 3) :=
    (if i = a ∨ j = b then 0 else
      (|byW i j| +
        a3j i * a3j j / 98) * (63 / 1000)) +
    a3j i * a3j j / 98 *
      |cca a i b j|
  have hterm (i j : Fin 3) :
      |B i j * R a i b j - byW i j *
        cca a i b j| ≤ E i j := by
    have hdiff : |B i j * (R a i b j - cca a i b j)| ≤
        if i = a ∨ j = b then 0 else
          (|byW i j| +
            a3j i * a3j j / 98) * (63 / 1000) := by
      split_ifs with hij
      · rcases hij with rfl | rfl
        · have hz : cca i i b j = 0 := by
            fin_cases i <;> simp [cca]
          simp [fO, hz]
        · have hz : cca a i j j = 0 := by
            fin_cases j <;> simp [cca]
          simp [hlast, hz]
      · rw [abs_mul]
        exact mul_le_mul (ydn A B hAB d7 i j)
          (hR a i b j) (abs_nonneg _)
          (add_nonneg (abs_nonneg _) (div_nonneg
            (mul_nonneg (fZY i) (fZY j))
            (by norm_num)))
    have oq : |(B i j - byW i j) *
        cca a i b j| ≤
        a3j i * a3j j / 98 *
          |cca a i b j| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (pWP A B hAB d7 i j) (abs_nonneg _)
    calc
      _ = |B i j * (R a i b j - cca a i b j) +
          (B i j - byW i j) * cca a i b j| :=
        congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hdiff oq)
  have hsum : |(∑ i, ∑ j, B i j * R a i b j) - eyk a b| ≤
      ∑ i, ∑ j, E i j := by
    rw [← ydw a b]
    simp only [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j))
  apply hsum.trans
  fin_cases a <;> fin_cases b <;>
    norm_num [E, Fin.sum_univ_three, byW, a3j,
      cca, foD, Matrix.diagonal_apply] <;>
    norm_num [Fin.ext_iff]
theorem ydl
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : ∀ i j, |R i j - eyk i j| ≤ foD i j)
    (v : Fin 3 → ℝ) :
    |(∑ i, ∑ j, v i * v j * R i j) - (v 0 ^ 2 + v 1 ^ 2)| ≤
      (7 / 50 : ℝ) * (2 * v 0 ^ 2 + 2 * v 1 ^ 2 + v 2 ^ 2) := by
  have oq : (∑ i, ∑ j, v i * v j * eyk i j) =
      v 0 ^ 2 + v 1 ^ 2 := by
    norm_num [Fin.sum_univ_three, eyk, Matrix.diagonal_apply]
    ring
  have hsum : |(∑ i, ∑ j, v i * v j * R i j) - (v 0 ^ 2 + v 1 ^ 2)| ≤
      ∑ i, ∑ j, |v i| * |v j| * foD i j := by
    rw [← oq]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_left (hR i j) (by positivity)
  apply hsum.trans
  norm_num [Fin.sum_univ_succ, foD]
  have h01 := sq_nonneg (|v 0| - |v 1|)
  have h02 := sq_nonneg (|v 0| - |v 2|)
  have h12 := sq_nonneg (|v 1| - |v 2|)
  nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), sq_nonneg (v 0),
    sq_nonneg (v 1), sq_nonneg (v 2)]
end PoincareMT.bJD
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
universe u v
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} {X : Type v} {Y : ι → Type v}
  [Qb X] [∀ i, Qb (Y i)]
  [T2Space X] [∀ i, T2Space (Y i)]
  (e : ∀ i, Qe X (Y i))
  (hd : Pairwise (fun i j => Disjoint (e i).source (e j).source))
  (hc : ∀ i, IsClosed {p : X × Y i | p.1 ∈ (e i).source ∧ e i p.1 = p.2})
omit [T2Space X] [∀ i, T2Space (Y i)] in
include hc in
theorem yfr (i : ι) :
    IsClosed {p : Y i × X | p.1 ∈ (e i).target ∧ (e i).symm p.1 = p.2} := by
  have heq : {p : Y i × X | p.1 ∈ (e i).target ∧ (e i).symm p.1 = p.2} =
      Prod.swap ⁻¹' {p : X × Y i | p.1 ∈ (e i).source ∧ e i p.1 = p.2} := by
    ext p
    change (p.1 ∈ (e i).target ∧ (e i).symm p.1 = p.2) ↔
      (p.2 ∈ (e i).source ∧ e i p.2 = p.1)
    constructor
    · rintro ⟨hp, he⟩
      exact ⟨he ▸ (e i).map_target hp, he ▸ (e i).right_inv hp⟩
    · rintro ⟨hp, he⟩
      exact ⟨he ▸ (e i).map_source hp, by rw [← he, (e i).left_inv hp]⟩
  rw [heq]
  exact (hc i).preimage continuous_swap
include hc in
theorem yff (i j : Option ι) :
    IsClosed {p : Piece X Y i × Piece X Y j |
      (overlaps e hd).Rel ⟨i, p.1⟩ ⟨j, p.2⟩} := by
  cases i with
  | none =>
    cases j with
    | none =>
      simpa [Poincare.Gluing.avO.Rel, overlaps, transition] using
        (isClosed_eq (continuous_fst : Qk (Prod.fst : X × X → X)) continuous_snd)
    | some j => exact hc j
  | some i =>
    cases j with
    | none => exact yfr e hc i
    | some j =>
      by_cases h : i = j
      · subst j
        simpa [Poincare.Gluing.avO.Rel, overlaps, transition] using
          (isClosed_eq (continuous_fst : Qk (Prod.fst : Y i × Y i → Y i))
            continuous_snd)
      · have hempty : {p : Y i × Y j |
            (overlaps e hd).Rel ⟨some i, p.1⟩ ⟨some j, p.2⟩} = ∅ := by
          ext p
          change (p.1 ∈ (cTL e i j).source ∧ _) ↔ False
          rw [foF e hd h]
          simp
        rw [hempty]
        exact isClosed_empty
end PoincareMT.alE.Terminal.Gluing
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
section Tensor
variable {epsilon : ℝ} {B B' : abl}
  (hB : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
    ∀ v w, B z v w = B' z v w)
include hB
theorem p1A
    (c : Qe aZ (Qa ℝ (Fin 2)))
    (p : n6) (hp : p.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a b : Fin 3) :
    vh B c p a b =
      vh B' c p a b :=
  hB (c.symm p.1, p.2) hp _ _
theorem yth (u : ℝ)
    (c : Qe aZ (Qa ℝ (Fin 2)))
    (k : ℕ) (p : n6) (hp : p.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a : Fin (2 + k) → Fin 3) :
    abt u c B k p a =
      abt u c B' k p a := by
  induction k generalizing p with
  | zero =>
      dsimp only [abt]
      rw [p1A hB c p hp]
  | succ k ih =>
      dsimp only [abt, awk]
      have heq : (fun q => abt u c B k q (fun i => a i.succ))
          =ᶠ[𝓝 p] (fun q => abt u c B' k q (fun i => a i.succ)) :=
        mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp⟩)
          (fun q hq => ih q hq.2 _)
      erw [heq.fderiv_eq (𝕜 := ℝ)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [ih p hp]
theorem p1B (u : ℝ) (order : ℕ)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ah1 u B order z = ah1 u B' order z := by
  dsimp only [ah1]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext a
  exact yth hB u _ k _ hz a
theorem akJ.congr
    (h : akJ epsilon B') : akJ epsilon B := by
  intro q a b
  apply (h q a b).congr
  intro p hp
  exact p1A hB _ p hp.2 a b
theorem acF.congr {u : ℝ} (h : acF epsilon u B') :
    acF epsilon u B := by
  rcases h with ⟨hsmooth, bound, hbound, nQ⟩
  refine ⟨hsmooth.congr hB, bound, hbound, ?_⟩
  intro z hz
  rw [p1B hB u _ z hz]
  exact nQ z hz
end Tensor
theorem aiP.congr {epsilon : ℝ} {J : Set ℝ}
    {B B' : ℝ → abl}
    (hB : ∀ s ∈ J, ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B s z v w = B' s z v w)
    (h : aiP epsilon J B') : aiP epsilon J B := by
  rcases h with ⟨hsmooth, bound, hbound, nQ⟩
  refine ⟨fun s hs => (hsmooth s hs).congr (hB s hs), bound, hbound, ?_⟩
  intro s hs z hz
  rw [p1B (hB s hs) s _ z hz]
  exact nQ s hs z hz
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.adY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
theorem dMy (g : RiemannianMetric n M)
    (x : M) (v : Qc (𝓡 n) x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
noncomputable def aHK (g : RiemannianMetric n M) (f : M → ℝ)
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x) :
    RiemannianMetric n M where
  inner x := f x • g.inner x
  symm x v w := by
    change f x * g.inner x v w = f x * g.inner x w v
    rw [g.symm]
  pos x v hv := mul_pos (hpos x) (g.pos x v hv)
  isVonNBounded x := by
    let r := Real.sqrt (f x)
    have hr : 0 < r := Real.sqrt_pos.mpr (hpos x)
    have hr2 : r ^ 2 = f x := Real.sq_sqrt (hpos x).le
    let L : Qc (𝓡 n) x →L[ℝ] Qc (𝓡 n) x :=
      r⁻¹ • ContinuousLinearMap.id ℝ _
    refine ((g.isVonNBounded x).image L).subset ?_
    intro v hv
    refine ⟨r • v, ?_, ?_⟩
    · change g.inner x (r • v) (r • v) < 1
      change f x * g.inner x v v < 1 at hv
      calc
        g.inner x (r • v) (r • v) = r ^ 2 * g.inner x v v := by
          simp only [map_smul, smul_apply, smul_eq_mul]
          ring
        _ = f x * g.inner x v v := by rw [hr2]
        _ < 1 := hv
    · change r⁻¹ • (r • v) = v
      simp [smul_smul, hr.ne']
  contMDiff := hf.smul_section g.contMDiff
theorem jhS (g : RiemannianMetric n M) (f : M → ℝ)
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (x : M) (v w : Qc (𝓡 n) x) :
    (aHK g f hf hpos).inner x v w = f x * g.inner x v w := rfl
end PoincareMT.adY
end
section
open scoped Manifold ContDiff
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def c2J (theta : aZ) : E₂ →ₗᵢ[ℝ] E₃ :=
  letI : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  (ℝ ∙ (↑(-theta) : E₃))ᗮ.subtypeₗᵢ.comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2
      (ne_zero_of_mem_unit_sphere (-theta))).repr.symm.toLinearIsometry
theorem aVm (theta : aZ) :
    chartAt E₂ theta theta = 0 := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  change stereographic' 2 (-theta) theta = 0
  change (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere (-theta))).repr
      (stereographic (norm_eq_of_mem_sphere (-theta)) theta) = 0
  rw [stereographic_neg_apply, map_zero]
theorem pBF (theta : aZ) (p : E₂) :
    ((chartAt E₂ theta).symm p : E₃) =
      stereoInvFunAux (↑(-theta) : E₃) (c2J theta p) := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  change ((stereographic' 2 (-theta)).symm p : E₃) =
    stereoInvFunAux (↑(-theta) : E₃)
      ((OrthonormalBasis.fromOrthogonalSpanSingleton 2
        (ne_zero_of_mem_unit_sphere (-theta))).repr.symm p : E₃)
  rw [stereographic'_symm_apply, stereoInvFunAux_apply, smul_add]
set_option backward.isDefEq.respectTransparency false in
theorem xfO (theta : aZ) :
    Qr (fun p : E₂ => ((chartAt E₂ theta).symm p : E₃))
      (c2J theta).toContinuousLinearMap 0 := by
  have o9 : Qr (stereoInvFunAux (↑(-theta) : E₃))
      (ContinuousLinearMap.id ℝ E₃) ((c2J theta).toContinuousLinearMap 0) := by
    simpa only [map_zero] using hasFDerivAt_stereoInvFunAux (↑(-theta) : E₃)
  have h := o9.comp (0 : E₂)
    (c2J theta).toContinuousLinearMap.hasFDerivAt
  have heq : (fun p : E₂ => ((chartAt E₂ theta).symm p : E₃)) =
      stereoInvFunAux (↑(-theta) : E₃) ∘
        (c2J theta).toContinuousLinearMap := by
    funext p
    exact pBF theta p
  rw [heq]
  simpa only [map_zero, ContinuousLinearMap.id_comp] using h
set_option backward.isDefEq.respectTransparency false in
theorem pBG (theta : aZ) (v w : E₂) :
    inner ℝ (E := E₃)
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm 0) (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm 0 v))
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm 0) (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm 0 w)) =
      inner ℝ v w := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  have hzero : (0 : E₂) ∈ (chartAt E₂ theta).target := by
    change (0 : E₂) ∈ (stereographic' 2 (-theta)).target
    simp
  have hc := mdifferentiableAt_atlas_symm (I := 𝓡 2) (chart_mem_atlas _ theta) hzero
  have hi := (contMDiff_coe_sphere (n := 2) (m := ∞)
    ((chartAt E₂ theta).symm 0)).mdifferentiableAt
    (by simp)
  have hpoint (z : E₂) :
      mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm 0) (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm 0 z) =
      c2J theta z := by
    have hcomp := mfderiv_comp (0 : E₂) hi hc
    have hval := congrArg (fun L => L z) hcomp
    rw [mfderiv_eq_fderiv] at hval
    change fderiv ℝ (fun p : E₂ => ((chartAt E₂ theta).symm p : E₃)) 0 z = _ at hval
    rw [(xfO theta).fderiv] at hval
    exact hval.symm
  rw [hpoint, hpoint]
  exact (c2J theta).inner_map_map v w
set_option backward.isDefEq.respectTransparency false in
theorem fWh (theta : aZ) (s : ℝ) :
    ab6 0 (chartAt E₂ theta) (chartAt E₂ theta theta, s) =
      Matrix.diagonal ![(2 : ℝ), 2, 1] := by
  rw [aVm]
  ext i j
  change 2 * (1 - (0 : ℝ)) * inner ℝ (E := E₃)
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm 0)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm 0
          (oK i).1))
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
        ((chartAt E₂ theta).symm 0)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm 0
          (oK j).1)) +
      (oK i).2 * (oK j).2 = _
  rw [pBG]
  fin_cases i <;> fin_cases j <;>
    norm_num [oK, Matrix.diagonal,
      EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
theorem xfP (theta : aZ) (s : ℝ) :
    (ab6 0 (chartAt E₂ theta) (chartAt E₂ theta theta, s))⁻¹ =
      Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 1] := by
  apply Matrix.inv_eq_right_inv
  rw [fWh]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  [T3Space M]
theorem gJd (g : RiemannianMetric n M) (p : M)
    {r : ℝ} (hr : 0 < r) :
    closure (g.ball p r) = {q | g.edist p q ≤ ENNReal.ofReal r} := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jf M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply Subset.antisymm
  · apply closure_minimal ?_
      (isClosed_le (continuous_const.edist continuous_id) continuous_const)
    intro q hq
    change g.edist p q < ENNReal.ofReal r at hq
    exact hq.le
  · intro q hq
    change g.edist p q ≤ ENNReal.ofReal r at hq
    rcases lt_or_eq_of_le hq with hlt | heq
    · exact subset_closure hlt
    · apply EMetric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨δ, _, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
      have hδpos : 0 < δ := ENNReal.ofReal_pos.mp hδ
      obtain ⟨a, ha, har⟩ := exists_between
        (max_lt (half_lt_self hr) (sub_lt_self r (half_pos hδpos)))
      have ha0 : 0 < a := (half_pos hr).trans ((le_max_left _ _).trans_lt ha)
      have iJ : r - a + δ / 2 < δ := by
        have := (le_max_right (r / 2) (r - δ / 2)).trans_lt ha
        linarith
      have hfinite : g.edist p q ≠ ⊤ := by rw [heq]; exact ENNReal.ofReal_ne_top
      obtain ⟨z, hz, l5n, hzq⟩ := g.g93 p q hfinite
        ha0 (half_pos hδpos) (by rw [heq, ENNReal.toReal_ofReal hr.le]; exact har)
      have aYy : z ∈ g.ball p r := by
        change g.edist p z < ENNReal.ofReal r
        rw [hz]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr har
      have hzδ : g.edist z q < ENNReal.ofReal δ := by
        rw [heq, ENNReal.toReal_ofReal hr.le] at hzq
        rw [← ENNReal.ofReal_toReal l5n]
        exact (ENNReal.ofReal_lt_ofReal_iff hδpos).mpr (hzq.trans iJ)
      refine ⟨z, aYy, ?_⟩
      change g.edist q z < ε
      have hcomm : g.edist q z = g.edist z q := Manifold.riemannianEDist_comm
      exact hcomm ▸ hzδ.trans hδε
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [Qd E] [Qf 𝕜 E]
  [Qd F] [Qf 𝕜 F]
  {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V) [Nonempty U] [Nonempty V]
omit [Qd E] [Qf 𝕜 E] [Nonempty U] in
theorem wYj (f : E → F) :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ∀ (p : V) (x : U), f x ∈ V →
      (((extChartAt 𝓘(𝕜, F) p).symm (f x) : V) : F) = f x := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro p x hx
  simpa only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_apply, id_eq] using pwc hV p (f x) hx
theorem wYk {f : E → F} {x : U}
    (hf : Qp 𝓘(𝕜, E) 𝓘(𝕜, F) ∞ f (x : E)) (hx : f x ∈ V) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, F)) (n := ∞)
    ∀ p : V, Qp 𝓘(𝕜, E) 𝓘(𝕜, F) ∞
      (fun y : U => (extChartAt 𝓘(𝕜, F) p).symm (f y)) x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, F)) (n := ∞)
  intro p
  have hi : Qp 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (Subtype.val : U → E) x :=
    (contMDiff_isOpenEmbedding (I := 𝓘(𝕜, E)) (n := ∞)
      hU.isOpenEmbedding_subtypeVal).contMDiffAt
  exact (ise hV p (f x) hx).comp x (hf.comp x hi)
theorem wYl {f : E → F} {x : U}
    (hf : Qw 𝓘(𝕜, E) 𝓘(𝕜, F) f (x : E)) (hx : f x ∈ V) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, F)) (n := ∞)
    ∀ p : V, mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F)
      (fun y : U => (extChartAt 𝓘(𝕜, F) p).symm (f y)) x =
        mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f (x : E) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, F)) (n := ∞)
  intro p
  have hi : Qw 𝓘(𝕜, E) 𝓘(𝕜, E) (Subtype.val : U → E) x :=
    (contMDiff_isOpenEmbedding (I := 𝓘(𝕜, E)) (n := ∞)
      hU.isOpenEmbedding_subtypeVal).mdifferentiable (by simp) x
  have hr := (ise (𝕜 := 𝕜) hV p (f x) hx).mdifferentiableAt
    (by simp)
  have hh := mfderiv_comp x hr (hf.comp x hi)
  erw [fVH (𝕜 := 𝕜) hV p (f x) hx,
    lOW hU 𝓘(𝕜, F) hf] at hh
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L => L v) hh
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace OpenPartialHomeomorph
variable {E F H H' M X : Type*}
  [Qd E] [Qf ℝ E]
  [Qd F] [Qf ℝ F]
  [Qb H] [Qb H']
  {I : Qy ℝ E H} {J : Qy ℝ F H'}
  [Qb M] [Qb X] [Qg H M] [Qg H' X]
theorem lOw
    {m : ℕ∞ω} (hm : 1 ≤ m)
    (e : Qe M X)
    (hf : Qi I J m e e.source) (hi : Qi J I m e.symm e.target)
    {S W : Set M} (hS : S ⊆ e.source) (hW : IsOpen W) (hWs : W ⊆ e.source)
    {x : M} (hxW : x ∈ W)
    (hlocal : ∃ U : Set M, ∃ f : M → ℝ,
      IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, y ∈ S ↔ f y ≤ 0) ∧ f x = 0 ∧
      Qi I 𝓘(ℝ, ℝ) m f U ∧
      ∃ d : Qc I x, mvfderiv I f x d ≠ 0) :
    ∃ V : Set X, ∃ g : X → ℝ,
      IsOpen V ∧ e x ∈ V ∧ V ⊆ e '' W ∧
      (∀ y ∈ V, y ∈ e '' S ↔ g y ≤ 0) ∧ g (e x) = 0 ∧
      Qi J 𝓘(ℝ, ℝ) m g V ∧
      ∃ d : Qc J (e x), d ≠ 0 ∧ mvfderiv J g (e x) d ≠ 0 := by
  have hm0 : m ≠ 0 := by
    intro hzero
    simp [hzero] at hm
  obtain ⟨U, f, hU, hxU, fVD, hzero, hsmooth, d, hd⟩ := hlocal
  let V := e '' (U ∩ W)
  let g : X → ℝ := f ∘ e.symm
  have hUW : U ∩ W ⊆ e.source := fun _ hz => hWs hz.2
  have hVo : IsOpen V := e.isOpen_image_of_subset_source (hU.inter hW) hUW
  have hxV : e x ∈ V := ⟨x, ⟨hxU, hxW⟩, rfl⟩
  have hVt : V ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hUW hz)
  have hmap : MapsTo e.symm V U := by
    rintro _ ⟨z, hz, rfl⟩
    simpa only [e.left_inv (hUW hz)] using hz.1
  have hg : Qi J 𝓘(ℝ, ℝ) m g V :=
    hsmooth.comp (hi.mono hVt) hmap
  have hxs := hWs hxW
  have hfa := ((hf x hxs).contMDiffAt (e.open_source.mem_nhds hxs)).mdifferentiableAt
    hm0
  have hga := ((hg (e x) hxV).contMDiffAt (hVo.mem_nhds hxV)).mdifferentiableAt hm0
  have heq : g ∘ e =ᶠ[𝓝 x] f := by
    filter_upwards [e.open_source.mem_nhds hxs] with z hz
    simp only [g, Function.comp_apply, e.left_inv hz]
  have hderiv := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  have yA : mvfderiv J g (e x) (mfderiv I J e x d) = mvfderiv I f x d := by
    change mfderiv J 𝓘(ℝ, ℝ) g (e x) (mfderiv I J e x d) =
      mfderiv I 𝓘(ℝ, ℝ) f x d
    exact (mfderiv_comp_apply x hga hfa d).symm.trans (congrArg (fun A => A d) hderiv)
  have hnonzero : mvfderiv J g (e x) (mfderiv I J e x d) ≠ 0 := yA ▸ hd
  refine ⟨V, g, hVo, hxV, image_mono inter_subset_right, ?_, ?_, hg,
    mfderiv I J e x d, ?_, hnonzero⟩
  · rintro y ⟨z, hz, rfl⟩
    rw [((OpenPartialHomeomorph.brh.dUd e) hS).apply_mem_iff (hUW hz)]
    simpa only [g, Function.comp_apply, e.left_inv (hUW hz)] using fVD z hz.1
  · simpa only [g, Function.comp_apply, e.left_inv hxs] using hzero
  · intro hzero
    exact hnonzero (by rw [hzero, map_zero])
end OpenPartialHomeomorph
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem aVm (q : aZ) :
    chartAt E₂ q q = 0 := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  change stereographic' 2 (-q) q = 0
  change (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere (-q))).repr
      (stereographic (norm_eq_of_mem_sphere (-q)) q) = 0
  rw [stereographic_neg_apply, map_zero]
theorem lOK (u : ℝ) (q : aZ) (r : ℝ) :
    ab6 u (chartAt E₂ q) (chartAt E₂ q q, r) =
      Matrix.diagonal ![2 * (1 - u), 2 * (1 - u), 1] := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  rw [aVm]
  ext i j
  change 2 * (1 - u) * inner ℝ (E := E₃)
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => (z : E₃))
        ((chartAt E₂ q).symm 0)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm 0
          (oK i).1))
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => (z : E₃))
        ((chartAt E₂ q).symm 0)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm 0
          (oK j).1)) +
      (oK i).2 * (oK j).2 = _
  have hpair := jPZ (E := E₃) (n := 2) q (0 : E₂)
    (oK i).1 (oK j).1
  have jD : (16 : ℝ) / (‖(0 : E₂)‖ ^ 2 + 4) ^ 2 = 1 := by norm_num
  rw [hpair, jD, one_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [oK, Matrix.diagonal,
      EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
theorem ebr {u : ℝ} (hu : u ≠ 1)
    (q : aZ) (r : ℝ) :
    (ab6 u (chartAt E₂ q) (chartAt E₂ q q, r))⁻¹ =
      Matrix.diagonal ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] := by
  have hne : (2 * (1 - u) : ℝ) ≠ 0 := by
    have : (1 - u : ℝ) ≠ 0 := sub_ne_zero.mpr hu.symm
    exact mul_ne_zero two_ne_zero this
  apply Matrix.inv_eq_right_inv
  rw [lOK, Matrix.diagonal_mul_diagonal]
  have hvec :
      (![2 * (1 - u), 2 * (1 - u), 1] *
        ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] : Fin 3 → ℝ) = 1 := by
    ext i
    fin_cases i
    · exact mul_inv_cancel₀ hne
    · exact mul_inv_cancel₀ hne
    · exact one_mul (1 : ℝ)
  change Matrix.diagonal
      (![2 * (1 - u), 2 * (1 - u), 1] *
        ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1]) = 1
  rw [hvec]
  exact Matrix.diagonal_one
theorem psE {T : ℝ} (hT : T < 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) T) (q : aZ) (r : ℝ)
    (i j : Fin 3) :
    |((ab6 u (chartAt E₂ q) (chartAt E₂ q q, r))⁻¹ i j)| ≤
      max 1 ((2 * (1 - T))⁻¹) := by
  have hu1 : u ≠ 1 := (hu.2.trans_lt hT).ne
  have hpos : 0 < 1 - T := sub_pos.mpr hT
  have hle : 0 < 1 - u := sub_pos.mpr (hu.2.trans_lt hT)
  have hinv :
      (2 * (1 - u))⁻¹ ≤ (2 * (1 - T))⁻¹ :=
    inv_anti₀ (mul_pos two_pos hpos)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hu.2 1) two_pos.le)
  rw [ebr hu1 q r, Matrix.diagonal_apply]
  split_ifs with hij
  · subst j
    fin_cases i
    · change |(2 * (1 - u))⁻¹| ≤ _
      rw [abs_of_pos (inv_pos.mpr (mul_pos two_pos hle))]
      exact hinv.trans (le_max_right _ _)
    · change |(2 * (1 - u))⁻¹| ≤ _
      rw [abs_of_pos (inv_pos.mpr (mul_pos two_pos hle))]
      exact hinv.trans (le_max_right _ _)
    · change |(1 : ℝ)| ≤ _
      rw [abs_one]
      exact le_max_left _ _
  · rw [abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
theorem lNo {u : ℝ}
    (c : Qe aZ E₂)
    (p : n6) {r : ℕ}
    (T : (Fin r → Fin 3) → ℝ) {M δ : ℝ} (hM : 0 ≤ M)
    (hinv : ∀ i j, |((ab6 u c p)⁻¹ i j)| ≤ M)
    (hT : ∀ a, |T a| ≤ δ) :
    akP u c p T ≤
      ((3 : ℝ) ^ r) ^ 2 * M ^ r * δ ^ 2 := by
  classical
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hT fun _ => 0)
  have hab (a b : Fin r → Fin 3) :
      |∏ i, (ab6 u c p)⁻¹ (a i) (b i)| ≤ M ^ r := by
    rw [Finset.abs_prod]
    calc
      (∏ i, |(ab6 u c p)⁻¹ (a i) (b i)|) ≤ ∏ _i : Fin r, M :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hinv _ _
      _ = M ^ r := by simp [Finset.prod_const, Finset.card_univ]
  have hterm (a b : Fin r → Fin 3) :
      |((∏ i, (ab6 u c p)⁻¹ (a i) (b i)) * T a * T b)| ≤
        M ^ r * δ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ M ^ r * δ * δ := by
        refine mul_le_mul ?_ (hT b) (abs_nonneg _) (mul_nonneg (pow_nonneg hM _) hδ)
        exact mul_le_mul (hab a b) (hT a) (abs_nonneg _) (pow_nonneg hM _)
      _ = M ^ r * δ ^ 2 := by ring
  apply (le_abs_self _).trans
  unfold akP
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  have hinner (a : Fin r → Fin 3) :
      ‖∑ b, (∏ i, (ab6 u c p)⁻¹ (a i) (b i)) * T a * T b‖ ≤
        (3 : ℝ) ^ r * M ^ r * δ ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ b, ‖(∏ i, (ab6 u c p)⁻¹ (a i) (b i)) * T a * T b‖ ≤
          ∑ _b : Fin r → Fin 3, M ^ r * δ ^ 2 :=
        Finset.sum_le_sum fun b _ => by
          rw [Real.norm_eq_abs]
          exact hterm a b
      _ = (3 : ℝ) ^ r * M ^ r * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
  refine (Finset.sum_le_sum fun a _ => hinner a).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact le_of_eq (by ring)
theorem psF {u : ℝ} {B : abl}
    {order : ℕ} {z : e8} {M δ : ℝ} (hM : 0 ≤ M)
    (hinv : ∀ i j,
      |((ab6 u (chartAt E₂ z.1)
          (chartAt E₂ z.1 z.1, z.2))⁻¹ i j)| ≤ M)
    (hT : ∀ k ≤ order, ∀ a,
      |abt u (chartAt E₂ z.1) B k
        (chartAt E₂ z.1 z.1, z.2) a| ≤ δ) :
    ah1 u B order z ≤
      ∑ k ∈ Finset.range (order + 1),
        ((3 : ℝ) ^ (2 + k)) ^ 2 * M ^ (2 + k) * δ ^ 2 := by
  dsimp only [ah1]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact lNo _ _ _
    (hinv := hinv) (hT := hT k hk') hM
end PoincareMT.nD
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
section Normed
variable {E : Type*} [Qd E] [Qf ℝ E]
noncomputable def jQl (x : ({0}ᶜ : Set E)) : sphere (0 : E) 1 :=
  ⟨‖(x : E)‖⁻¹ • (x : E), by
    have hx : (x : E) ≠ 0 := x.property
    simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩
noncomputable def eUa (x : ({0}ᶜ : Set E)) :
    sphere (0 : E) 1 × ℝ :=
  (jQl x, ‖(x : E)‖ - 1)
def isL (p : sphere (0 : E) 1 × ℝ) : E :=
  (p.2 + 1) • (p.1 : E)
theorem wYN (x : ({0}ᶜ : Set E)) :
    isL (eUa x) = (x : E) := by
  have hx : (x : E) ≠ 0 := x.property
  simp [isL, eUa, jQl,
    smul_smul, norm_ne_zero_iff.mpr hx]
end Normed
variable {E : Type*} [Qd E] [Ja ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  [Nonempty ({0}ᶜ : Set E)]
local instance : Qg E ({0}ᶜ : Set E) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.singletonChartedSpace
local instance : Qj 𝓘(ℝ, E) ω ({0}ᶜ : Set E) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isManifold_singleton
variable {m : ℕ∞ω}
theorem pwk :
    Qo 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m (fun x : ({0}ᶜ : Set E) => ‖(x : E)‖) := by
  have hcoe : Qo 𝓘(ℝ, E) 𝓘(ℝ, E) m
      (Subtype.val : ({0}ᶜ : Set E) → E) :=
    contMDiff_isOpenEmbedding isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  intro x
  exact (contDiffAt_norm ℝ (show (x : E) ≠ 0 from x.property)).contMDiffAt.comp x (hcoe x)
theorem wYO :
    Qo 𝓘(ℝ, E) (𝓡 n) m (jQl (E := E)) := by
  have hcoe : Qo 𝓘(ℝ, E) 𝓘(ℝ, E) m
      (Subtype.val : ({0}ᶜ : Set E) → E) :=
    contMDiff_isOpenEmbedding isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hn := pwk (E := E) (m := m)
  have hi := hn.inv₀ (fun x => norm_ne_zero_iff.mpr (show (x : E) ≠ 0 from x.property))
  exact (hi.smul hcoe).codRestrict_sphere (fun x => (jQl x).property)
theorem lPM :
    Qo 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) m
      (eUa (E := E)) :=
  wYO.prodMk (pwk.sub contMDiff_const)
omit [Nonempty ({0}ᶜ : Set E)] in
theorem wYP :
    Qo ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) m
      (isL (E := E)) :=
  (contMDiff_snd.add contMDiff_const).smul (contMDiff_coe_sphere.comp contMDiff_fst)
theorem wYm (x : ({0}ᶜ : Set E)) :
    Function.Injective
      (mfderiv 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) eUa x) := by
  have hcomp := mfderiv_comp x
    ((wYP (n := n) (m := ∞)).mdifferentiable (by simp)
      (eUa x))
    ((lPM (n := n) (m := ∞)).mdifferentiable (by simp) x)
  have hid : isL ∘ eUa =
      (Subtype.val : ({0}ᶜ : Set E) → E) :=
    funext wYN
  rw [hid, eT1 isOpen_compl_singleton] at hcomp
  intro v w hvw
  have h := congrArg
    (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
      isL (eUa x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
  exact h
end PoincareMT.nD
end
end
section
open Set Filter
open scoped Topology BigOperators
theorem wXS
    {E : ℕ → ℝ → ℝ} {a b C M : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, Qm (E i) (Icc a b))
    (hd : ∀ i t, t ∈ Ioo a b → Qs ℝ (E i) t)
    (oC : ∀ i, E i a = if i = 0 then M else 0)
    (hn : ∀ i t, t ∈ Icc a b → 0 ≤ E i t)
    (hb : ∀ i t, t ∈ Icc a b → E i t ≤ M)
    (hr0 : ∀ t ∈ Ioo a b, deriv (E 0) t ≤ 0)
    (hr : ∀ n t, t ∈ Ioo a b →
      deriv (E (n + 1)) t ≤ C * (E n t + E (n + 1) t + E (n + 2) t)) :
    ∀ j t, t ∈ Icc a b → E j t ≤ M * (1 / 2 : ℝ) ^ j * Real.exp (9 * C * (t - a)) := by
  intro j
  let w := fun i => (1 / 2 : ℝ) ^ Nat.dist i j
  let F := fun k t => ∑ i ∈ Finset.range (k + j + 3), w i * E i t
  have hw (i) : 0 ≤ w i := pow_nonneg (by norm_num) _
  have hFc (k) : Qm (F k) (Icc a b) :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hc i))
  have hFd (k) (t : ℝ) (ht : t ∈ Ioo a b) :
      Ql (F k) (∑ i ∈ Finset.range (k + j + 3), w i * deriv (E i) t) t :=
    HasDerivAt.fun_sum (fun i _ => (hd i t ht).hasDerivAt.const_mul (w i))
  have hF0 (k) : F k a = M * (1 / 2 : ℝ) ^ j := by
    simp [F, oC, w, Nat.dist_zero_left, mul_comm]
  have hFr (k) (t : ℝ) (ht : t ∈ Ioo a b) :
      deriv (F k) t ≤ 9 * C * F k t + 2 * C * M * (1 / 2 : ℝ) ^ (k + 3) := by
    rw [(hFd k t ht).deriv]
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have azo : Nat.dist (k + j + 3) j = k + 3 := by simp only [Nat.dist]; omega
    have htail : w (k + j + 3) * E (k + j + 3) t ≤ (1 / 2 : ℝ) ^ (k + 3) * M := by
      dsimp only [w]
      rw [azo]
      exact mul_le_mul_of_nonneg_left (hb _ t ht') (pow_nonneg (by norm_num) _)
    calc
      _ ≤ 9 * C * F k t + 2 * C * (w (k + j + 3) * E (k + j + 3) t) :=
        wXQ (fun i => hn i t ht') hw
          (wXP j) hC (hr0 t ht) (fun n => hr n t ht) (k + j)
      _ ≤ 9 * C * F k t + 2 * C * ((1 / 2 : ℝ) ^ (k + 3) * M) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = _ := by ring
  have hFg (k) (t : ℝ) (ht : t ∈ Icc a b) : F k t ≤
      gronwallBound (M * (1 / 2 : ℝ) ^ j) (9 * C)
        (2 * C * M * (1 / 2 : ℝ) ^ (k + 3)) (t - a) :=
    pv6 (hFc k)
      (fun s hs => (hFd k s hs).differentiableAt) (hF0 k).le (hFr k) t ht
  intro t ht
  have hle (k : ℕ) : E j t ≤ gronwallBound (M * (1 / 2 : ℝ) ^ j) (9 * C)
      (2 * C * M * (1 / 2 : ℝ) ^ (k + 3)) (t - a) := by
    have hs : w j * E j t ≤ F k t := by
      apply Finset.single_le_sum (s := Finset.range (k + j + 3)) (f := fun i => w i * E i t)
      · exact fun i _ => mul_nonneg (hw i) (hn i t ht)
      · exact Finset.mem_range.mpr (by omega)
    have hj : w j = 1 := by simp [w]
    have hs' : E j t ≤ F k t := by simpa only [hj, one_mul] using hs
    exact hs'.trans (hFg k t ht)
  have hp : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have oQ : Tendsto (fun k : ℕ => 2 * C * M * (1 / 2 : ℝ) ^ (k + 3))
      atTop (𝓝 0) := by
    simpa only [pow_add, mul_zero, zero_mul] using
      (hp.mul_const ((1 / 2 : ℝ) ^ 3)).const_mul (2 * C * M)
  have hg : Tendsto (fun k : ℕ => gronwallBound (M * (1 / 2 : ℝ) ^ j) (9 * C)
      (2 * C * M * (1 / 2 : ℝ) ^ (k + 3)) (t - a))
      atTop (𝓝 (M * (1 / 2 : ℝ) ^ j * Real.exp (9 * C * (t - a)))) := by
    simpa only [Function.comp_def, gronwallBound_ε0] using
      ((gronwallBound_continuous_ε (M * (1 / 2 : ℝ) ^ j) (9 * C) (t - a)).tendsto 0).comp oQ
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hg hle
end
section
namespace Poincare
variable {E : Type*} [Qd E] [Ja ℝ E]
theorem pwg {A B C : ℝ → ℝ} {A' B' C' : ℝ} {x : E}
    (hx : x ≠ 0) (hA : Ql A A' ‖x‖) (hB : Ql B B' ‖x‖)
    (hC : Ql C C' ‖x‖) (u v w : E) :
    fderiv ℝ (fun y => bXO (A ‖y‖) (B ‖y‖) (C ‖y‖) y u v) x w =
      (A' / ‖x‖ * inner ℝ x w) • (inner ℝ x u • v + inner ℝ x v • u) +
      A ‖x‖ • (inner ℝ w u • v + inner ℝ w v • u) +
      (B' / ‖x‖ * inner ℝ x w * inner ℝ u v) • x +
      (B ‖x‖ * inner ℝ u v) • w +
      (C' / ‖x‖ * inner ℝ x w * inner ℝ x u * inner ℝ x v +
        C ‖x‖ * (inner ℝ w u * inner ℝ x v + inner ℝ x u * inner ℝ w v)) • x +
      (C ‖x‖ * inner ℝ x u * inner ℝ x v) • w := by
  have hu := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const u x)
  have hv := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const v x)
  have h := (((isJ hx hA).smul
    ((hu.smul_const v).add (hv.smul_const u))).add
    (((isJ hx hB).mul_const (inner ℝ u v)).smul (hasFDerivAt_id x))).add
    ((((isJ hx hC).mul hu).mul hv).smul (hasFDerivAt_id x))
  change Qr
    (fun y => bXO (A ‖y‖) (B ‖y‖) (C ‖y‖) y u v) _ x at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    ContinuousLinearMap.smulRight_apply, fderivInnerCLM_apply, inner_zero_right,
    zero_add, innerSL_apply_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply,
    id_eq]
  module
theorem pv4 {A B C : ℝ → ℝ} {A' B' C' : ℝ}
    {x : E} (hx : x ≠ 0) (hA : Ql A A' ‖x‖) (hB : Ql B B' ‖x‖)
    (hC : Ql C C' ‖x‖) (u v w : E) :
    let a := A ‖x‖
    let b := B ‖x‖
    let c := C ‖x‖
    fderiv ℝ (fun y => bXO (A ‖y‖) (B ‖y‖) (C ‖y‖) y v w) x u +
        bXO a b c x u (bXO a b c x v w) -
      (fderiv ℝ (fun y => bXO (A ‖y‖) (B ‖y‖) (C ‖y‖) y u w) x v +
        bXO a b c x v (bXO a b c x u w)) =
      (b - a + a * b * ‖x‖ ^ 2) • (inner ℝ v w • u - inner ℝ u w • v) +
      ((c - A' / ‖x‖ + a ^ 2 + a * c * ‖x‖ ^ 2) * inner ℝ x w) •
        (inner ℝ x v • u - inner ℝ x u • v) +
      ((B' / ‖x‖ - c + b ^ 2 + b * c * ‖x‖ ^ 2) *
        (inner ℝ x u * inner ℝ v w - inner ℝ x v * inner ℝ u w)) • x := by
  dsimp only
  rw [pwg hx hA hB hC, pwg hx hA hB hC]
  simp only [bXO, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm u v, real_inner_comm x u, real_inner_comm x v]
  module
end Poincare
end
section
namespace Poincare
variable {E : Type*} [Qd E] [Ja ℝ E]
theorem wYE (l c b A B C : ℝ) (x u v w : E)
    (hr : c + b * ‖x‖ ^ 2 = l) :
    c * inner ℝ (bXO A B C x u v) w +
        b * (inner ℝ x (bXO A B C x u v) * inner ℝ x w) =
      c * A * (inner ℝ x u * inner ℝ v w + inner ℝ x v * inner ℝ u w) +
        l * B * inner ℝ u v * inner ℝ x w +
        (l * C + 2 * A * b) * inner ℝ x u * inner ℝ x v * inner ℝ x w := by
  simp only [bXO, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linear_combination
    (B * inner ℝ u v * inner ℝ x w +
      C * inner ℝ x u * inner ℝ x v * inner ℝ x w) * hr
theorem wYF (l c b d e A B C : ℝ) (x u v w : E)
    (hr : c + b * ‖x‖ ^ 2 = l) (hA : 2 * c * A = d)
    (hB : 2 * l * B = 2 * b - d) (hC : 2 * (l * C + 2 * A * b) = e) :
    2 * (c * inner ℝ (bXO A B C x u v) w +
      b * (inner ℝ x (bXO A B C x u v) * inner ℝ x w)) =
      (d * inner ℝ x u * inner ℝ v w +
        e * inner ℝ x u * (inner ℝ x v * inner ℝ x w) +
        b * (inner ℝ u v * inner ℝ x w + inner ℝ x v * inner ℝ u w)) +
      (d * inner ℝ x v * inner ℝ w u +
        e * inner ℝ x v * (inner ℝ x w * inner ℝ x u) +
        b * (inner ℝ v w * inner ℝ x u + inner ℝ x w * inner ℝ v u)) -
      (d * inner ℝ x w * inner ℝ u v +
        e * inner ℝ x w * (inner ℝ x u * inner ℝ x v) +
        b * (inner ℝ w u * inner ℝ x v + inner ℝ x u * inner ℝ w v)) := by
  rw [wYE l c b A B C x u v w hr]
  rw [real_inner_comm u w, real_inner_comm u v, real_inner_comm v w]
  linear_combination
    (inner ℝ x u * inner ℝ v w + inner ℝ x v * inner ℝ u w) * hA +
    (inner ℝ u v * inner ℝ x w) * hB +
    (inner ℝ x u * inner ℝ x v * inner ℝ x w) * hC
end Poincare
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem irY
    {n m : ℕ} {M N : Type*} [Qb M] [Qb N]
    [Qg (Qa ℝ (Fin n)) M]
    [Qg (Qa ℝ (Fin m)) N]
    [Qj (𝓡 n) ∞ M] [Qj (𝓡 m) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (η : ℝ → M) (γ : ℝ → N) (a b : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Ioo a b,
      g.cV (η t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) η t 1) ≤
        C * h.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 m) γ t 1)) :
    g.pathELength η a b ≤ ENNReal.ofReal C * h.pathELength γ a b := by
  rw [g.aUb, h.aUb,
    ← restrict_Ioo_eq_restrict_Icc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  exact (ENNReal.ofReal_le_ofReal (hbound t ht)).trans_eq (ENNReal.ofReal_mul hC)
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem lNp
    {n m : ℕ} {M N : Type*} [Qb M] [Qb N]
    [Qg (Qa ℝ (Fin n)) M]
    [Qg (Qa ℝ (Fin m)) N]
    [Qj (𝓡 n) ∞ M] [Qj (𝓡 m) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    {x : M} {y : N} (v : Qc (𝓡 n) x) (w : Qc (𝓡 m) y)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hbound : (1 / 2 : ℝ) * g.inner x v v ≤ Q * h.inner y w w) :
    g.cV x v ≤ 2 * Real.sqrt Q * h.cV y w := by
  have hh : 0 ≤ h.inner y w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (h.pos y w hw).le
  change Real.sqrt (g.inner x v v) ≤ 2 * Real.sqrt Q * Real.sqrt (h.inner y w w)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt hh]
  nlinarith [mul_nonneg hQ hh]
end PoincareMT.RiemannianMetric
end
section
open Set Topology
universe u
namespace Poincare.Gluing
variable {X : Type u} [Qb X]
def irZ (e : Qe X X) (he : e.symm = e) :
    avO (fun _ : Bool => X) where
  transition i j := if i = j then OpenPartialHomeomorph.refl X else e
  self i := if_pos rfl
  inverse i j := by
    by_cases h : i = j
    · subst j
      simp
    · simp only [if_neg h, if_neg (Ne.symm h), he]
  ir0 i j k x hx hy := by
    cases i <;> cases j <;> cases k <;>
      simp_all only [Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
        if_pos, if_neg, OpenPartialHomeomorph.refl_source, mem_univ,
        OpenPartialHomeomorph.refl_apply, id_eq]
  comp_apply i j k x hx hy := by
    cases i <;> cases j <;> cases k <;>
      simp_all only [Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
        if_pos, if_neg, OpenPartialHomeomorph.refl_apply,
        OpenPartialHomeomorph.refl_source, mem_univ, id_eq]
    all_goals simpa only [he] using e.left_inv hx
theorem ir1 (e : Qe X X)
    (he : e.symm = e) {i j : Bool} (hij : i ≠ j) :
    (irZ e he).transition i j = e := if_neg hij
theorem wSd [T2Space X] (e : Qe X X)
    (he : e.symm = e)
    (r7 : IsClosed {p : X × X | p.1 ∈ e.source ∧ e p.1 = p.2}) :
    ∀ i j, IsClosed {p : X × X | (irZ e he).Rel ⟨i, p.1⟩ ⟨j, p.2⟩} := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [avO.Rel, avO.self,
      OpenPartialHomeomorph.refl_source, mem_univ, true_and,
      OpenPartialHomeomorph.refl_apply, id_eq] using
      (isClosed_eq continuous_fst continuous_snd : IsClosed {p : X × X | p.1 = p.2})
  · simpa only [avO.Rel, ir1 e he hij] using r7
theorem wSe (e : Qe X X)
    (he : e.symm = e) {K : Set X} (hK : Qz K)
    (hcover : ∀ x : X, x ∈ K ∨ x ∈ e.source ∧ e x ∈ K) :
    CompactSpace (Quotient (irZ e he).setoid) := by
  let D := irZ e he
  have hc := (hK.image (D.buM false).continuous).union
    (hK.image (D.buM true).continuous)
  have kL : D.include false '' K ∪ D.include true '' K = univ := by
    apply eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
      rcases a with ⟨i, x⟩
      change D.include i x ∈ _
      rcases hcover x with hx | ⟨hx, hex⟩
      · cases i
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩
      · have heq : D.include i x = D.include (!i) (e x) := by
          apply (D.bZv i (!i) x (e x)).mpr
          have hne : i ≠ !i := by cases i <;> decide
          rw [show D.transition i (!i) = e from ir1 e he hne]
          exact ⟨hx, rfl⟩
        rw [heq]
        cases i
        · exact Or.inr ⟨e x, hex, rfl⟩
        · exact Or.inl ⟨e x, hex, rfl⟩
  exact ⟨kL ▸ hc⟩
end Poincare.Gluing
end
section
open Set MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.nD
theorem wXC {a : ℝ} (ha : 0 ≤ a) : a5Q a 0 = 1 := by
  rw [isG ha, zero_div, Real.cos_zero]
theorem wWS {a r : ℝ} (ha : a ≤ Real.pi / 2) (hr : 0 ≤ r) :
    deriv (a5Q a) r ≤ 0 := by
  have hd := (ebI a).differentiable (by simp)
  rw [← hd.differentiableAt.derivWithin (uniqueDiffOn_Ici 0 r hr)]
  exact (wXD ha).derivWithin_nonpos
theorem isF {a r : ℝ} (ha : 0 ≤ a) (hapi : a ≤ Real.pi / 2)
    (hr : 0 < r) : 0 < aSj a r := by
  apply intervalIntegral.integral_pos hr (ebI a).continuous.continuousOn
  · intro x hx
    exact jQe hapi hx.1.le
  · exact ⟨0, ⟨le_rfl, hr.le⟩, by rw [wXC ha]; norm_num⟩
theorem wXj (a : ℝ) {r : ℝ} (hr : 0 ≤ r) : aSj a r ≤ r := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hr
    ((ebI a).continuous.intervalIntegrable 0 r)
    (continuous_const.intervalIntegrable 0 r) (fun x _ => lPw a x)
  simpa only [aSj, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] using h
theorem wXE {a r : ℝ} (ha : a ≤ Real.pi / 2)
    (hn : aSj a Real.pi = Real.sqrt 2) (hr : a + 1 / 2 ≤ r) :
    aSj a r = Real.sqrt 2 := by
  rw [pvY (s := Real.pi) hr (by linarith [Real.pi_gt_three]), hn]
end PoincareMT.nD
end
section
open Set Filter Metric
open scoped Topology
variable {E F ι P : Type*} [Qd E] [Qf ℝ E]
  [Qd F] [Qf ℝ F] {l : Filter ι}
theorem Filter.Tendsto.po5
    {chu : ι → E →L[ℝ] F} {L : E →L[ℝ] F}
    (hL : Tendsto chu l (𝓝 L)) {K : Set E} (hK : Qz K) :
    Qn (fun i x => chu i x) (fun x => L x) l K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := max C 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  filter_upwards [hL.eventually (Metric.ball_mem_nhds L (div_pos hepsilon hB))] with i hi
  intro x hx
  have hn : ‖chu i - L‖ < epsilon / B := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hi
  have hxB : ‖x‖ ≤ B := (hC x hx).trans (le_max_left _ _)
  have hbound : ‖(chu i - L) x‖ < epsilon := calc
    ‖(chu i - L) x‖ ≤ ‖chu i - L‖ * ‖x‖ := (chu i - L).le_opNorm x
    _ ≤ ‖chu i - L‖ * B := mul_le_mul_of_nonneg_left hxB (norm_nonneg _)
    _ < epsilon / B * B := mul_lt_mul_of_pos_right hn hB
    _ = epsilon := div_mul_cancel₀ _ hB.ne'
  simpa only [dist_eq_norm, sub_apply, norm_sub_rev] using hbound
theorem TendstoUniformlyOn.wGN
    {chu : ι → P → E →L[ℝ] F} {L : P → E →L[ℝ] F} {K : Set P}
    (hL : Qn (fun i (z : P × E) => chu i z.1 z.2)
      (fun z => L z.1 z.2) l (K ×ˢ closedBall 0 1)) :
    Qn chu L l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hL ⊢
  intro epsilon hepsilon
  filter_upwards [hL (epsilon / 2) (half_pos hepsilon)] with i hi
  intro p hp
  have hbound : ‖chu i p - L p‖ ≤ epsilon / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hepsilon).le
    intro v hv
    have hvB : v ∈ closedBall (0 : E) 1 := by
      simpa only [mem_closedBall, dist_zero_right, hv] using (le_refl (1 : ℝ))
    have h := (hi (p, v) ⟨hp, hvB⟩).le
    simpa only [dist_eq_norm, sub_apply, norm_sub_rev] using h
  simpa only [dist_eq_norm, norm_sub_rev] using hbound.trans_lt (half_lt_self hepsilon)
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
universe u
theorem lLj
    {E F ι : Type*} [Qd E] [Qf ℝ E]
    [Qd F] [Qf ℝ F] {l : Filter ι}
    {fseq : ι → E → F} {f : E → F} {K : Set E}
    (h : Qn (fun i => iteratedFDeriv ℝ 0 (fseq i))
      (iteratedFDeriv ℝ 0 f) l K) : Qn fseq f l K := by
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → E)).comp_tendstoUniformlyOn h
theorem wGx
    {E F ι : Type*} [Qd E] [Qf ℝ E]
    [Qd F] [Qf ℝ F] {l : Filter ι}
    {fseq : ι → E → F} {f : E → F} {K : Set E} {j : ℕ}
    (h : Qn (fun i => iteratedFDeriv ℝ j (fderiv ℝ (fseq i)))
      (iteratedFDeriv ℝ j (fderiv ℝ f)) l K) :
    Qn (fun i => iteratedFDeriv ℝ (j + 1) (fseq i))
      (iteratedFDeriv ℝ (j + 1) f) l K := by
  have hc := (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.isometry.uniformContinuous
  have hconv := hc.comp_tendstoUniformlyOn h
  have he (g : E → F) : iteratedFDeriv ℝ (j + 1) g =
      (continuousMultilinearCurryRightEquiv' ℝ j E F).symm ∘
        iteratedFDeriv ℝ j (fderiv ℝ g) :=
    funext fun _ => iteratedFDeriv_succ_eq_comp_right
  simpa only [he] using hconv
theorem poT
    {E F G ι : Type*} [Qd E] [Qf ℝ E]
    [Qd F] [Qf ℝ F]
    [Qd G] [Qf ℝ G] {l : Filter ι}
    {fseq : ι → E → F} {f : E → F} {aa1 : ι → E → G} {g : E → G} {K : Set E} (j : ℕ)
    (hf : ∀ x ∈ K, Qu ℝ ∞ f x) (hg : ∀ x ∈ K, Qu ℝ ∞ g x)
    (hfs : ∀ᶠ i in l, ∀ x ∈ K, Qu ℝ ∞ (fseq i) x)
    (hgs : ∀ᶠ i in l, ∀ x ∈ K, Qu ℝ ∞ (aa1 i) x)
    (aO6 : Qn (fun i => iteratedFDeriv ℝ j (fseq i))
      (iteratedFDeriv ℝ j f) l K)
    (bq4 : Qn (fun i => iteratedFDeriv ℝ j (aa1 i))
      (iteratedFDeriv ℝ j g) l K) :
    Qn (fun i => iteratedFDeriv ℝ j (fun x => (fseq i x, aa1 i x)))
      (iteratedFDeriv ℝ j (fun x => (f x, g x))) l K := by
  have hprod := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) F G).isometry
  have hconv := hprod.uniformContinuous.comp_tendstoUniformlyOn (aO6.eTA bq4)
  apply (hconv.congr ?_).congr_right ?_
  · filter_upwards [hfs, hgs] with i hfi hgi
    intro x hx
    exact (iteratedFDeriv_prodMk (hfi x hx) (hgi x hx) (by exact_mod_cast le_top)).symm
  · intro x hx
    exact (iteratedFDeriv_prodMk (hf x hx) (hg x hx) (by exact_mod_cast le_top)).symm
private theorem poU
    {E F G : Type*} [Qd E] [Qf ℝ E]
    [Qd F] [Qf ℝ F]
    [Qd G] [Qf ℝ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : Qu ℝ ∞ f x) (hg : Qu ℝ ∞ g (f x)) :
    fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
  have hfn := (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  have hgn := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  filter_upwards [hfn, hf.continuousAt.eventually hgn] with y hy hyg
  exact fderiv_comp y (hyg.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero)
theorem wGy
    (m : ℕ) {E F G : Type u}
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qf ℝ F] [FiniteDimensional ℝ F]
    [Qd G] [Qf ℝ G]
    {ι : Type*} {l : Filter ι} {fseq : ι → E → F} {f : E → F} {g : F → G}
    {K : Set E} {U : Set F} (hK : Qz K) (hU : IsOpen U)
    (hf : ∀ x ∈ K, Qu ℝ ∞ f x) (hg : Qv ℝ ∞ g U)
    (hfU : MapsTo f K U)
    (hfs : ∀ᶠ i in l, ∀ x ∈ K, Qu ℝ ∞ (fseq i) x)
    (nQ : ∀ j ≤ m, Qn (fun i => iteratedFDeriv ℝ j (fseq i))
      (iteratedFDeriv ℝ j f) l K) :
    Qn (fun i => iteratedFDeriv ℝ m (g ∘ fseq i))
      (iteratedFDeriv ℝ m (g ∘ f)) l K := by
  induction m generalizing F G with
  | zero =>
    have hzero := lLj (nQ 0 le_rfl)
    have hvalue := hg.continuousOn.iqA hU
      (hK.image_of_continuousOn (fun x hx => (hf x hx).continuousAt.continuousWithinAt)) hfU hzero
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E G).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn
        hvalue
  | succ m ih =>
    let J (h : E → F) (x : E) : F × (E →L[ℝ] F) := (h x, fderiv ℝ h x)
    let H (z : F × (E →L[ℝ] F)) : E →L[ℝ] G := (fderiv ℝ g z.1).comp z.2
    have hJ : ∀ x ∈ K, Qu ℝ ∞ (J f) x := fun x hx =>
      (hf x hx).prodMk ((hf x hx).fderiv_right (m := ∞) (by simp))
    have hJs : ∀ᶠ i in l, ∀ x ∈ K, Qu ℝ ∞ (J (fseq i)) x := by
      filter_upwards [hfs] with i hi
      exact fun x hx => (hi x hx).prodMk ((hi x hx).fderiv_right (m := ∞) (by simp))
    have hH : Qv ℝ ∞ H (U ×ˢ univ) := by
      intro z hz
      exact ((((hg.contDiffAt (hU.mem_nhds hz.1)).fderiv_right (m := ∞) (by simp)).comp
        z contDiffAt_fst).clm_comp contDiffAt_snd).contDiffWithinAt
    have lLk : ∀ j ≤ m, Qn (fun i => iteratedFDeriv ℝ j (J (fseq i)))
        (iteratedFDeriv ℝ j (J f)) l K := by
      intro j hj
      apply poT j hf
        (fun x hx => (hf x hx).fderiv_right (m := ∞) (by simp)) hfs
        (hfs.mono fun i hi x hx => (hi x hx).fderiv_right (m := ∞) (by simp))
        (nQ j (hj.trans (Nat.le_succ m)))
      exact lLl
        (nQ (j + 1) (Nat.add_le_add_right hj 1))
    have hconv := ih (F := F × (E →L[ℝ] F)) (G := E →L[ℝ] G)
      (hU.prod isOpen_univ) hJ hH (fun x hx => ⟨hfU hx, mem_univ _⟩) hJs lLk
    have hzero := lLj (nQ 0 (Nat.zero_le _))
    have aSS := hzero.lLm
      (hK.image_of_continuousOn (fun x hx => (hf x hx).continuousAt.continuousWithinAt)) hU hfU
    have wGz : Qn (fun i => iteratedFDeriv ℝ m (fderiv ℝ (g ∘ fseq i)))
        (iteratedFDeriv ℝ m (fderiv ℝ (g ∘ f))) l K := by
      apply (hconv.congr ?_).congr_right ?_
      · filter_upwards [hfs, aSS] with i hi him
        intro x hx
        exact ((poU (hi x hx)
          (hg.contDiffAt (hU.mem_nhds (him hx)))).iteratedFDeriv ℝ m).self_of_nhds.symm
      · intro x hx
        exact ((poU (hf x hx)
          (hg.contDiffAt (hU.mem_nhds (hfU hx)))).iteratedFDeriv ℝ m).self_of_nhds.symm
    exact wGx wGz
end
section
open Set Filter Metric
open scoped ContDiff Topology
section wGs
variable {E : Type*} [Qd E] [Qf ℝ E]
noncomputable def ebe (F : E → E) (z : E × E) : E × E :=
  (F z.1, fderiv ℝ F z.1 z.2)
theorem ContDiff.ebe {F : E → E} (hF : Qh ℝ ∞ F) :
    Qh ℝ ∞ (ebe F) :=
  (hF.comp contDiff_fst).prodMk
    (((hF.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd)
theorem lLi
    {P : Type*} [Qd P] [Qf ℝ P]
    {F : E → E} {γ : P × ℝ → E} {p : P} {t : ℝ}
    (hγ : Qu ℝ ∞ γ (p, t))
    (azn : ∀ᶠ q in 𝓝 p, Ql (fun s => γ (q, s)) (F (γ (q, t))) t)
    (hF : Qs ℝ F (γ (p, t))) (v : P) :
    Ql
      (fun s => (γ (p, s), fderiv ℝ (fun q => γ (q, s)) p v))
      (ebe F (γ (p, t), fderiv ℝ (fun q => γ (q, t)) p v)) t := by
  have hswap : Qu ℝ ∞ (fun z : ℝ × P => γ (z.2, z.1)) (t, p) :=
    hγ.comp (t, p) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hd := Poincare.Analysis.jju hswap azn v
  have oD : Qs ℝ (fun q => γ (q, t)) p :=
    (hγ.comp p (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hchain := fderiv_comp p hF oD
  change fderiv ℝ (fun q => F (γ (q, t))) p =
    (fderiv ℝ F (γ (p, t))).comp (fderiv ℝ (fun q => γ (q, t)) p) at hchain
  rw [hchain] at hd
  exact azn.self_of_nhds.prodMk hd
theorem wGt
    [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    {F : ι → E → E} {G : E → E} (hG : Qh ℝ 1 G)
    {K V : Set E} (hK : Qz K) (hV : Qz V)
    (hzero : Qn F G l K)
    (hone : Qn (fun i => fderiv ℝ (F i)) (fderiv ℝ G) l K) :
    Qn (fun i => ebe (F i))
      (ebe G) l (K ×ˢ V) := by
  let H (z : E × (E →L[ℝ] E) × E) : E × E := (z.1, z.2.1 z.2.2)
  have hH : Continuous H := by dsimp [H]; fun_prop
  have h0 := (hzero.comp Prod.fst).mono (fun _ hz => hz.1 : K ×ˢ V ⊆ Prod.fst ⁻¹' K)
  have h1 := (hone.comp Prod.fst).mono (fun _ hz => hz.1 : K ×ˢ V ⊆ Prod.fst ⁻¹' K)
  have hv : Qn (fun _ : ι => (Prod.snd : E × E → E)) Prod.snd l (K ×ˢ V) :=
    Metric.tendstoUniformlyOn_iff.mpr fun epsilon hepsilon =>
      Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hepsilon
  have hJ : Qk (fun z : E × E => (G z.1, fderiv ℝ G z.1, z.2)) :=
    (hG.continuous.comp continuous_fst).prodMk
      ((((hG.fderiv_right (m := 0) (by simp)).continuous).comp continuous_fst).prodMk
        continuous_snd)
  exact hH.continuousOn.iqA isOpen_univ
    ((hK.prod hV).image hJ) (fun _ _ => mem_univ _) (h0.eTA (h1.eTA hv))
end wGs
section wGu
variable {E P : Type*} [Qd E] [Qf ℝ E]
  [Qd P] [Qf ℝ P]
noncomputable def bXJ (γ : P × ℝ → E) (z : P × P) (t : ℝ) : E × E :=
  (γ (z.1, t), fderiv ℝ (fun p => γ (p, t)) z.1 z.2)
theorem ContDiffAt.bXJ {γ : P × ℝ → E} {p v : P} {t : ℝ}
    (hγ : Qu ℝ ∞ γ (p, t)) :
    Qu ℝ ∞ (fun z : (P × P) × ℝ => bXJ γ z.1 z.2) ((p, v), t) := by
  have harg : ContDiff ℝ ∞ (fun z : (P × P) × ℝ => (z.1.1, z.2)) := by fun_prop
  have hdir : ContDiff ℝ ∞ (fun z : (P × P) × ℝ => (z.1.2, (0 : ℝ))) := by fun_prop
  have oA : Qu ℝ ∞
      (fun z : (P × P) × ℝ =>
        (γ (z.1.1, z.2), fderiv ℝ γ (z.1.1, z.2) (z.1.2, 0))) ((p, v), t) :=
    (hγ.comp (f := fun z : (P × P) × ℝ => (z.1.1, z.2)) ((p, v), t)
      harg.contDiffAt).prodMk
      (((hγ.fderiv_right (m := ∞) (by simp)).comp
        (f := fun z : (P × P) × ℝ => (z.1.1, z.2)) ((p, v), t)
          harg.contDiffAt).clm_apply hdir.contDiffAt)
  have iJ : ∀ᶠ q in 𝓝 (p, t), Qs ℝ γ q :=
    ((hγ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)).mono
      (fun _ h => h.differentiableAt one_ne_zero)
  apply oA.congr_of_eventuallyEq
  filter_upwards [harg.continuous.continuousAt.eventually iJ] with z hz
  change Qs ℝ γ (z.1.1, z.2) at hz
  have hinc : Qr (fun q : P => (q, z.2))
      ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] ℝ)) z.1.1 := by
    exact (hasFDerivAt_id (𝕜 := ℝ) z.1.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1.1)
  have oD := hz.hasFDerivAt.comp z.1.1 hinc
  change (γ (z.1.1, z.2), fderiv ℝ (fun p => γ (p, z.2)) z.1.1 z.1.2) = _
  refine Prod.ext rfl ?_
  simpa only [bXJ, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply] using congrArg (fun D => D z.1.2) oD.fderiv
theorem wGv
    [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    {F : ι → E → E} {G : E → E} {γ : ι → P × ℝ → E} {η : P × ℝ → E}
    {U K V : Set P} {I : Set ℝ} {T : ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hT : 0 ≤ T) (hTI : Icc (0 : ℝ) T ⊆ I)
    (hK : Qz K) (hV : Qz V) (hKU : K ⊆ U)
    (hG : Qh ℝ ∞ G) (bxM : Qv ℝ ∞ η (U ×ˢ I))
    (aFm : ∀ᶠ i in l, Qv ℝ ∞ (γ i) (U ×ˢ I))
    (flm : ∀ᶠ i in l, ∀ p ∈ U, ∀ t ∈ I,
      Ql (fun s => γ i (p, s)) (F i (γ i (p, t))) t)
    (hF : ∀ᶠ i in l, ∀ p ∈ U, ∀ t ∈ I, Qs ℝ (F i) (γ i (p, t)))
    (jNW : ∀ p ∈ U, ∀ t ∈ I,
      Ql (fun s => η (p, s)) (G (η (p, t))) t)
    (hzero : ∀ R : ℝ, Qn F G l (closedBall 0 R))
    (hone : ∀ R : ℝ, Qn (fun i => fderiv ℝ (F i))
      (fderiv ℝ G) l (closedBall 0 R))
    (z5 : Qn (fun i z => bXJ (γ i) z 0)
      (fun z => bXJ η z 0) l (K ×ˢ V)) :
    Qn (fun i (z : (P × P) × ℝ) => bXJ (γ i) z.1 z.2)
      (fun z => bXJ η z.1 z.2) l ((K ×ˢ V) ×ˢ Icc (0 : ℝ) T) := by
  have oq : Qm (fun z : (P × P) × ℝ => bXJ η z.1 z.2)
      ((K ×ˢ V) ×ˢ Icc (0 : ℝ) T) := by
    intro z hz
    exact ((bxM.contDiffAt
      ((hU.prod hI).mem_nhds ⟨hKU hz.1.1, hTI hz.2⟩)).bXJ
        (v := z.1.2)).continuousAt.continuousWithinAt
  have lLg : ∀ z ∈ K ×ˢ V, ∀ t ∈ Icc (0 : ℝ) T,
      Ql (bXJ η z)
        (ebe G (bXJ η z t)) t := by
    intro z hz t ht
    exact lLi
      (bxM.contDiffAt ((hU.prod hI).mem_nhds ⟨hKU hz.1, hTI ht⟩))
      ((show ∀ᶠ p in 𝓝 z.1, p ∈ U from hU.mem_nhds (hKU hz.1)).mono
        (fun p hp => jNW p hp t (hTI ht)))
      (hG.differentiable (by simp) _) z.2
  have lLh : ∀ᶠ i in l, ∀ z ∈ K ×ˢ V, ∀ t ∈ Icc (0 : ℝ) T,
      Ql (bXJ (γ i) z)
        (ebe (F i) (bXJ (γ i) z t)) t := by
    filter_upwards [aFm, flm, hF] with i his hio hif
    intro z hz t ht
    exact lLi
      (his.contDiffAt ((hU.prod hI).mem_nhds ⟨hKU hz.1, hTI ht⟩))
      ((show ∀ᶠ p in 𝓝 z.1, p ∈ U from hU.mem_nhds (hKU hz.1)).mono
        (fun p hp => hio p hp t (hTI ht)))
      (hif z.1 (hKU hz.1) t (hTI ht)) z.2
  have aaL : ∀ R : ℝ,
      Qn (fun i => ebe (F i))
        (ebe G) l (closedBall (0 : E × E) R) := by
    intro R
    rw [show (0 : E × E) = (0, 0) from rfl, ← closedBall_prod_same]
    exact wGt (hG.of_le (by simp))
      (isCompact_closedBall _ _) (isCompact_closedBall _ _) (hzero R) (hone R)
  exact poR hT
    (hG.ebe.of_le (by simp)) (hK.prod hV) oq
    lLh lLg aaL z5
end wGu
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
variable {n : ℕ} {M N : Type*} [Nonempty M] [Qb M] [Qb N]
  [Qg (Qa ℝ (Fin n)) M]
  [Qg (Qa ℝ (Fin n)) N]
  [Qj (𝓡 n) ∞ M] [Qj (𝓡 n) ∞ N]
omit [Nonempty M] in
theorem wHD {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (hD : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [← bVy
    (hf.contMDiffAt (hU.mem_nhds hx)) (hD x hx)]
  exact image_mem_map (hU.mem_nhds hx)
theorem wHE {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qi (𝓡 n) (𝓡 n) ∞ f U) (hinj : InjOn f U)
    (hD : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Qi (𝓡 n) (𝓡 n) ∞ (Function.invFunOn f U) (f '' U) := by
  rintro _ ⟨x, hx, rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply cxZ (hf.contMDiffAt (hU.mem_nhds hx)) (hD x hx)
  filter_upwards [hU.mem_nhds hx] with z hz
  exact hinj.leftInvOn_invFunOn hz
noncomputable def eTJ
    (f : M → N) (U : Set M) (hU : IsOpen U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U) (hinj : InjOn f U)
    (hD : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞ where
  toFun := f
  invFun := Function.invFunOn f U
  source := U
  target := f '' U
  map_source' := fun _ hx => mem_image_of_mem f hx
  map_target' := fun _ hx => Function.invFunOn_mem hx
  left_inv' := hinj.leftInvOn_invFunOn
  right_inv' := fun _ hx => Function.invFunOn_eq hx
  open_source := hU
  open_target := wHD hU hf hD
  contMDiffOn_toFun := hf
  contMDiffOn_invFun := wHE hU hf hinj hD
end Poincare
end
section
set_option maxSynthPendingDepth 8
namespace PoincareMT.rH
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def wF4 (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b =>
        { toFun := fun c => (B a c) • B b - (B b c) • B a
          map_add' := by
            intro c d
            ext z
            simp only [map_add, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.add_apply, smul_eq_mul]
            ring
          map_smul' := by
            intro r c
            ext z
            simp only [map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := by
        intro b c
        ext d z
        simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
        ring
      map_smul' := by
        intro r b
        ext d z
        simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' := by
    intro a b
    ext c d z
    simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    ring
  map_smul' := by
    intro r a
    ext b c d
    simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
end PoincareMT.rH
end
section
namespace PoincareMT.rH
variable {E : Type*} [Qd E] [Ja ℝ E]
theorem jNV
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (u v : E) (acN : 0 < inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) :
    ∃ p q : E, inner ℝ p p = 1 ∧ inner ℝ q q = 1 ∧ inner ℝ p q = 0 ∧
      R p q p q = R u v u v /
        (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) := by
  have hu : u ≠ 0 := by
    intro hu
    simp only [hu, inner_zero_left, zero_mul, zero_pow (by decide : 2 ≠ 0),
      sub_zero, lt_self_iff_false] at acN
  have huu : 0 < inner ℝ u u := real_inner_self_pos.mpr hu
  let c := inner ℝ u v / inner ℝ u u
  let w := v - c • u
  have huw : inner ℝ u w = 0 := by
    dsimp [w, c]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ huu.ne', sub_self]
  have poO : inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2 =
      inner ℝ u u * inner ℝ w w := by
    dsimp [w]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    dsimp [c]
    rw [real_inner_comm v u]
    field_simp [huu.ne']
    ring
  have hww : 0 < inner ℝ w w :=
    (mul_pos_iff_of_pos_left huu).mp (poO ▸ acN)
  have hw : w ≠ 0 := real_inner_self_pos.mp hww
  let p := ‖u‖⁻¹ • u
  let q := ‖w‖⁻¹ • w
  have hp : ‖p‖ = 1 := norm_smul_inv_norm hu
  have hq : ‖q‖ = 1 := norm_smul_inv_norm hw
  have h94 (a b d : E) : R a a b d = 0 := by linarith only [fO a a b d]
  have h8q (a b d : E) : R a b d d = 0 := by linarith only [hlast a b d d]
  have adH : R u w u w = R u v u v := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, h94, h8q, mul_zero, sub_zero]
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, hp, one_pow]
  · rw [real_inner_self_eq_norm_sq, hq, one_pow]
  · simp only [p, q, real_inner_smul_left, real_inner_smul_right, huw, mul_zero]
  · simp only [p, q, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [adH, poO, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    field_simp
end PoincareMT.rH
end
section
open Set Filter
open scoped Topology ENNReal BigOperators
namespace ENNReal
theorem p69 (k : ℝ)
    {V loss : ℝ → ℝ≥0∞} {a b : ℝ} (S : Finset ℝ)
    (hab : a ≤ b) (hS : (S : Set ℝ) ⊆ Ioc a b)
    (l7 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      Disjoint (S : Set ℝ) (Ioc x y) →
        V y ≤ ENNReal.ofReal (Real.exp (k * (y - x))) * V x)
    (fpz : ∀ T ∈ S, ∃ L : ℝ≥0∞, Tendsto V (𝓝[<] T) (𝓝 L) ∧
      V T + loss T ≤ L) :
    ENNReal.ofReal (Real.exp (-(k * b))) * V b +
        ∑ T ∈ S, ENNReal.ofReal (Real.exp (-(k * T))) * loss T ≤
      ENNReal.ofReal (Real.exp (-(k * a))) * V a := by
  let w := fun t => ENNReal.ofReal (Real.exp (-(k * t))) * V t
  have bqz : w b + ∑ T ∈ S, ENNReal.ofReal (Real.exp (-(k * T))) * loss T ≤
      w a + ∑ _T ∈ S, (0 : ℝ≥0∞) := by
    apply p60 S hab hS
    · intro x hx y hy hxy hdis
      have h := mul_le_mul_right (l7 x hx y hy hxy hdis)
        (ENNReal.ofReal (Real.exp (-(k * y))))
      rw [← mul_assoc, ← ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at h
      have he : -(k * y) + k * (y - x) = -(k * x) := by ring
      rwa [he] at h
    · intro T hT
      obtain ⟨L, hL, bqZ⟩ := fpz T hT
      have aiL : Qk (fun t : ℝ => ENNReal.ofReal (Real.exp (-(k * t)))) :=
        continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
      refine ⟨ENNReal.ofReal (Real.exp (-(k * T))) * L, ?_, ?_⟩
      · exact ENNReal.Tendsto.mul
          ((aiL.tendsto T).mono_left nhdsWithin_le_nhds)
          (Or.inl (ne_of_gt (ofReal_pos.mpr (Real.exp_pos _))))
          hL (Or.inr ofReal_ne_top)
      · simpa only [w, mul_add, add_zero] using
          mul_le_mul_right bqZ (ENNReal.ofReal (Real.exp (-(k * T))))
  simpa only [Finset.sum_const_zero, add_zero] using bqz
end ENNReal
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M] [T3Space M]
set_option backward.isDefEq.respectTransparency false in
theorem foV (g : RiemannianMetric n M) (q : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Qt (Qa ℝ (Fin n))
        (Qc (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : Jf M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt (𝓡 n) q q) r ⊆ (extChartAt (𝓡 n) q).target ∧
      ∃ C : ℝ≥0, LipschitzOnWith C (extChartAt (𝓡 n) q).symm
        (Metric.ball (extChartAt (𝓡 n) q q) r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jf M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let (x : Qa ℝ (Fin n)) : Qd (Qc (𝓡 n) x) :=
    normedAddCommGroupTangentSpaceVectorSpace x
  let (x : Qa ℝ (Fin n)) : Qf ℝ (Qc (𝓡 n) x) :=
    normedSpaceTangentSpaceVectorSpace x
  obtain ⟨C, hC, hbound⟩ := eventually_norm_mfderivWithin_symm_extChartAt_lt (𝓡 n) q
  have aWT : ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) q q),
      ‖mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm y‖ < C := by
    simpa only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ, mfderivWithin_univ]
      using hbound
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (extChartAt_target_mem_nhds (I := 𝓡 n) q) aWT)
  have htarget : Metric.ball (extChartAt (𝓡 n) q q) r ⊆ (extChartAt (𝓡 n) q).target :=
    fun y hy ↦ (aQe hy).1
  refine ⟨r, hr, htarget, ⟨C, hC.le⟩, ?_⟩
  intro x hx y hy
  apply isl g (convex_ball _ _) Metric.isOpen_ball
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := 1) q).mono htarget) ?_ hx hy
  intro z hz v
  have aB7 : ‖mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z v‖ =
      g.cV ((extChartAt (𝓡 n) q).symm z)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z v) :=
    norm_eq_sqrt_real_inner _
  rw [← aB7]
  exact (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (aQe hz).2.le (norm_nonneg _))
end PoincareMT.ahq.Measure
end
section
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.ahq
theorem cl6 (u : ℝ)
    (c : Qe aZ (Qa ℝ (Fin 2)))
    (p : n6) (hG : ((ab6 u c p)⁻¹).PosSemidef)
    {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP u c p T := by
  simpa only [akP] using!
    Matrix.yJX hG T
theorem yKH (u : ℝ)
    (B : abl) (k : ℕ) (z : e8)
    (hG : ((ab6 u (chartAt (Qa ℝ (Fin 2)) z.1)
      ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2))⁻¹).PosSemidef) :
    akP u (chartAt (Qa ℝ (Fin 2)) z.1)
        ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2)
        (abt u (chartAt (Qa ℝ (Fin 2)) z.1)
          B 0 ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2)) ≤
      ah1 u B k z := by
  unfold ah1
  exact Finset.single_le_sum
    (f := fun j => akP u
      (chartAt (Qa ℝ (Fin 2)) z.1)
      ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2)
      (abt u (chartAt (Qa ℝ (Fin 2)) z.1)
        B j ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2)))
    (fun j _ => cl6 _ _ _ hG _)
    (Finset.mem_range.mpr (Nat.zero_lt_succ k))
end PoincareMT.ahq
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem cOn {f : Qa ℝ (Fin n) → M}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (hbij : ∀ z ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f z))
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    ∃ e : Qe (Qa ℝ (Fin n)) M,
      x ∈ e.source ∧ e.source ⊆ U ∧ EqOn e f e.source ∧
      Qi (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qi (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
  let d : Qe M (Qa ℝ (Fin n)) :=
    chartAt (Qa ℝ (Fin n)) (f x)
  let F := writtenInExtChartAt (𝓡 n) (𝓡 n) x f
  have hfx := hf.contMDiffAt (hU.mem_nhds hx)
  have hF : Qu ℝ ∞ F x := by
    simpa [F, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hfx).2
  have hderiv : mfderiv (𝓡 n) (𝓡 n) f x = fderiv ℝ F x := by
    rw [mfderiv, if_pos (hfx.mdifferentiableAt (by simp))]
    simp [F]
  have bnS : Function.Bijective (fderiv ℝ F x) := by
    rw [← hderiv]
    exact hbij x hx
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hdF : Qr F (A : Qa ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) x := (hF.differentiableAt (by simp)).hasFDerivAt
  let H := hF.toOpenPartialHomeomorph F hdF (by simp)
  have hJ4 : F = d ∘ f := by
    ext y
    simp [F, d, writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend]
  have hV : IsOpen (U ∩ f ⁻¹' d.source) :=
    hf.continuousOn.isOpen_inter_preimage hU d.open_source
  let e := (H.trans d.symm).restrOpen (U ∩ f ⁻¹' d.source) hV
  have hex : x ∈ e.source := by
    refine ⟨⟨hF.mem_toOpenPartialHomeomorph_source hdF (by simp), ?_⟩,
      hx, mem_chart_source _ _⟩
    change F x ∈ d.target
    rw [hJ4]
    exact d.map_source (mem_chart_source _ _)
  have b9E : e.source ⊆ U := fun y hy => hy.2.1
  have heq : EqOn e f e.source := by
    intro y hy
    change d.symm (F y) = f y
    rw [hJ4]
    exact d.left_inv hy.2.2
  refine ⟨e, hex, b9E, heq, ?_, ?_⟩
  · exact (hf.mono b9E).congr heq
  · intro y hy
    have hz := e.map_target hy
    have hleft : ∀ᶠ z in 𝓝 (e.symm y), e.symm (f z) = z := by
      filter_upwards [e.open_source.mem_nhds hz] with z hz
      rw [← heq hz]
      exact e.left_inv hz
    have hs := Poincare.cxZ
      (hf.contMDiffAt (hU.mem_nhds (b9E hz))) (hbij _ (b9E hz)) hleft
    rw [← heq hz, e.right_inv hy] at hs
    exact hs.contMDiffWithinAt
end PoincareMT
end
section
noncomputable section
open Set
open scoped Topology
namespace PoincareMT.RiemannianMetric
theorem tqS
    {m : ℕ} (hm : 0 < m) {κ b t : ℝ} (hκ : 0 ≤ κ)
    (ht : t ∈ Ioo 0 b) {ρ : ℝ → ℝ} (hρ : Qs ℝ ρ t)
    (aLe : 0 < ρ t)
    (mD : ∀ u ∈ Ioo 0 b, ∀ v ∈ Ioo 0 b, u ≤ v →
      (v ^ m * ρ v) * aI6 κ u ^ m ≤ (u ^ m * ρ u) * aI6 κ v ^ m) :
    (m : ℝ) / t + deriv ρ t / ρ t ≤
      (m : ℝ) * Real.cosh (Real.sqrt κ * t) / aI6 κ t := by
  let F : ℝ → ℝ := fun s => s ^ m * ρ s
  let G : ℝ → ℝ := fun s => aI6 κ s ^ m
  let A : ℝ := (m : ℝ) / t + deriv ρ t / ρ t
  let B : ℝ := (m : ℝ) * Real.cosh (Real.sqrt κ * t) / aI6 κ t
  have ht0 : t ≠ 0 := ht.1.ne'
  have aAO := d4P hκ ht.1
  have tqU : t ^ m = t ^ (m - 1) * t := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have tqV : aI6 κ t ^ m = aI6 κ t ^ (m - 1) * aI6 κ t := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hF : Ql F (A * F t) t := by
    convert! (hasDerivAt_pow m t).mul hρ.hasDerivAt using 1
    dsimp [A, F]
    field_simp [ht0, aLe.ne']
    rw [tqU]
    ring
  have hG : Ql G (B * G t) t := by
    convert! (kUd hκ t).pow m using 1
    dsimp [B, G]
    field_simp [aAO.ne']
    rw [tqV]
    ring
  have bbN : 0 < G t := pow_pos aAO _
  have bxp : 0 < F t := mul_pos (pow_pos ht.1 _) aLe
  have hq : Ql (fun s => F s / G s)
      ((F t / G t) * (A - B)) t := by
    convert! hF.div hG bbN.ne' using 1
    field_simp
  have hanti : AntitoneOn (fun s => F s / G s) (Ioo 0 b) := by
    intro u hu v hv huv
    exact (div_le_div_iff₀ (pow_pos (d4P hκ hv.1) _)
      (pow_pos (d4P hκ hu.1) _)).mpr (mD u hu v hv huv)
  have hd := hanti.derivWithin_nonpos (x := t)
  rw [derivWithin_of_isOpen isOpen_Ioo ht, hq.deriv] at hd
  exact sub_nonpos.mp ((mul_nonpos_iff_pos_imp_nonpos.mp hd).1 (div_pos bxp bbN))
theorem tqT {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t) :
    Real.cosh (Real.sqrt (k ^ 2) * t) / aI6 (k ^ 2) t ≤ 1 / t + k := by
  rw [Real.sqrt_sq hk]
  by_cases hk0 : k = 0
  · subst k
    simp
  have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
  have dMj : 0 < Real.sinh (k * t) := Real.sinh_pos_iff.mpr (mul_pos hkpos ht)
  have hexp : Real.exp (-(k * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hk ht.le)
  have hx := Real.self_le_sinh_iff.mpr (mul_nonneg hk ht.le)
  have haux : k * t * Real.cosh (k * t) ≤
      Real.sinh (k * t) + k * t * Real.sinh (k * t) := by
    have h := mul_le_mul_of_nonneg_left hexp (mul_nonneg hk ht.le)
    rw [← Real.cosh_sub_sinh] at h
    nlinarith
  rw [aI6, if_neg (pow_ne_zero 2 hk0), Real.sqrt_sq hk]
  apply (div_le_iff₀ (div_pos dMj hkpos)).mpr
  apply (mul_le_mul_iff_right₀ hkpos).mp
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    t * (k * Real.cosh (k * t)) = k * t * Real.cosh (k * t) := by ring
    _ ≤ Real.sinh (k * t) + k * t * Real.sinh (k * t) := haux
    _ = t * (k * ((1 / t + k) * (Real.sinh (k * t) / k))) := by
      field_simp
end PoincareMT.RiemannianMetric
end
end
section
open Set intervalIntegral MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Poincare.ODE.Jacobi
section InnerProduct
variable {F : Type*} [Qd F] [Ja ℝ F]
def a0m (R : ℝ → F →L[ℝ] F) (y v z w : ℝ → F) (t : ℝ) : ℝ :=
  ⟪v t, w t⟫ - ⟪R t (y t), z t⟫
def aXM (R : ℝ → F →L[ℝ] F) (a b : ℝ) (y v z w : ℝ → F) : ℝ :=
  ∫ t in a..b, a0m R y v z w t
theorem sEn (R : ℝ → F →L[ℝ] F) (a b : ℝ) (y v z w : ℝ → F) :
    aXM R a b y v z w = ∫ t in a..b, a0m R y v z w t := rfl
theorem g7u {R : ℝ → F →L[ℝ] F} {y v z w : ℝ → F} {s : Set ℝ}
    (hR : Qm R s) (hy : Qm y s) (hv : Qm v s)
    (hz : Qm z s) (hw : Qm w s) :
    Qm (a0m R y v z w) s :=
  (hv.inner hw).sub ((hR.clm_apply hy).inner hz)
theorem djS {R : ℝ → F →L[ℝ] F} {y v z w : ℝ → F} {a b : ℝ}
    (hR : Qm R (uIcc a b)) (hy : Qm y (uIcc a b))
    (hv : Qm v (uIcc a b)) (hz : Qm z (uIcc a b))
    (hw : Qm w (uIcc a b)) :
    Jh (a0m R y v z w) volume a b :=
  (g7u hR hy hv hz hw).intervalIntegrable
theorem aWV.jn6 {R : ℝ → F →L[ℝ] F} {a b : ℝ}
    {y v z w : ℝ → F}
    (hy : aWV R a b y v)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (w t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    Ql (fun s => (⟪v s, z s⟫ : ℝ)) (a0m R y v z w t) t := by
  have hmem : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hv : Ql v (-(R t) (y t)) t :=
    (hy.fFB t (Ioo_subset_Icc_self ht)).hasDerivAt hmem
  have hzt : Ql z (w t) t :=
    (hz t (Ioo_subset_Icc_self ht)).hasDerivAt hmem
  have h := hv.inner ℝ hzt
  have aJ9 : (⟪v t, w t⟫ : ℝ) + ⟪-(R t) (y t), z t⟫
      = a0m R y v z w t := by
    unfold a0m
    rw [inner_neg_left]
    ring
  rw [← aJ9]
  exact h
theorem aWV.d21 {R : ℝ → F →L[ℝ] F} {a b : ℝ}
    {y v z w : ℝ → F}
    (hab : a ≤ b) (hR : Qm R (Icc a b))
    (hy : aWV R a b y v)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (w t) (Icc a b) t)
    (hw : Qm w (Icc a b)) :
    aXM R a b y v z w = ⟪v b, z b⟫ - ⟪v a, z a⟫ := by
  have hzc : Qm z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have tw8 : uIcc a b = Icc a b := uIcc_of_le hab
  have hint : Jh (a0m R y v z w) volume a b := by
    refine djS ?_ ?_ ?_ ?_ ?_ <;> rw [tw8]
    exacts [hR, hy.continuousOn_fst, hy.continuousOn_snd, hzc, hw]
  have hcont : Qm (fun s => (⟪v s, z s⟫ : ℝ)) (Icc a b) :=
    hy.continuousOn_snd.inner hzc
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivWithinAt (fun s => (⟪v s, z s⟫ : ℝ))
        (a0m R y v z w t) (Ioi t) t :=
    fun t ht => (hy.jn6 hz ht).hasDerivWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont
    hderiv hint
theorem aWV.tw9 {R : ℝ → F →L[ℝ] F} {a b : ℝ}
    {y v : ℝ → F}
    (hab : a ≤ b) (hR : Qm R (Icc a b))
    (hy : aWV R a b y v) (hya : y a = 0) (hyb : y b = 0) :
    aXM R a b y v y v = 0 := by
  rw [hy.d21 hab hR hy.djT hy.continuousOn_snd, hya, hyb]
  simp
@[simp] theorem aeZ1 (R : ℝ → F →L[ℝ] F) (a : ℝ) (y v z w : ℝ → F) :
    aXM R a a y v z w = 0 := intervalIntegral.integral_same
theorem txa {R : ℝ → F →L[ℝ] F}
    (hR : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (y v z w : ℝ → F) (c : ℝ) (t : ℝ) :
    a0m R (y + c • z) (v + c • w) (y + c • z) (v + c • w) t
      = a0m R y v y v t + 2 * c * a0m R y v z w t
        + c ^ 2 * a0m R z w z w t := by
  have mD : (⟪R t (z t), y t⟫ : ℝ) = ⟪R t (y t), z t⟫ := by
    rw [hR t (z t) (y t), real_inner_comm (z t) (R t (y t))]
  simp only [a0m, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (w t) (v t), mD]
  ring
theorem glt {R : ℝ → F →L[ℝ] F} {a b : ℝ} {y v z w : ℝ → F}
    (hR : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hyy : Jh (a0m R y v y v) volume a b)
    (hyz : Jh (a0m R y v z w) volume a b)
    (hzz : Jh (a0m R z w z w) volume a b)
    (c : ℝ) :
    aXM R a b (y + c • z) (v + c • w) (y + c • z) (v + c • w)
      = aXM R a b y v y v + 2 * c * aXM R a b y v z w
        + c ^ 2 * aXM R a b z w z w := by
  unfold aXM
  rw [intervalIntegral.integral_congr
    (g := fun t => a0m R y v y v t
      + 2 * c * a0m R y v z w t
      + c ^ 2 * a0m R z w z w t)
    (fun t _ => txa hR y v z w c t)]
  rw [intervalIntegral.integral_add
      (hyy.add (hyz.const_mul (2 * c))) (hzz.const_mul (c ^ 2)),
    intervalIntegral.integral_add hyy (hyz.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
end InnerProduct
end Poincare.ODE.Jacobi
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PoincareMT.RiemannianMetric
theorem tuu (n : ℕ) {κ r : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    ENNReal.ofReal (akE n κ r) =
      ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (n * axf n) *
          ENNReal.ofReal (aI6 κ t ^ (n - 1)) := by
  have hf : IntegrableOn (fun t => aI6 κ t ^ (n - 1)) (Ioo (0 : ℝ) r) :=
    (d2D n κ 0 r).1.mono_set Ioo_subset_Ioc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)]
      (fun t => aI6 κ t ^ (n - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact pow_nonneg (d2E hκ ht.1.le) _
  rw [akE, ENNReal.ofReal_mul
    (mul_nonneg (Nat.cast_nonneg n) (cF1 n)),
    intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hf hnonneg]
  exact (lintegral_const_mul _
    (ENNReal.continuous_ofReal.comp ((fG7 κ).pow (n - 1))).measurable).symm
theorem tuv {Ω : Type*} [Qx Ω]
    (μ : Measure Ω) {n : ℕ} (hn : 1 ≤ n) {κ R : ℝ} (hκ : 0 ≤ κ)
    {F : Ω → ℝ → ℝ≥0∞}
    (hF : Measurable (fun p : Ω × ℝ => F p.1 p.2))
    (mD : ∀ θ, ∀ t ∈ Ioo (0 : ℝ) R, ∀ s ∈ Ioo (0 : ℝ) R,
      t ≤ s → F θ s * ENNReal.ofReal (aI6 κ t ^ (n - 1)) ≤
        F θ t * ENNReal.ofReal (aI6 κ s ^ (n - 1))) :
    AntitoneOn (fun r : ℝ =>
      (∫⁻ θ, (∫⁻ t in Ioo (0 : ℝ) r, F θ t) ∂μ) /
        ENNReal.ofReal (akE n κ r)) (Ioo (0 : ℝ) R) := by
  let c := ENNReal.ofReal (n * axf n)
  let G := fun t => c * ENNReal.ofReal (aI6 κ t ^ (n - 1))
  have hG : Measurable G := measurable_const.mul
    (ENNReal.continuous_ofReal.comp ((fG7 κ).pow (n - 1))).measurable
  have heq (r : ℝ) (hr : 0 ≤ r) :
      ENNReal.ofReal (akE n κ r) = ∫⁻ t in Ioo (0 : ℝ) r, G t :=
    tuu n hκ hr
  have oq : ∀ r ∈ Ioo (0 : ℝ) R,
      (∫⁻ t in Ioo (0 : ℝ) r, G t) ≠ 0 ∧
        (∫⁻ t in Ioo (0 : ℝ) r, G t) ≠ ⊤ := by
    intro r hr
    rw [← heq r hr.1.le]
    exact ⟨(ENNReal.ofReal_pos.mpr (bl1 hn hκ hr.1)).ne',
      ENNReal.ofReal_ne_top⟩
  have hm := tuw μ hF hG oq
    (fun θ t ht s hs hts => show F θ s * G t ≤ F θ t * G s from by
      simpa only [G, mul_left_comm] using
        mul_le_mul' (le_refl c) (mD θ t ht s hs hts))
  intro r hr s hs hrs
  dsimp only
  rw [heq r hr.1.le, heq s hs.1.le]
  exact hm hr hs hrs
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped BigOperators
namespace PoincareMT.RiemannianMetric
theorem tuK {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    (∑ i, S i i ^ 2) ≤ (S * S).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_le_sum
  intro i hi
  have hs : ∀ j, S i j * S j i = S i j ^ 2 := by
    intro j
    rw [hS.apply i j, pow_two]
  simp only [hs]
  exact Finset.single_le_sum (fun j hj => sq_nonneg (S i j)) (Finset.mem_univ i)
theorem tuL {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    S.trace ^ 2 ≤ (Fintype.card ι : ℝ) * (S * S).trace := by
  have hdiag : S.trace ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, S i i ^ 2 := by
    simpa only [Matrix.trace, Matrix.diag, Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => S i i))
  exact hdiag.trans (mul_le_mul_of_nonneg_left
    (tuK hS) (Nat.cast_nonneg _))
theorem tuM {ι : Type*} [Fintype ι]
    (hm : 0 < Fintype.card ι) {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    {h' ric κ : ℝ}
    (azn : h' = -(S * S).trace - ric)
    (awc : -(Fintype.card ι : ℝ) * κ ≤ ric) :
    h' + S.trace ^ 2 / (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * κ := by
  have hm' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hm
  have htrace : S.trace ^ 2 / (Fintype.card ι : ℝ) ≤ (S * S).trace := by
    apply (div_le_iff₀ hm').mpr
    simpa only [mul_comm] using tuL hS
  linarith
theorem tuN {ι : Type*} [Fintype ι]
    (hm : 0 < Fintype.card ι) {S S' K : Matrix ι ι ℝ} (hS : S.IsSymm)
    {κ : ℝ} (azn : S' = -(S * S) - K)
    (awc : -(Fintype.card ι : ℝ) * κ ≤ K.trace) :
    S'.trace + S.trace ^ 2 / (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * κ := by
  apply tuM hm hS (ric := K.trace) _ awc
  simp only [azn, Matrix.trace_sub, Matrix.trace_neg]
theorem tuO {m h h' y y'' κ : ℝ}
    (hm : 0 < m) (hy : 0 ≤ y)
    (tuP : h' + h ^ 2 / m ≤ m * κ)
    (hy'' : y'' = (h' / m + (h / m) ^ 2) * y) :
    y'' ≤ κ * y := by
  have hcoef : h' / m + (h / m) ^ 2 ≤ κ := by
    have heq : h' / m + (h / m) ^ 2 = (h' + h ^ 2 / m) / m := by
      field_simp
    rw [heq]
    exact (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using tuP)
  rw [hy'']
  exact mul_le_mul_of_nonneg_right hcoef hy
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
omit [Qj (𝓡 n) ∞ M] in
lemma bkb
    {E F : Type*} [Qd E] [Qf ℝ E]
    [Qd F] [Qf ℝ F] [FiniteDimensional ℝ E]
    {f : M → E →L[ℝ] F} {x : M}
    (hf : ∀ v, Qp (𝓡 n) 𝓘(ℝ, F) ∞ (fun y => f y v) x) :
    Qp (𝓡 n) 𝓘(ℝ, E →L[ℝ] F) ∞ f x := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_space.mpr fun i => hf _)
namespace RiemannianMetric
variable {g : RiemannianMetric n M}
lemma akx (g : RiemannianMetric n M) (x : M) :
    (g.inner x).IsInvertible := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  have heq : g.inner x = (InnerProductSpace.toDual ℝ (Qc (𝓡 n) x)).toContinuousLinearMap := by
    ext v w
    rfl
  rw [heq]
  exact ContinuousLinearMap.isInvertible_equiv
    (f := (InnerProductSpace.toDual ℝ (Qc (𝓡 n) x)).toContinuousLinearEquiv)
lemma fDJ (g : RiemannianMetric n M)
    {Z : (x : M) → Qc (𝓡 n) x} {x : M}
    (hZ : Qp (𝓡 n) ((𝓡 n).prod
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] ℝ) y
        (g.inner y (Z y))) x) :
    Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x := by
  let E := Qa ℝ (Fin n)
  let V := Qc (𝓡 n) (M := M)
  let e := trivializationAt E V x
  let e' := trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x
  let G (y : M) := ContinuousLinearMap.inCoordinates E V (E →L[ℝ] ℝ)
    (fun y => V y →L[ℝ] ℝ) x y x y (g.inner y)
  have hG : Qp (𝓡 n) 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ)) ∞ G x :=
    (contMDiffAt_hom_bundle _).mp (g.contMDiff x) |>.2
  have apS (y : M) (hy : y ∈ e.baseSet) (hy' : y ∈ e'.baseSet) :
      (G y).IsInvertible := by
    dsimp only [G]
    rw [ContinuousLinearMap.inCoordinates_eq hy hy']
    exact ContinuousLinearMap.isInvertible_equiv.comp
      ((g.akx y).comp ContinuousLinearMap.isInvertible_equiv)
  have hi := (apS x (FiberBundle.mem_baseSet_trivializationAt E V x)
    (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x)).contDiffAt_map_inverse (n := ∞)
  have hinv := hi.contMDiffAt.comp x hG
  have jU := (contMDiffAt_totalSpace.mp hZ).2
  have akj := hinv.clm_apply jU
  rw [contMDiffAt_section]
  apply akj.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E V x),
    e'.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x)] with y hy hy'
  change (e ⟨y, Z y⟩).2 = (G y).inverse ((e' ⟨y, g.inner y (Z y)⟩).2)
  symm
  apply (apS y hy hy').inverse_apply_eq.mpr
  symm
  dsimp only [G]
  rw [ContinuousLinearMap.inCoordinates_eq hy hy']
  change (e'.continuousLinearEquivAt ℝ y hy')
    (g.inner y ((e.continuousLinearEquivAt ℝ y hy).symm
      ((e.continuousLinearEquivAt ℝ y hy) (Z y)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl
end RiemannianMetric
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem nZa
    {f : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible) :
    IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ f U := by
  intro x
  let d := chartAt (Qa ℝ (Fin n)) (f x)
  let F : Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun z => extChartAt (𝓡 n) (f x) (f z)
  have hfx := hf.contMDiffAt (hU.mem_nhds x.property)
  have hF : Qu ℝ ∞ F (x : Qa ℝ (Fin n)) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (mem_chart_source _ _)).comp (x : Qa ℝ (Fin n)) hfx)
  have hd := mfderiv_comp (x : Qa ℝ (Fin n))
    (mdifferentiableAt_extChartAt (mem_chart_source _ _)) (hfx.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hFi : (fderiv ℝ F (x : Qa ℝ (Fin n))).IsInvertible := by
    change (fderiv ℝ ((extChartAt (𝓡 n) (f x)) ∘ f) x).IsInvertible
    rw [hd]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (f x))).comp
      (hinv x x.property)
  obtain ⟨A, hA⟩ := hFi
  have hdF : Qr F A.toContinuousLinearMap (x : Qa ℝ (Fin n)) := by
    rw [hA]
    exact (hF.differentiableAt (by simp)).hasFDerivAt
  let Q := hF.toOpenPartialHomeomorph F hdF (by simp)
  let H := (Q.trans d.symm).restr (U ∩ f ⁻¹' d.source)
  have hxH : (x : Qa ℝ (Fin n)) ∈ H.source := by
    rw [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨hF.mem_toOpenPartialHomeomorph_source hdF (by simp), ?_⟩, ?_⟩
    · change d (f x) ∈ d.target
      exact d.map_source (mem_chart_source _ _)
    · apply mem_interior_iff_mem_nhds.mpr
      exact inter_mem (hU.mem_nhds x.property)
        (hfx.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds (mem_chart_source _ _)))
  have hsub : H.source ⊆ U := by
    intro z hz
    exact (interior_subset hz.2).1
  have heq : EqOn f H H.source := by
    intro z hz
    have hsrc : f z ∈ d.source := (interior_subset hz.2).2
    change f z = d.symm (d (f z))
    exact (d.left_inv hsrc).symm
  have hH : Qi (𝓡 n) (𝓡 n) ∞ H H.source :=
    (hf.mono hsub).congr heq.symm
  have hHi : Qi (𝓡 n) (𝓡 n) ∞ H.symm H.target := by
    intro y hy
    have hz := H.symm.map_source hy
    have hfy : f (H.symm y) = y := (heq hz).trans (H.right_inv hy)
    have hleft : ∀ᶠ z in 𝓝 (H.symm y), H.symm (f z) = z := by
      filter_upwards [H.open_source.mem_nhds hz] with z hzs
      rw [heq hzs]
      exact H.left_inv hzs
    have hs := Poincare.cxZ
      (hf.contMDiffAt (hU.mem_nhds (hsub hz))) (hinv _ (hsub hz)).bijective hleft
    rw [hfy] at hs
    exact hs.contMDiffWithinAt
  let Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞ := {
    toPartialEquiv := H.toPartialEquiv
    open_source := H.open_source
    open_target := H.open_target
    contMDiffOn_toFun := hH
    contMDiffOn_invFun := hHi }
  exact ⟨Φ, hxH, heq⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qg (Qa ℝ (Fin n)) M]
  [Qg (Qa ℝ (Fin n)) N]
  [Qj (𝓡 n) ∞ M] [Qj (𝓡 n) ∞ N]
theorem aXJ (g : RiemannianMetric n M)
    (h : RiemannianMetric n N) {f : M → N} (x : M)
    (d7 : ∀ v w : Qc (𝓡 n) x,
      h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
        (mfderiv (𝓡 n) (𝓡 n) f x w) = g.inner x v w) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) := by
  let L := mfderiv (𝓡 n) (𝓡 n) f x
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    by_contra hne
    have hpos := g.pos x v hne
    have heq := d7 v v
    change h.inner (f x) (L v) (L v) = g.inner x v v at heq
    rw [hv] at heq
    simp at heq
    exact (ne_of_gt hpos) heq.symm
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qc (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  have hfin : Module.finrank ℝ (Qc (𝓡 n) x) =
      Module.finrank ℝ (Qc (𝓡 n) (f x)) := by
    unfold TangentSpace
    rfl
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi⟩
theorem sXX (g : RiemannianMetric n M)
    (h : RiemannianMetric n N) {f : M → N}
    (hf : Qo (𝓡 n) (𝓡 n) ∞ f) (hinj : Function.Injective f)
    (d7 : ∀ x (v w : Qc (𝓡 n) x),
      h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
        (mfderiv (𝓡 n) (𝓡 n) f x w) = g.inner x v w) :
    IsOpenEmbedding f := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuous hinj
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [← Poincare.bVy (hf x)
    (g.aXJ h x (d7 x))]
  exact image_mem_map (hU.mem_nhds hx)
theorem fE3 [Nonempty M] (g : RiemannianMetric n M)
    (h : RiemannianMetric n N) {f : M → N}
    (hf : Qo (𝓡 n) (𝓡 n) ∞ f) (hinj : Function.Injective f)
    (d7 : ∀ x (v w : Qc (𝓡 n) x),
      h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
        (mfderiv (𝓡 n) (𝓡 n) f x w) = g.inner x v w) :
    Qi (𝓡 n) (𝓡 n) ∞ (Function.invFun f) (range f) := by
  rintro _ ⟨x, rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  exact Poincare.cxZ (hf x)
    (g.aXJ h x (d7 x))
    (Eventually.of_forall (Function.leftInverse_invFun hinj))
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
namespace RiemannianMetric
noncomputable def orthonormalBasis (g : RiemannianMetric n M) (x : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    OrthonormalBasis (Fin (Module.finrank ℝ (Qc (𝓡 n) x)))
      ℝ (Qc (𝓡 n) x) :=
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  stdOrthonormalBasis ℝ (Qc (𝓡 n) x)
end RiemannianMetric
namespace aO
variable {g : RiemannianMetric n M}
noncomputable def abO (D : aO g)
    (X Y Z : (x : M) → Qc (𝓡 n) x) (x : M) :
    Qc (𝓡 n) x :=
  D.connection (fun y ↦ D.connection Z y (Y y)) x (X x) -
    D.connection (fun y ↦ D.connection Z y (X y)) x (Y x) -
    D.connection Z x (VectorField.mlieBracket (𝓡 n) X Y x)
noncomputable def curvature (D : aO g) (x : M)
    (u v w : Qc (𝓡 n) x) : Qc (𝓡 n) x :=
  D.abO
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    (FiberBundle.extend (Qa ℝ (Fin n)) v)
    (FiberBundle.extend (Qa ℝ (Fin n)) w) x
noncomputable def jW (D : aO g) (x : M)
    (u v w z : Qc (𝓡 n) x) : ℝ :=
  g.inner x (D.curvature x u v z) w
noncomputable def e4 (D : aO g) (x : M)
    (u v : Qc (𝓡 n) x) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ i, D.jW x u (b i) v (b i)
noncomputable def aF (D : aO g) (x : M) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ i, D.e4 x (b i) (b i)
noncomputable def oH (D : aO g) (x : M)
    (u v : Qc (𝓡 n) x) : ℝ :=
  D.jW x u v u v /
    (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2)
noncomputable def iQ (D : aO g) (x : M) : ℝ :=
  let b := g.orthonormalBasis x
  Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l,
    (D.jW x (b i) (b j) (b k) (b l)) ^ 2)
end aO
end PoincareMT
end
section
open Set MeasureTheory Manifold
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace Poincare
variable {E : Type*} [Qd E] [Qf ℝ E]
  {F : Type*} [Qd F] [Qf ℝ F]
  {H : Type*} [Qb H] {I : Qy ℝ F H}
  {M : Type*} [Qb M] [Qg H M]
  [Bundle.RiemannianBundle (Qc I : M → Type _)]
set_option backward.isDefEq.respectTransparency false in
theorem dNp
    {f : E → M} {s : Set E} (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, Qp (𝓘(ℝ, E)) I 1 f z)
    {K : ℝ≥0} (hK : ∀ z ∈ s, ‖mfderiv (𝓘(ℝ, E)) I f z‖ₑ ≤ K)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    riemannianEDist I (f x) (f y) ≤ (K : ℝ≥0∞) * EDist.edist x y := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) x y
  let γ := f ∘ η
  have hη : Icc 0 1 ⊆ η ⁻¹' s := by
    simpa only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η] using hs.segment_subset hx hy
  have bxM : Qo (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 η := by
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have aFm : Qi (𝓘(ℝ, ℝ)) I 1 γ (Icc 0 1) := by
    have hF7 : Qi (𝓘(ℝ, E)) I 1 f s :=
      fun z hz ↦ (hf z hz).contMDiffWithinAt
    exact hF7.comp bxM.contMDiffOn hη
  have hdist : riemannianEDist I (f x) (f y) ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength aFm _ _ zero_le_one <;>
      simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply hdist.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  let := normedAddCommGroupTangentSpaceVectorSpace (η t)
  let := normedSpaceTangentSpaceVectorSpace (η t)
  have hchain : mfderivWithin (𝓘(ℝ, ℝ)) I γ (Icc 0 1) t =
      (mfderiv (𝓘(ℝ, E)) I f (η t)) ∘L
        (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) η (Icc 0 1) t) := by
    exact mfderiv_comp_mfderivWithin t
      ((hf _ (hη ht)).mdifferentiableAt one_ne_zero)
      (bxM.mdifferentiable one_ne_zero t).mdifferentiableWithinAt
      (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one t ht)
  have hF8 : mfderivWithin (𝓘(ℝ, ℝ)) I γ (Icc 0 1) t 1 =
      (mfderiv (𝓘(ℝ, E)) I f (η t))
        (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) η (Icc 0 1) t 1) := congr($hchain 1)
  rw [hF8]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact hK _ (hη ht)
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl
end Poincare
end
section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
theorem dxK (g : RiemannianMetric n M)
    {f : M → ℝ} (hf : Qo (𝓡 n) (𝓘(ℝ, ℝ)) 1 f)
    {K : ℝ≥0} (hK : 0 < K)
    (oR : ∀ x v, |mvfderiv (𝓡 n) f x v| ≤ K * g.cV x v)
    (x y : M) : EDist.edist (f x) (f y) ≤ (K : ℝ≥0∞) * g.edist x y := by
  let : RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change EDist.edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDist (𝓡 n) x y
  simp only [riemannianEDist, ENNReal.mul_iInf_of_ne
    (by exact_mod_cast hK.ne' : (K : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top, le_iInf_iff]
  intro γ hγ
  let η : Path (f x) (f y) := γ.map hf.continuous
  have hη : Qo (𝓡∂ 1) (𝓘(ℝ, ℝ)) 1 η := hf.comp hγ
  have hdist : EDist.edist (f x) (f y) ≤ ∫⁻ t, ‖mfderiv (𝓡∂ 1) (𝓘(ℝ, ℝ)) η t 1‖ₑ := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), riemannianEDist]
    exact biInf_le _ hη
  apply hdist.trans
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  have hchain : mvfderiv (𝓡∂ 1) η t 1 =
      mvfderiv (𝓡 n) f (γ t) (mfderiv (𝓡∂ 1) (𝓡 n) γ t 1) := by
    change mvfderiv (𝓡∂ 1) (f ∘ γ) t 1 = _
    rw [mvfderiv_comp t (hf.mdifferentiable one_ne_zero (γ t))
      (hγ.mdifferentiable one_ne_zero t)]
    rfl
  have hnorm (z : M) (v : Qc (𝓡 n) z) : ‖v‖ = g.cV z v := rfl
  have h := oR (γ t) (mfderiv (𝓡∂ 1) (𝓡 n) γ t 1)
  rw [← hnorm, ← hchain] at h
  have he := ENNReal.ofReal_le_ofReal h
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs,
    ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] at he
  rw [← ofReal_norm, ← ofReal_norm, norm_tangentSpace_vectorSpace]
  exact he
theorem dyE [T3Space M] [Jk M]
    (g : RiemannianMetric n M) {f : M → ℝ}
    (hf : Qo (𝓡 n) (𝓘(ℝ, ℝ)) 1 f) {K : ℝ≥0} (hK : 0 < K)
    (oR : ∀ x v, |mvfderiv (𝓡 n) f x v| ≤ K * g.cV x v)
    (x y : M) : |f x - f y| ≤ K * (g.edist x y).toReal := by
  have he := g.dxK hf hK oR x y
  have ht : (K : ℝ≥0∞) * g.edist x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (g.edist_ne_top x y)
  simpa [ENNReal.toReal_mul, edist_dist, Real.dist_eq] using
    ENNReal.toReal_mono ht he
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
private theorem tkM
    (n : ℕ) {A B c A0 d t Vx Vy : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hA0 : 0 < A0)
    (hd : 0 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1) (hx : 0 < Vx) (hy : 0 < Vy)
    (hvol : Vx ≤ A * ((d + Real.sqrt t) / Real.sqrt t) ^ n *
      Real.exp (B * (d + Real.sqrt t)) * Vy) :
    A0 / (Real.sqrt Vx * Real.sqrt Vy) * Real.exp (-d ^ 2 / (c * t)) ≤
      (A0 * A * Real.exp (B + c * ((n : ℝ) + B) ^ 2 / 2)) / Vx *
        Real.exp (-d ^ 2 / ((2 * c) * t)) := by
  let r := Real.sqrt t
  let s := d / r
  let α := (n : ℝ) + B
  let Q := A * Real.exp (B + α * s)
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht.le
  have hs : 0 ≤ s := div_nonneg hd hr.le
  have hα : 0 ≤ α := add_nonneg (Nat.cast_nonneg _) hB
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_exp_iff.mpr (add_nonneg hB (mul_nonneg hα hs)))
  have hratio : (d + r) / r = 1 + s := by
    dsimp [s]
    rw [add_div, div_self hr.ne']
    ring
  have hd_le : d ≤ s := by
    calc
      d = s * r := (div_mul_cancel₀ d hr.ne').symm
      _ ≤ s := mul_le_of_le_one_right hs hr1
  have hpow : (1 + s) ^ n ≤ Real.exp ((n : ℝ) * s) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp s) n
  have xg : A * ((d + r) / r) ^ n * Real.exp (B * (d + r)) ≤ Q := by
    rw [hratio]
    calc
      A * (1 + s) ^ n * Real.exp (B * (d + r)) ≤
          A * Real.exp ((n : ℝ) * s) * Real.exp (B * (s + 1)) := by
        gcongr
      _ = Q := by
        dsimp [Q, α]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hv : Vx ≤ Q * Vy := hvol.trans (mul_le_mul_of_nonneg_right xg hy.le)
  have yT : Real.sqrt Vx ≤ Q * Real.sqrt Vy := by
    apply (Real.sqrt_le_left (mul_nonneg (zero_le_one.trans hQ) (Real.sqrt_nonneg _))).mpr
    rw [mul_pow, Real.sq_sqrt hy.le]
    exact hv.trans (mul_le_mul_of_nonneg_right (by nlinarith : Q ≤ Q ^ 2) hy.le)
  have hden : A0 / (Real.sqrt Vx * Real.sqrt Vy) ≤ A0 * Q / Vx := by
    apply (div_le_div_iff₀
      (mul_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy)) hx).mpr
    have h := mul_le_mul_of_nonneg_left yT (Real.sqrt_nonneg Vx)
    have hsq : Real.sqrt Vx * Real.sqrt Vx = Vx := by
      simpa only [pow_two] using Real.sq_sqrt hx.le
    rw [hsq] at h
    nlinarith
  have jg : d ^ 2 / (c * t) = s ^ 2 / c := by
    dsimp [s]
    rw [div_pow, hr2]
    field_simp
  have jmR : d ^ 2 / ((2 * c) * t) = s ^ 2 / (2 * c) := by
    dsimp [s]
    rw [div_pow, hr2]
    field_simp
  have hcomplete : α * s - s ^ 2 / c ≤ c * α ^ 2 / 2 - s ^ 2 / (2 * c) := by
    have hsq : α * s - c * α ^ 2 / 2 ≤ s ^ 2 / (2 * c) :=
      (le_div_iff₀ (mul_pos (by norm_num) hc)).mpr (by
        nlinarith [sq_nonneg (s - c * α)])
    have heq : s ^ 2 / c = 2 * (s ^ 2 / (2 * c)) := by ring
    linarith
  calc
    A0 / (Real.sqrt Vx * Real.sqrt Vy) * Real.exp (-d ^ 2 / (c * t)) ≤
        A0 * Q / Vx * Real.exp (-d ^ 2 / (c * t)) :=
      mul_le_mul_of_nonneg_right hden (Real.exp_pos _).le
    _ = (A0 * A / Vx) * Real.exp (B + α * s - s ^ 2 / c) := by
      rw [neg_div, jg]
      dsimp [Q]
      rw [show A0 * (A * Real.exp (B + α * s)) / Vx =
        (A0 * A / Vx) * Real.exp (B + α * s) by ring, mul_assoc, ← Real.exp_add]
      rfl
    _ ≤ (A0 * A / Vx) * Real.exp (B + c * α ^ 2 / 2 - s ^ 2 / (2 * c)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (div_nonneg (mul_nonneg hA0.le (zero_le_one.trans hA)) hx.le)
      linarith only [hcomplete]
    _ = (A0 * A * Real.exp (B + c * ((n : ℝ) + B) ^ 2 / 2)) / Vx *
        Real.exp (-d ^ 2 / ((2 * c) * t)) := by
      rw [neg_div, jmR, Real.exp_sub]
      dsimp [α]
      rw [Real.exp_neg]
      ring
theorem tkI
    (n : ℕ) (A B c A0 : ℝ)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hA0 : 0 < A0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [Qx M] [Ji M]
        [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
        [Jk M] (g : RiemannianMetric n M),
        (∀ x : M, ∀ r > 0, 0 < g.e6 (g.ball x r) ∧
          g.e6 (g.ball x r) < ⊤) →
        (∀ x : M, ∀ r R : ℝ, 0 < r → r ≤ R →
          g.e6.real (g.ball x R) ≤ A * (R / r) ^ n * Real.exp (B * R) *
            g.e6.real (g.ball x r)) →
        ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ (x y : M) (h : ℝ),
          h ≤ A0 / (Real.sqrt (g.e6.real (g.ball x (Real.sqrt t))) *
            Real.sqrt (g.e6.real (g.ball y (Real.sqrt t)))) *
              Real.exp (-(g.edist x y).toReal ^ 2 / (c * t)) →
          h ≤ C / g.e6.real (g.ball x (Real.sqrt t)) *
            Real.exp (-(g.edist x y).toReal ^ 2 / ((2 * c) * t)) := by
  refine ⟨A0 * A * Real.exp (B + c * ((n : ℝ) + B) ^ 2 / 2),
    mul_pos (mul_pos hA0 (zero_lt_one.trans_le hA)) (Real.exp_pos _), ?_⟩
  intro M _ _ _ _ _ _ _ g ahJ hgrowth t ht ht1 x y h afr
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jf M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun x y => g.edist_ne_top x y)
  have hdist (p q : M) : dist p q = (g.edist p q).toReal := rfl
  have hball (p : M) (r : ℝ) : Metric.ball p r = g.ball p r := by
    ext q
    change dist q p < r ↔ EDist.edist p q < ENNReal.ofReal r
    rw [dist_comm, edist_lt_ofReal]
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hR : 0 < dist x y + r := add_pos_of_nonneg_of_pos dist_nonneg hr
  have hsub : g.ball x r ⊆ g.ball y (dist x y + r) := by
    rw [← hball, ← hball]
    intro z hz
    have hz' : dist z x < r := hz
    exact (dist_triangle z x y).trans_lt (by linarith)
  have hvol : g.e6.real (g.ball x r) ≤
      A * ((dist x y + r) / r) ^ n * Real.exp (B * (dist x y + r)) *
        g.e6.real (g.ball y r) :=
    (measureReal_mono hsub (ahJ y _ hR).2.ne).trans
      (hgrowth y r (dist x y + r) hr (by have := dist_nonneg (x := x) (y := y); linarith))
  apply afr.trans
  apply tkM n hA hB hc hA0 ENNReal.toReal_nonneg ht ht1
    (ENNReal.toReal_pos (ahJ x r hr).1.ne' (ahJ x r hr).2.ne)
    (ENNReal.toReal_pos (ahJ y r hr).1.ne' (ahJ y r hr).2.ne)
  simpa only [hdist, r, Measure.real] using hvol
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Topology
namespace Poincare.acI
private lemma tlf {N C k T s Y : ℝ}
    (hN : 0 < N) (hC : 0 ≤ C) (hk : 0 ≤ k) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hY : 4 * N * (1 + (C + k) * T) < Y) :
    (1 + C * s) * Y - Y ^ 2 / (2 * N) + 2 * N * k ^ 2 * s ^ 2 ≤ 0 := by
  have hT := hs.trans hsT
  have hY0 : 0 < Y := lt_of_le_of_lt (by positivity) hY
  have hc : C * s ≤ C * T := mul_le_mul_of_nonneg_left hsT hC
  have hk' : k * s ≤ k * T := mul_le_mul_of_nonneg_left hsT hk
  have hYs : 4 * N * (1 + C * s + k * s) < Y := by nlinarith
  have hYs' := mul_le_mul_of_nonneg_right hYs.le hY0.le
  have hYk : 4 * N * k * s ≤ Y := by nlinarith [mul_nonneg hC hs]
  have hYk' := mul_le_mul_of_nonneg_right hYk (mul_nonneg hk hs)
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * N by positivity)).mp
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hk hs) hY0.le]
theorem tlh
    {X : Type*} [Qb X] {q qt : X → ℝ → ℝ} {η : X → ℝ}
    {N C k a b : ℝ} (hN : 0 < N) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hab : a ≤ b) (hηc : Jl η) (hη : ∀ x, η x ∈ Icc 0 1)
    (hcont : Qm (fun p : X × ℝ => η p.1 * q p.1 p.2) (univ ×ˢ Icc a b))
    (hderiv : ∀ x t, t ∈ Ioc a b → Ql (q x) (qt x t) t)
    (hmax : ∀ x t, t ∈ Ioc a b → 0 < η x * q x t →
      (∀ y, η y * q y t ≤ η x * q x t) →
      η x ^ 2 * qt x t ≤ C * (η x * q x t) -
        (η x * q x t) ^ 2 / (2 * N) + 2 * N * k ^ 2) :
    ∀ x t, t ∈ Icc a b →
      (t - a) * η x * q x t ≤ 4 * N * (1 + (C + k) * (b - a)) := by
  let L := 4 * N * (1 + (C + k) * (b - a))
  have hL : 0 < L := by dsimp [L]; positivity
  let F := fun x t => (t - a) * (η x * q x t) - L
  let F' := fun x t => η x * q x t + (t - a) * η x * qt x t
  have hF : Qm (Function.uncurry F) (univ ×ˢ Icc a b) :=
    ((continuous_snd.sub continuous_const).continuousOn.mul hcont).sub continuousOn_const
  have hd (x : X) (t : ℝ) (ht : t ∈ Ioc a b) :
      HasDerivWithinAt (F x) (F' x t) (Icc a b) t := by
    have h := (((hasDerivAt_id t).sub_const a).mul
      ((hderiv x t ht).const_mul (η x))).sub_const L
    simpa [F, F', Pi.mul_def, mul_assoc] using h.hasDerivWithinAt (s := Icc a b)
  have hbound := jmQ
    hηc hF hd (c := 0) (fun x t ht hpos hsp => ?_)
    (fun x => by dsimp [F]; simpa using hL.le)
    (fun x hx t _ => by simp [F, image_eq_zero_of_notMem_tsupport hx, hL.le])
  · intro x t ht
    have h := hbound x t ht
    dsimp [F] at h
    dsimp [L] at h ⊢
    nlinarith
  · have hs : 0 < t - a := sub_pos.mpr ht.1
    have hQ : 0 < η x * q x t := by dsimp [F] at hpos; nlinarith
    have eKh : 0 < η x := lt_of_le_of_ne (hη x).1 (by
      intro he; rw [← he, zero_mul] at hQ; exact (lt_irrefl 0) hQ)
    have hm := hmax x t ht hQ (fun y => by
      have h := hsp y
      dsimp [F] at h
      nlinarith)
    have eox := mul_le_mul_of_nonneg_left hm (sq_nonneg (t - a))
    have hηY : η x * ((t - a) * (η x * q x t)) ≤ (t - a) * (η x * q x t) :=
      mul_le_of_le_one_left (mul_nonneg hs.le hQ.le) (hη x).2
    have afR := tlf hN hC hk hs.le
      (show t - a ≤ b - a by linarith [ht.2])
      (show 4 * N * (1 + (C + k) * (b - a)) < (t - a) * (η x * q x t) by
        exact sub_pos.mp hpos)
    have hid : ((t - a) * (η x * q x t)) ^ 2 / (2 * N) =
        (t - a) ^ 2 * ((η x * q x t) ^ 2 / (2 * N)) := by ring
    rw [hid] at afR
    change F' x t ≤ 0 * F x t
    dsimp [F', F]
    have aiL : 0 < (t - a) * η x := mul_pos hs eKh
    nlinarith
theorem tk6
    {X : Type*} [Qb X] {q qt : X → ℝ → ℝ} {η : X → ℝ}
    {N C k : ℝ} (hN : 0 < N) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hηc : Jl η) (hη : ∀ x, η x ∈ Icc 0 1)
    (hcont : Qm (fun p : X × ℝ => η p.1 * q p.1 p.2) (univ ×ˢ Ioi 0))
    (hderiv : ∀ x t, 0 < t → Ql (q x) (qt x t) t)
    (hmax : ∀ x t, 0 < t → 0 < η x * q x t →
      (∀ y, η y * q y t ≤ η x * q x t) →
      η x ^ 2 * qt x t ≤ C * (η x * q x t) -
        (η x * q x t) ^ 2 / (2 * N) + 2 * N * k ^ 2) :
    ∀ x t, 0 < t → t * η x * q x t ≤ 4 * N * (1 + (C + k) * t) := by
  intro x t ht
  have hev : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (t - a) * η x * q x t ≤ 4 * N * (1 + (C + k) * t) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with a ha
    have hb := tlh hN hC hk ha.2.le hηc hη
      (hcont.mono (prod_mono Subset.rfl (fun s hs => ha.1.trans_le hs.1)))
      (fun y s hs => hderiv y s (ha.1.trans hs.1))
      (fun y s hs => hmax y s (ha.1.trans hs.1)) x t ⟨ha.2.le, le_rfl⟩
    apply hb.trans
    have h := mul_le_mul_of_nonneg_left (show t - a ≤ t by linarith [ha.1])
      (show 0 ≤ C + k by positivity)
    nlinarith
  have hc : ContinuousAt (fun a : ℝ => (t - a) * η x * q x t) 0 := by fun_prop
  exact le_of_tendsto (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds) hev
end Poincare.acI
end
section
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT
def ame {n : ℕ} {M : Type u} {N : Type v}
    [Qb M] [Qg (Qa ℝ (Fin n)) M]
    [Qj (𝓡 n) ∞ M]
    [Qb N] [Qg (Qa ℝ (Fin n)) N]
    [Qj (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qq (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) : Prop :=
  ∀ (x : M) (u v : Qc (𝓡 n) x),
    h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) =
      Q * g.inner x u v
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qg lQ M] [Qj (𝓡 3) ∞ M]
noncomputable def bxx (g : RiemannianMetric 3 M)
    (f : aW → M) (z : aW) : ℝ :=
  let d := mfderiv (𝓡 2) (𝓡 3) f z
  let e : Fin 2 → Qc (𝓡 3) (f z) :=
    fun i => d (EuclideanSpace.basisFun (Fin 2) ℝ i)
  Real.sqrt (max 0 (Matrix.det (fun i j => g.inner (f z) (e i) (e j))))
noncomputable def dxr (g : RiemannianMetric 3 M)
    (f : aW → M) : ℝ :=
  ∫ z in n7, bxx g f z ∂MeasureTheory.volume
structure aok (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) where
  map : aW → M
  b4t : Qm map n7
  beY : ∀ᵐ z ∂MeasureTheory.volume,
    z ∈ n7 → Qw (𝓡 2) (𝓡 3) map z
  reparameterization : b4v
  aBy : ∀ z : q9,
    map z = γ (reparameterization.map z)
  axD : ℝ
  aLK : 0 ≤ axD
  bZR : ∀ x y : c7y,
    g.edist (map x) (map y) ≤
      ENNReal.ofReal axD * ENNReal.ofReal ‖(x : aW) - y‖
  a2y : MeasureTheory.IntegrableOn
    (bxx g map) n7 MeasureTheory.volume
  bKV : 0 ≤ dxr g map
namespace aok
noncomputable def area {g : RiemannianMetric 3 M}
    {γ : yW (M := M)} (D : aok g γ) : ℝ :=
  dxr g D.map
end aok
structure fDC (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) where
  nonempty : Nonempty (aok g γ)
  sFU : ∃ D : aok g γ, ∃ C : ℝ, D.area ≤ C
  bounded_below : BddBelow (Set.range (fun D : aok g γ => D.area))
noncomputable def als (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) : ℝ :=
  sInf (Set.range (fun D : aok g γ => D.area))
end PoincareMT
end
section
open MeasureTheory
open scoped ContDiff
namespace Poincare
private theorem kVk
    {E : Type*} [Qb E] {u f w : E → ℝ}
    (hf : Qk f) (hs : tsupport f ⊆ tsupport u)
    (hw : ∀ x ∈ tsupport u, ContinuousAt w x) :
    Qk (fun x ↦ f x * w x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt.mul (hw x (hs hx))
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]
theorem nVx {n : ℕ}
    {u : Qa ℝ (Fin n) → ℝ}
    {V : Fin n → Qa ℝ (Fin n) → ℝ}
    (hu : Qh ℝ 1 u) (hc : Jl u)
    (hV : ∀ i x, x ∈ tsupport u → Qu ℝ 1 (V i) x) :
    (∫ x, u x * ∑ i, fderiv ℝ (V i) x (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      -(∫ x, ∑ i, fderiv ℝ u x (EuclideanSpace.basisFun (Fin n) ℝ i) * V i x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdu (i : Fin n) : Qk (fun x ↦ fderiv ℝ u x (b i)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdV (i : Fin n) (x : Qa ℝ (Fin n)) (hx : x ∈ tsupport u) :
      ContinuousAt (fun x ↦ fderiv ℝ (V i) x (b i)) x :=
    ((hV i x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hcont (i : Fin n) : Qk (fun x ↦ u x * V i x) :=
    kVk hu.continuous (fun _ hx ↦ hx)
      (fun x hx ↦ (hV i x hx).continuousAt)
  have hleft (i : Fin n) : Integrable (fun x ↦ u x * fderiv ℝ (V i) x (b i)) :=
    (kVk hu.continuous (fun _ hx ↦ hx)
      (hdV i)).integrable_of_hasCompactSupport hc.mul_right
  have hright (i : Fin n) : Integrable (fun x ↦ fderiv ℝ u x (b i) * V i x) :=
    (kVk (hdu i)
      (tsupport_fderiv_apply_subset ℝ (b i))
      (fun x hx ↦ (hV i x hx).continuousAt)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (b i)).mul_right
  have aqU (i : Fin n) :
      (∫ x, u x * fderiv ℝ (V i) x (b i)) =
        -(∫ x, fderiv ℝ u x (b i) * V i x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright i) (hleft i)
      ((hcont i).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ ↦ hu.differentiable one_ne_zero x)
      (fun x hx ↦ (hV i x hx).differentiableAt one_ne_zero)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hleft i),
    integral_finsetSum _ (fun i _ ↦ hright i)]
  simp_rw [aqU, Finset.sum_neg_distrib]
end Poincare
end
section
open Set
open scoped Manifold ContDiff Bundle Matrix
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
noncomputable def zR (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n)) : ℝ :=
  Real.sqrt (Matrix.of (fun i j : Fin n => g.inner (f x)
    (mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.basisFun (Fin n) ℝ i))
    (mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.basisFun (Fin n) ℝ j)))).det
theorem aFq (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qp (𝓡 n) (𝓡 n) ∞ f x)
    (hi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Qu ℝ ∞ (g.zR f) x ∧
      0 < g.zR f x := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let G := fun y ↦ Matrix.of (fun i j : Fin n => g.inner (f y)
    (mfderiv (𝓡 n) (𝓡 n) f y (b i)) (mfderiv (𝓡 n) (𝓡 n) f y (b j)))
  have hpos : 0 < (G x).det := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change 0 < (Matrix.gram ℝ (fun i ↦ mfderiv (𝓡 n) (𝓡 n) f x (b i))).det
    apply Matrix.PosDef.det_pos
    apply Matrix.posDef_gram_of_linearIndependent
    exact b.toBasis.linearIndependent.map'
      (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have hdet : Qu ℝ ∞ (fun y ↦ (G y).det) x := by
    have heq : (fun y ↦ (G y).det) = fun y ↦
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, G y (σ i) i := by
      funext y
      simp [Matrix.det_apply, Units.smul_def]
    rw [heq]
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    exact contDiffAt_prod (fun i _ ↦ g.faQ hf (b (σ i)) (b i))
  exact ⟨(Real.contDiffAt_sqrt hpos.ne').comp x hdet, Real.sqrt_pos.mpr hpos⟩
set_option backward.isDefEq.respectTransparency false in
theorem ocs (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {e : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hf : Qw (𝓡 n) (𝓡 n) f (e x))
    (he : Qs ℝ e x) :
    g.zR (f ∘ e) x =
      |(fderiv ℝ e x).det| * g.zR f (e x) := by
  classical
  have hchain (v : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ e) x v =
        mfderiv (𝓡 n) (𝓡 n) f (e x) (fderiv ℝ e x v) := by
    have h := mfderiv_comp_apply x hf he.mdifferentiableAt v
    rw [mfderiv_eq_fderiv] at h
    convert! h using 1
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A := (mfderiv (𝓡 n) (𝓡 n) f (e x)).toLinearMap
  let T := (fderiv ℝ e x).toLinearMap
  let B := (g.inner (f (e x))).toBilinForm.comp A A
  have hB : Matrix.of (fun i j : Fin n => g.inner (f (e x))
      (mfderiv (𝓡 n) (𝓡 n) f (e x) (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) f (e x) (EuclideanSpace.basisFun (Fin n) ℝ j))) =
      (LinearMap.BilinForm.toMatrix b) B := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hBT : Matrix.of (fun i j : Fin n => g.inner ((f ∘ e) x)
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ e) x (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ e) x (EuclideanSpace.basisFun (Fin n) ℝ j))) =
      (LinearMap.BilinForm.toMatrix b) (B.comp T T) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    dsimp only [Matrix.of_apply]
    erw [hchain, hchain]
    rfl
  unfold zR
  rw [hB, hBT]
  change Real.sqrt ((LinearMap.BilinForm.toMatrix b) (B.comp T T)).det =
    |LinearMap.det T| * Real.sqrt ((LinearMap.BilinForm.toMatrix b) B).det
  rw [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix]
  rw [show LinearMap.det T * ((LinearMap.BilinForm.toMatrix b) B).det *
      LinearMap.det T = (LinearMap.det T) ^ 2 *
        ((LinearMap.BilinForm.toMatrix b) B).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [T3Space M] [T3Space N]
  [Qx M] [Ji M] [Qx N] [Ji N]
  [Qg (Qa ℝ (Fin n)) M]
  [Qg (Qa ℝ (Fin n)) N]
  [Qj (𝓡 n) ∞ M] [Qj (𝓡 n) ∞ N]
theorem eG6
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : M ≃ N) (he : ∀ x y, h.edist (e x) (e y) = g.edist x y) :
    MeasurePreserving e g.e6 h.e6 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jf M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qc (𝓡 n) : N → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jf N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  let e' : M ≃ᵢ N := ⟨e, he⟩
  exact e'.measurePreserving_euclideanHausdorffMeasure n
theorem gkz
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : M ≃ N) (he : ∀ x y, h.edist (e x) (e y) = g.edist x y)
    {E : Type*} [Qd E] [Qf ℝ E] (F : N → E) :
    (∫ x, F (e x) ∂g.e6) = ∫ y, F y ∂h.e6 := by
  have hp := g.eG6 h e he
  have hp' := h.eG6 g e.symm
    (fun x y => by simpa only [e.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm)
  let em : M ≃ᵐ N := ⟨e, hp.measurable, hp'.measurable⟩
  exact hp.integral_comp em.measurableEmbedding F
end PoincareMT.RiemannianMetric
end
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem kGO
    {n : ℕ} {M : Type*} [Qb M]
    [Qx M] [Ji M] [T3Space M]
    [Qg (Qa ℝ (Fin n)) M]
    [Qj (𝓡 n) ∞ M] (g : RiemannianMetric n M) (hn : 0 < n) :
    NullSingletonClass g.e6 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jf M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change NullSingletonClass (Measure.euclideanHausdorffMeasure n : Measure M)
  let : NullSingletonClass (Measure.hausdorffMeasure (n : ℝ) : Measure M) :=
    Measure.nullSingletonClass_hausdorff M (Nat.cast_pos.mpr hn)
  refine ⟨fun x => ?_⟩
  simp only [Measure.euclideanHausdorffMeasure, Measure.smul_apply, measure_singleton,
    smul_zero]
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
open PoincareMT Bundle
open scoped ContDiff Manifold Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Poincare.Gluing
universe u v w z
theorem eoe
    {n : ℕ}
    {A : Type v} {P : A -> Type w}
    [forall i, Qb (P i)]
    [forall i, Qg (Qa ℝ (Fin n)) (P i)]
    [forall i, Qj (𝓡 n) ∞ (P i)]
    {N : Type z} [Qb N] [Qg (Qa ℝ (Fin n)) N]
    [Qj (𝓡 n) ∞ N]
    (g : forall i, RiemannianMetric n (P i))
    (q : forall i, P i -> N)
    (hq : forall i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : forall y, ∃ i x, q i x = y)
    (hinv : forall i j (p : P i) (p' : P j), q i p = q j p' ->
      forall (a b : Qc (𝓡 n) p)
        (a' b' : Qc (𝓡 n) p'),
        mfderiv (𝓡 n) (𝓡 n) (q i) p a =
          mfderiv (𝓡 n) (𝓡 n) (q j) p' a' ->
        mfderiv (𝓡 n) (𝓡 n) (q i) p b =
          mfderiv (𝓡 n) (𝓡 n) (q j) p' b' ->
        (g i).inner p a b = (g j).inner p' a' b') :
    ∃! gN : RiemannianMetric n N,
      forall i (p : P i) (a b : Qc (𝓡 n) p),
        (g i).inner p a b =
          gN.inner (q i p)
            (mfderiv (𝓡 n) (𝓡 n) (q i) p a)
            (mfderiv (𝓡 n) (𝓡 n) (q i) p b) := by
  classical
  let L : forall i, P i -> (Qa ℝ (Fin n)) ≃L[ℝ] (Qa ℝ (Fin n)) :=
    fun i p => (hq i).mfderivToContinuousLinearEquiv (by simp) p
  let Inv : forall i, P i -> (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) :=
    fun i p => (L i p).symm.toContinuousLinearMap
  have hright (i : A) (p : P i) (a : (Qa ℝ (Fin n))) :
      mfderiv (𝓡 n) (𝓡 n) (q i) p (Inv i p a) = a :=
    (L i p).apply_symm_apply a
  have hleft (i : A) (p : P i) (a : (Qa ℝ (Fin n))) :
      Inv i p (mfderiv (𝓡 n) (𝓡 n) (q i) p a) = a :=
    (L i p).symm_apply_apply a
  let nX2 : forall i, P i -> (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ :=
    fun i p => (g i).inner p
  let B : forall i, P i -> (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ :=
    fun i p => (nX2 i p).bilinearComp (Inv i p) (Inv i p)
  have hB (i : A) (p : P i) (a b : (Qa ℝ (Fin n))) :
      B i p a b = (g i).inner p (Inv i p a) (Inv i p b) := rfl
  have lV (i j : A) (p : P i) (p' : P j) (heq : q i p = q j p')
      (a b : (Qa ℝ (Fin n))) : B i p a b = B j p' a b :=
    hinv i j p p' heq _ _ _ _
      ((hright i p a).trans (hright j p' a).symm)
      ((hright i p b).trans (hright j p' b).symm)
  choose idx pt hpt using hcover
  have hsymm (i : A) (p : P i) (a b : (Qa ℝ (Fin n))) : B i p a b = B i p b a :=
    (g i).symm p _ _
  have hpos (i : A) (p : P i) (a : (Qa ℝ (Fin n))) (ha : a ≠ 0) : 0 < B i p a a := by
    apply (g i).pos p
    intro hzero
    change Inv i p a = (0 : (Qa ℝ (Fin n))) at hzero
    apply ha
    exact (L i p).symm.injective (by simpa [Inv] using hzero)
  let gN : RiemannianMetric n N :=
    { inner := fun y => B (idx y) (pt y)
      symm := fun y => hsymm (idx y) (pt y)
      pos := fun y => hpos (idx y) (pt y)
      isVonNBounded := by
        intro y
        let i := idx y
        let p := pt y
        have heq : {v : Qa ℝ (Fin n) | B i p v v < 1} =
            (L i p).toContinuousLinearMap '' {v | (g i).inner p v v < 1} := by
          ext v
          constructor
          · intro hv
            exact ⟨Inv i p v, hv, hright i p v⟩
          · rintro ⟨w, hw, rfl⟩
            change nX2 i p ((L i p).symm (L i p w))
              ((L i p).symm (L i p w)) < 1
            rw [ContinuousLinearEquiv.symm_apply_apply]
            exact hw
        change Bornology.IsVonNBounded ℝ {v : Qa ℝ (Fin n) | B i p v v < 1}
        rw [heq]
        exact ((g i).isVonNBounded p).image _
      contMDiff := by
        intro y
        let i := idx y
        let p := pt y
        have hqy : q i p = y := hpt y
        let s := (hq i p).localInverse
        have hs : Qp (𝓡 n) (𝓡 n) ∞ s (q i p) :=
          (hq i p).localInverse_contMDiffAt
        have hsec : ∀ᶠ z in 𝓝 (q i p), q i (s z) = z :=
          (hq i p).localInverse_eventuallyEq_right
        have kNW : ∀ᶠ z in 𝓝 (q i p), Qw (𝓡 n) (𝓡 n) s z := by
          filter_upwards [s.open_source.mem_nhds (hq i p).localInverse_mem_source] with z hz
          exact s.mdifferentiableAt (by simp) hz
        have hkey : ∀ᶠ z in 𝓝 (q i p),
            B (idx z) (pt z) = bZ0 (I := (𝓡 n))
              (J := (𝓡 n)) (g i) s z := by
          filter_upwards [hsec, kNW, hsec.eventually_nhds] with z hz hmd hz2
          have hDs (a : (Qa ℝ (Fin n))) : Inv i (s z) a = mfderiv (𝓡 n) (𝓡 n) s z a := by
            apply (L i (s z)).injective
            exact (hright i (s z) a).trans
              (kNX
                hmd ((hq i).mdifferentiable (by simp) _) hz2 a).symm
          ext a b
          rw [lV (idx z) i (pt z) (s z) ((hpt z).trans hz.symm), hB, hDs, hDs]
          rfl
        rw [← hqy]
        refine (gnU (g i) hs).congr_of_eventuallyEq ?_
        filter_upwards [hkey] with z hz
        rw [hz] }
  have hpres (i : A) (p : P i) (a b : Qc (𝓡 n) p) :
      (g i).inner p a b = gN.inner (q i p)
        (mfderiv (𝓡 n) (𝓡 n) (q i) p a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) p b) := by
    change _ = B (idx (q i p)) (pt (q i p)) _ _
    rw [lV (idx (q i p)) i (pt (q i p)) p (hpt (q i p)), hB, hleft, hleft]
  refine ⟨gN, hpres, ?_⟩
  intro gN' sWK
  have sWL : gN'.inner = gN.inner := by
    funext y
    let i := idx y
    let p := pt y
    have hqy : q i p = y := hpt y
    rw [← hqy]
    ext a b
    obtain ⟨a', rfl⟩ := (L i p).surjective a
    obtain ⟨b', rfl⟩ := (L i p).surjective b
    exact (sWK i p a' b').symm.trans (hpres i p a' b')
  generalize hg : gN = gN0 at *
  cases gN0
  cases gN'
  cases sWL
  rfl
end Poincare.Gluing
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace Poincare.Gluing
theorem nYa
    {E : Type*} [Qd E] [Qf ℝ E]
    {H : Type*} [Qb H] {I : Qy ℝ E H}
    {M : Type*} [Qb M] [Qg H M] [Qj I ∞ M]
    {E' : Type*} [Qd E'] [Qf ℝ E']
    {H' : Type*} [Qb H'] {J : Qy ℝ E' H'}
    {N : Type*} [Qb N] [Qg H' N] [Qj J ∞ N]
    {g : ℝ → Bundle.ContMDiffRiemannianMetric J ∞ E'
      (Qc J : N → Type _)} {S : Set ℝ}
    (hg : Qi (𝓘(ℝ, ℝ).prod J)
      (J.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞
      (fun z : ℝ × N => (⟨z.2, (g z.1).inner z.2⟩ :
        Bundle.TotalSpace (E' →L[ℝ] E' →L[ℝ] ℝ)
          (fun y : N => Qc J y →L[ℝ] Qc J y →L[ℝ] ℝ)))
      (S ×ˢ univ))
    {f : M → N} (hf : Qo I J ∞ f) :
    Qi (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, bZ0
        (I := I) (J := J) (g z.1) f z.2⟩ :
        Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M => Qc I x →L[ℝ] Qc I x →L[ℝ] ℝ)))
      (S ×ˢ univ) := by
  rintro ⟨t, x₀⟩ ⟨ht, _⟩
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  set sT := trivializationAt E (Qc I : M → Type _) x₀ with hsT
  set tT := trivializationAt E' (Qc J : N → Type _) (f x₀) with htT
  have hx₀ : x₀ ∈ sT.baseSet := mem_baseSet_trivializationAt E (Qc I) x₀
  have eI3 : f x₀ ∈ tT.baseSet := mem_baseSet_trivializationAt E' (Qc J) (f x₀)
  set D : M → E →L[ℝ] E' :=
    inTangentCoordinates I J id f (fun x => mfderiv I J f x) x₀ with hD
  have cYD : Qp I 𝓘(ℝ, E →L[ℝ] E') ∞ D x₀ :=
    (hf x₀).mfderiv_const (by simp)
  have faS : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, E →L[ℝ] E') ∞ (fun z : ℝ × M => D z.2) (S ×ˢ univ) (t, x₀) :=
    (cYD.comp (t, x₀) contMDiffAt_snd).contMDiffWithinAt
  set B : ℝ × N → E' →L[ℝ] E' →L[ℝ] ℝ := fun z =>
    ContinuousLinearMap.inCoordinates E' (Qc J) (E' →L[ℝ] ℝ)
      (fun y => Qc J y →L[ℝ] ℝ)
      (f x₀) z.2 (f x₀) z.2 ((g z.1).inner z.2) with hB
  have aHj : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod J)
      𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ B (S ×ˢ univ) (t, f x₀) :=
    ((contMDiffWithinAt_hom_bundle _).mp (hg (t, f x₀) ⟨ht, mem_univ _⟩)).2
  have eJa : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞
      (fun z : ℝ × M => B (z.1, f z.2)) (S ×ˢ univ) (t, x₀) := by
    have hmap : Qp (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
        (fun z : ℝ × M => (z.1, f z.2)) (t, x₀) :=
      contMDiffAt_fst.prodMk ((hf x₀).comp (t, x₀) contMDiffAt_snd)
    have hmaps : MapsTo (fun z : ℝ × M => (z.1, f z.2))
        (S ×ˢ univ) (S ×ˢ univ) := fun _ hz => ⟨hz.1, mem_univ _⟩
    exact aHj.comp (t, x₀) hmap.contMDiffWithinAt hmaps
  have hcomp : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun z : ℝ × M => ((D z.2).precomp ℝ).comp
        ((B (z.1, f z.2)).comp (D z.2))) (S ×ˢ univ) (t, x₀) :=
    (ContMDiffWithinAt.clm_precomp (F₃ := ℝ) faS).clm_comp
      (eJa.clm_comp faS)
  refine hcomp.congr_of_eventuallyEq_of_mem ?_ ⟨ht, mem_univ _⟩
  have hUs : {z : ℝ × M | z.2 ∈ sT.baseSet} ∈ 𝓝 (t, x₀) :=
    continuousAt_snd (sT.open_baseSet.mem_nhds hx₀)
  have hUt : {z : ℝ × M | f z.2 ∈ tT.baseSet} ∈ 𝓝 (t, x₀) :=
    ((hf x₀).continuousAt.comp continuousAt_snd) (tT.open_baseSet.mem_nhds eI3)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hUs, mem_nhdsWithin_of_mem_nhds hUt]
    with z hx hfx
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  have hRHS : (((D z.2).precomp ℝ).comp ((B (z.1, f z.2)).comp (D z.2))) a b =
      B (z.1, f z.2) (D z.2 a) (D z.2 b) := rfl
  have hkey : ∀ u : E, tT.symm (f z.2) (D z.2 u) =
      mfderiv I J f z.2 (sT.symm z.2 u) := by
    intro u
    have hDu : D z.2 u = tT.continuousLinearEquivAt ℝ (f z.2) hfx
        (mfderiv I J f z.2 ((sT.continuousLinearEquivAt ℝ z.2 hx).symm u)) := by
      rw [hD]
      simp only [inTangentCoordinates, id_eq]
      rw [ContinuousLinearMap.inCoordinates_eq hx hfx]
      rfl
    have d32 : (tT.symm (f z.2) : E' → Qc J (f z.2)) =
        ⇑(tT.continuousLinearEquivAt ℝ (f z.2) hfx).symm := by
      rw [Trivialization.symm_continuousLinearEquivAt_eq tT hfx]
      funext y
      exact (tT.symmL_apply hfx y).symm
    have d33 : (sT.symm z.2 : E → Qc I z.2) =
        ⇑(sT.continuousLinearEquivAt ℝ z.2 hx).symm := by
      rw [Trivialization.symm_continuousLinearEquivAt_eq sT hx]
      funext y
      exact (sT.symmL_apply hx y).symm
    rw [hDu, d32, ContinuousLinearEquiv.symm_apply_apply, d33]
  rw [hRHS, hB]
  have fEY : trivializationAt ℝ (Bundle.Trivial N ℝ) (f x₀) =
      Bundle.Trivial.trivialization N ℝ := Bundle.Trivial.eq_trivialization N ℝ _
  have eI4 : trivializationAt ℝ (Bundle.Trivial M ℝ) x₀ =
      Bundle.Trivial.trivialization M ℝ := Bundle.Trivial.eq_trivialization M ℝ _
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial N ℝ) hfx hfx (by simp)]
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial M ℝ) hx hx (by simp)]
  simp only [fEY, eI4, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, bZ0, ← htT, ← hsT, hkey]
  rfl
end Poincare.Gluing
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
    [Qg (Qa ℝ (Fin n)) M]
    [Qg (Qa ℝ (Fin n)) N]
    [Qj (𝓡 n) ∞ M] [Qj (𝓡 n) ∞ N]
noncomputable def atF (g : RiemannianMetric n N)
    (f : M → N) (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f) :
    RiemannianMetric n M where
  inner := bZ0 g f
  symm x v w := g.symm (f x) _ _
  pos x v hv := by
    let L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n) :=
      hf.mfderivToContinuousLinearEquiv (by simp) x
    apply g.pos (f x)
    intro hzero
    apply hv
    apply L.injective
    change L v = L 0
    rw [map_zero]
    exact hzero
  isVonNBounded x := by
    let L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n) :=
      hf.mfderivToContinuousLinearEquiv (by simp) x
    have heq : {v : Qa ℝ (Fin n) |
        bZ0 (I := 𝓡 n) (J := 𝓡 n) g f x v v < 1} =
        L.symm.toContinuousLinearMap '' {v : Qa ℝ (Fin n) |
          g.inner (f x) v v < 1} := by
      ext v
      constructor
      · intro hv
        exact ⟨L v, hv, L.symm_apply_apply v⟩
      · rintro ⟨w, hw, rfl⟩
        change g.inner (f x) (L (L.symm w)) (L (L.symm w)) < 1
        rw [L.apply_symm_apply]
        exact hw
    change Bornology.IsVonNBounded ℝ
      {v : Qa ℝ (Fin n) |
        bZ0 (I := 𝓡 n) (J := 𝓡 n) g f x v v < 1}
    rw [heq]
    exact (g.isVonNBounded (f x)).image _
  contMDiff x := gnU g (hf.contMDiff x)
@[simp] theorem eod (g : RiemannianMetric n N)
    (f : M → N) (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f)
    (x : M) (v w : Qc (𝓡 n) x) :
    (g.atF f hf).inner x v w = g.inner (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) := rfl
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.RiemannianMetric
variable {E E' : Type*} [Qd E] [Qf ℝ E]
  [Qd E'] [Qf ℝ E']
  {H H' : Type*} [Qb H] [Qb H']
  {I : Qy ℝ E H} {I' : Qy ℝ E' H'}
  {M N : Type*} [Qb M] [Qb N]
  [Qg H M] [Qg H' N]
  [Qj I ∞ M] [Qj I' ∞ N]
def gnW (g : Bundle.ContMDiffRiemannianMetric I ∞ E (Qc I : M → Type _))
    (h : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : N → Type _)) (x : M × N) :
    Qc (I.prod I') x →L[ℝ]
      Qc (I.prod I') x →L[ℝ] ℝ :=
  Induced.d35 g Prod.fst x + Induced.d35 h Prod.snd x
theorem ha9 (g : Bundle.ContMDiffRiemannianMetric I ∞ E (Qc I : M → Type _))
    (h : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : N → Type _)) (x : M × N)
    (v w : Qc (I.prod I') x) :
    gnW g h x v w = g.inner x.1 v.1 w.1 + h.inner x.2 v.2 w.2 := by
  simp only [gnW, add_apply,
    Induced.jjl, mfderiv_fst, mfderiv_snd]
  rfl
theorem sWW (g : Bundle.ContMDiffRiemannianMetric I ∞ E (Qc I : M → Type _))
    (h : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : N → Type _)) (x : M × N)
    (v : Qc (I.prod I') x) (hv : v ≠ 0) :
    0 < gnW g h x v v := by
  rw [ha9]
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := by intro h2; exact hv (Prod.ext h1 h2)
    simpa only [h1, map_zero, zero_apply, zero_add] using h.pos x.2 v.2 h2
  · have hn : 0 ≤ h.inner x.2 v.2 v.2 := by
      by_cases h2 : v.2 = 0
      · simp [h2]
      · exact (h.pos x.2 v.2 h2).le
    exact add_pos_of_pos_of_nonneg (g.pos x.1 v.1 h1) hn
theorem sWX (g : Bundle.ContMDiffRiemannianMetric I ∞ E (Qc I : M → Type _))
    (h : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : N → Type _)) :
    Qo (I.prod I')
      ((I.prod I').prod 𝓘(ℝ,
        (E × E') →L[ℝ]
        (E × E') →L[ℝ] ℝ)) ∞
      (fun x => (⟨x, gnW g h x⟩ : Bundle.TotalSpace
        ((E × E') →L[ℝ]
        (E × E') →L[ℝ] ℝ)
        (fun x : M × N => Qc (I.prod I') x →L[ℝ]
          Qc (I.prod I') x →L[ℝ] ℝ))) :=
  (Induced.kNZ (I := I.prod I') g contMDiff_fst).add_section
    (Induced.kNZ (I := I.prod I') h contMDiff_snd)
def product (g : Bundle.ContMDiffRiemannianMetric I ∞ E (Qc I : M → Type _))
    (h : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : N → Type _)) :
    Bundle.ContMDiffRiemannianMetric (I.prod I') ∞
      (E × E')
      (Qc (I.prod I') : M × N → Type _) where
  inner := gnW g h
  symm x v w := by rw [ha9, ha9, g.symm, h.symm]
  pos := sWW g h
  isVonNBounded x := by
    obtain ⟨A, hA⟩ := (NormedSpace.isVonNBounded_iff' ℝ (E := E)).mp (g.isVonNBounded x.1)
    obtain ⟨B, hB⟩ := (NormedSpace.isVonNBounded_iff' ℝ (E := E')).mp (h.isVonNBounded x.2)
    apply (NormedSpace.isVonNBounded_iff' ℝ
      (E := E × E')).mpr
    refine ⟨max A B, ?_⟩
    intro v hv
    have gn : 0 ≤ g.inner x.1 v.1 v.1 := by
      by_cases hz : v.1 = 0
      · simp [hz]
      · exact (g.pos x.1 v.1 hz).le
    have hn : 0 ≤ h.inner x.2 v.2 v.2 := by
      by_cases hz : v.2 = 0
      · simp [hz]
      · exact (h.pos x.2 v.2 hz).le
    change gnW g h x v v < 1 at hv
    rw [ha9] at hv
    exact max_le_max (hA v.1 (by change g.inner x.1 v.1 v.1 < 1; linarith))
      (hB v.2 (by change h.inner x.2 v.2 v.2 < 1; linarith))
  contMDiff := sWX g h
@[simp] theorem kNY (g : Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (h : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : N → Type _)) (x : M × N)
    (v w : Qc (I.prod I') x) :
    (product g h).inner x v w = g.inner x.1 v.1 w.1 + h.inner x.2 v.2 w.2 :=
  ha9 g h x v w
end PoincareMT.RiemannianMetric
end
end
section
open Complex
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {V : Type*} [Qd V] [Qf ℂ V]
  [Qf ℝ V] [IsScalarTower ℝ ℂ V]
noncomputable def bbO (f : ℂ → V) (z : ℂ) : V :=
  (1 / 2 : ℝ) • (fderiv ℝ f z 1 + I • fderiv ℝ f z I)
omit [Qf ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem nVe (L : ℂ →L[ℝ] V) (c : ℂ) :
    L c = c.re • L 1 + c.im • L I := by
  conv_lhs => rw [← re_add_im c]
  rw [map_add, show (c.re : ℂ) = c.re • (1 : ℂ) by simp [real_smul],
    show (c.im : ℂ) * I = c.im • I by rfl, map_smul, map_smul]
private theorem sPx (L : ℂ →L[ℝ] V) (θ : ℝ) :
    (circleMap 0 1 θ)⁻¹ • (L 1 + I • L I) =
      L (circleMap 0 1 θ) + I • L (I * circleMap 0 1 θ) := by
  have hc : (circleMap 0 1 θ)⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    apply Complex.ext <;>
      simp [circleMap_zero_inv, circleMap_zero_re, circleMap_zero_im,
        Real.cos_neg, Real.sin_neg, cos_ofReal_re, sin_ofReal_re]
  rw [hc, nVe L (circleMap 0 1 θ),
    nVe L (I * circleMap 0 1 θ)]
  simp only [circleMap_zero_re, circleMap_zero_im, one_mul, mul_re, I_re,
    zero_mul, mul_im, I_im, zero_sub, zero_add]
  have hscalar (a b : ℝ) :
      ((a : ℂ) - (b : ℂ) * I) • (L 1 + I • L I) =
        a • L 1 + b • L I + I • (-b • L 1 + a • L I) := by
    have hs (t : ℝ) (v : V) : (t : ℂ) • v = t • v :=
      algebraMap_smul ℂ t v
    simp only [smul_add, sub_smul, mul_smul, hs, neg_smul, smul_neg]
    rw [← mul_smul I I, I_mul_I, neg_one_smul]
    simp only [smul_neg, sub_neg_eq_add, smul_comm I a, smul_comm I b]
    abel
  exact hscalar _ _
omit [Qf ℂ V] [IsScalarTower ℝ ℂ V] in
theorem kL7 {f : ℂ → V} (hf : Differentiable ℝ f)
    (z : ℂ) (r θ : ℝ) :
    Ql (fun s : ℝ => f (z - circleMap 0 s θ))
      (-(fderiv ℝ f (z - circleMap 0 r θ) (circleMap 0 1 θ))) r := by
  have hi : Ql (fun s : ℝ => z - circleMap 0 s θ)
      (-circleMap 0 1 θ) r := by
    simpa only [circleMap_zero, ofReal_one, one_mul, zero_sub,
      ofRealCLM_apply, Pi.sub_def] using
      ((hasDerivAt_const r z).sub (Complex.ofRealCLM.hasDerivAt.mul_const
        (cexp (θ * I))))
  simpa only [Function.comp_def, map_neg] using
    (hf (z - circleMap 0 r θ)).hasFDerivAt.comp_hasDerivAt r hi
omit [Qf ℂ V] [IsScalarTower ℝ ℂ V] in
theorem kL8 {f : ℂ → V} (hf : Differentiable ℝ f)
    (z : ℂ) (r θ : ℝ) :
    Ql (fun t : ℝ => f (z - circleMap 0 r t))
      (-r • (fderiv ℝ f (z - circleMap 0 r θ) (I * circleMap 0 1 θ))) θ := by
  have h := (hf (z - circleMap 0 r θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ z).sub (hasDerivAt_circleMap 0 r θ))
  have he : (0 : ℂ) - circleMap 0 r θ * I =
      (-r) • (I * circleMap 0 1 θ) := by
    simp only [circleMap_zero, ofReal_one, one_mul, real_smul, ofReal_neg]
    ring
  simpa only [he, map_smul, Function.comp_def, Pi.sub_apply] using h
theorem sPy {f : ℂ → V} (hf : Differentiable ℝ f)
    (z : ℂ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    (circleMap 0 1 θ)⁻¹ • bbO f (z - circleMap 0 r θ) =
      -(1 / 2 : ℝ) • deriv (fun s : ℝ => f (z - circleMap 0 s θ)) r -
      (1 / (2 * r) : ℝ) • (I • deriv (fun t : ℝ => f (z - circleMap 0 r t)) θ) := by
  rw [(kL7 hf z r θ).deriv,
    (kL8 hf z r θ).deriv, bbO,
    smul_comm (circleMap 0 1 θ)⁻¹ (1 / 2 : ℝ), sPx]
  simp only [smul_add, neg_smul, smul_neg, neg_neg, sub_neg_eq_add]
  rw [smul_comm I r, smul_smul,
    show (1 / (2 * r)) * r = (1 / 2 : ℝ) by field_simp]
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {W : Type*} [Qd W] [Qf ℝ W]
theorem sPS
    {A : ℂ → W} {O : Set ℂ} (hO : IsOpen O) (hA : Qv ℝ 1 A O)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) :
    ∃ (d : ℝ) (B : ℂ → W), 0 < d ∧ Qh ℝ 1 B ∧ Jl B ∧
      ball z₀ d ⊆ O ∧ EqOn B A (ball z₀ d) := by
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hz₀)
  let oF : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let B : ℂ → W := fun z => oF z • A z
  have hs : tsupport (oF : ℂ → ℝ) ⊆ O := by rw [oF.tsupport_eq]; exact hrO
  have hB : Qh ℝ 1 B := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport (oF : ℂ → ℝ)
    · exact oF.contDiff.contDiffAt.smul
        ((hA z (hs hz)).contDiffAt (hO.mem_nhds (hs hz)))
    · apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
      simp [B, hw]
  refine ⟨r / 2, B, half_pos hr, hB, oF.hasCompactSupport.smul_right, ?_, ?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hrO
  · intro z hz
    change oF z • A z = A z
    rw [oF.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
theorem nVh {A : ℂ → W}
    (hA : Qh ℝ 1 A) (hc : Jl A) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ z, ‖A z‖ ≤ L) ∧ (∀ z, ‖fderiv ℝ A z‖ ≤ L) := by
  obtain ⟨L₀, hL₀⟩ := hA.continuous.bounded_above_of_compact_support hc
  obtain ⟨L₁, hL₁⟩ :=
    (hA.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
  exact ⟨max 0 (max L₀ L₁), le_max_left _ _,
    fun z => (hL₀ z).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun z => (hL₁ z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
theorem sPZ {f : ℂ → ℝ} {g : ℂ → W} {z : ℂ}
    (hf : Qs ℝ f z) (hg : Qs ℝ g z) :
    ‖fderiv ℝ (fun w => f w • g w) z‖ ≤
      ‖f z‖ * ‖fderiv ℝ g z‖ + ‖fderiv ℝ f z‖ * ‖g z‖ := by
  rw [fderiv_fun_smul hf hg]
  exact (norm_add_le _ _).trans_eq
    (by rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply])
noncomputable def jid (oF : ℂ → ℝ) (A : ℂ → W)
    (z₀ : ℂ) (r : ℝ) : ℂ → W :=
  fun z => (r * oF z) • A (z₀ + r • z)
theorem sPU {oF : ℂ → ℝ} {A : ℂ → W}
    (alb : Qh ℝ 1 oF) (hA : Qh ℝ 1 A) (z₀ : ℂ) (r : ℝ) :
    Qh ℝ 1 (jid oF A z₀ r) := by
  have hS : Qh ℝ 1 (fun z : ℂ => z₀ + r • z) :=
    contDiff_const.add (contDiff_id.const_smul r)
  exact (contDiff_const.mul alb).smul (hA.comp hS)
theorem sPV {oF : ℂ → ℝ} {A : ℂ → W}
    (alb : Qh ℝ 1 oF) (hA : Qh ℝ 1 A)
    {D L r : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (sP0 : ∀ z, ‖oF z‖ ≤ 1) (sP1 : ∀ z, ‖fderiv ℝ oF z‖ ≤ D)
    (hAb : ∀ z, ‖A z‖ ≤ L) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ L) (z₀ z : ℂ) :
    ‖jid oF A z₀ r z‖ ≤ r * (D + 1) * L ∧
      ‖fderiv ℝ (jid oF A z₀ r) z‖ ≤ r * (D + 1) * L := by
  let S : ℂ → ℂ := fun w => z₀ + r • w
  have hS : Qr S (r • ContinuousLinearMap.id ℝ ℂ) z := by
    simpa [S] using ((hasFDerivAt_id z).const_smul r).const_add z₀
  have hAc : Qs ℝ (A ∘ S) z :=
    ((hA.differentiable (by simp)) (S z)).comp z hS.differentiableAt
  have kMp : ‖fderiv ℝ (A ∘ S) z‖ ≤ L * r := by
    rw [((hA.differentiable (by simp)) (S z)).hasFDerivAt.comp z hS |>.fderiv]
    calc
      _ ≤ ‖fderiv ℝ A (S z)‖ * ‖r • ContinuousLinearMap.id ℝ ℂ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L * r := by
        rw [norm_smul, Real.norm_of_nonneg hr, ContinuousLinearMap.norm_id, mul_one]
        exact mul_le_mul_of_nonneg_right (bVU _) hr
  have hdc : Qr (fun w => r * oF w) (r • fderiv ℝ oF z) z :=
    ((alb.differentiable (by simp)) z).hasFDerivAt.const_mul r
  have hcb : ‖r * oF z‖ ≤ r := by
    rw [norm_mul, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr (sP0 z)
  have sP2 : ‖fderiv ℝ (fun w => r * oF w) z‖ ≤ r * D := by
    rw [hdc.fderiv, norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (sP1 z) hr
  constructor
  · change ‖(r * oF z) • A (S z)‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ r * L := mul_le_mul hcb (hAb _) (norm_nonneg _) hr
      _ ≤ r * (D + 1) * L := by nlinarith [mul_nonneg hr hL, mul_nonneg hD (mul_nonneg hr hL)]
  · apply (sPZ hdc.differentiableAt hAc).trans
    calc
      _ ≤ r * (L * r) + (r * D) * L := by
        exact add_le_add (mul_le_mul hcb kMp (norm_nonneg _) hr)
          (mul_le_mul sP2 (hAb _) (norm_nonneg _) (mul_nonneg hr hD))
      _ ≤ r * (D + 1) * L := by nlinarith [mul_nonneg hr hL]
end PoincareMT.q6
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace PoincareMT.q6
variable {E : Type*} [Qd E] [Qf ℝ E]
theorem jie
    (B A : E →L[ℝ] E →L[ℝ] ℝ) {a d c p : ℝ}
    (ha : 0 < a) (hd : ‖B - A‖ ≤ d) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hB : ∀ v, 0 ≤ B v v) (hA : ∀ v, a * ‖v‖ ^ 2 ≤ A v v) (v : E) :
    a8K B c p v ≤
      (1 + d / a) ^ p * a8K A c p v := by
  have hd0 : 0 ≤ d := (norm_nonneg (B - A)).trans hd
  have hA0 : 0 ≤ A v v := (mul_nonneg ha.le (sq_nonneg _)).trans (hA v)
  have hdiff : B v v - A v v ≤ d * ‖v‖ ^ 2 := by
    calc
      B v v - A v v ≤ ‖(B - A) v v‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using le_abs_self (B v v - A v v)
      _ ≤ ‖B - A‖ * ‖v‖ * ‖v‖ := (B - A).le_opNorm₂ v v
      _ ≤ d * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have cQ : d * ‖v‖ ^ 2 ≤ (d / a) * A v v := by
    have := mul_le_mul_of_nonneg_left (hA v) (div_nonneg hd0 ha.le)
    have hcancel : d / a * a = d := div_mul_cancel₀ d ha.ne'
    nlinarith
  have hbase : c + B v v ≤ (1 + d / a) * (c + A v v) := by
    nlinarith [mul_nonneg (div_nonneg hd0 ha.le) hc]
  calc
    a8K B c p v ≤ ((1 + d / a) * (c + A v v)) ^ p :=
      Real.rpow_le_rpow (add_nonneg hc (hB v)) hbase hp
    _ = _ := Real.mul_rpow (by positivity) (add_nonneg hc hA0)
section Measurable
variable {X : Type*} [Qx X] {mu : Measure X}
  [Qx E] [Ji E] [FiniteDimensional ℝ E]
local instance : Qx (E →L[ℝ] E →L[ℝ] ℝ) := borel _
local instance : Ji (E →L[ℝ] E →L[ℝ] ℝ) := ⟨rfl⟩
end Measurable
end PoincareMT.q6
end
end
section
open Set
open scoped NNReal
namespace PoincareMT.q6
theorem sGw
    {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E}
    (hf : LocallyBoundedVariationOn f univ) (H : ℝ ≃ₜ ℝ)
    (hH : Monotone H) {C : ℝ≥0} (hcomp : Jg C (f ∘ H)) :
    Jg C (fun t => variationOnFromTo f univ 0 (H t)) := by
  have zO := sOI
    (hH.monotoneOn univ) hcomp.lipschitzOnWith (mem_univ 0)
  rw [image_univ_of_surjective H.surjective] at zO
  have h := (LipschitzWith.const (variationOnFromTo f univ 0 (H 0))).add
    (lipschitzOnWith_univ.mp zO)
  have heq (t : ℝ) : variationOnFromTo f univ 0 (H 0) +
      variationOnFromTo f univ (H 0) (H t) = variationOnFromTo f univ 0 (H t) :=
    variationOnFromTo.add hf (mem_univ 0) (mem_univ (H 0)) (mem_univ (H t))
  simpa only [zero_add, heq] using h
def cko (a b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - p.1) * a p.2 + p.1 * b p.2
theorem kJ8 {a b : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (ha : ∀ t, a t ∈ S) (hb : ∀ t, b t ∈ S)
    {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    cko a b (u, t) ∈ S := by
  exact hS (ha t) (hb t) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
theorem sOJ {a b : ℝ → ℝ} {T L : ℝ}
    (ha : ∀ t, a (t + T) = a t + L) (hb : ∀ t, b (t + T) = b t + L)
    (u t : ℝ) :
    cko a b (u, t + T) =
      cko a b (u, t) + L := by
  dsimp only [cko]
  rw [ha, hb]
  ring
theorem sGA
    {E : Type*} {beta : ℝ → E} {a b : ℝ → ℝ} {S : Set ℝ} {T L : ℝ}
    (hS : Convex ℝ S) (haS : ∀ t, a t ∈ S) (hbS : ∀ t, b t ∈ S)
    (ha : ∀ t, a (t + T) = a t + L) (hb : ∀ t, b (t + T) = b t + L)
    (aam : ∀ s ∈ S, beta (s + L) = beta s)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Periodic (fun t => beta (cko a b (u, t))) T := by
  intro t
  change beta (cko a b (u, t + T)) = _
  rw [sOJ ha hb]
  exact aam _ (kJ8 hS haS hbS hu)
theorem sG9
    {a b : ℝ → ℝ} {A B : ℝ≥0} (ha : Jg A a) (hb : Jg B b) :
    LocallyLipschitz (cko a b) := by
  let q : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p => (1 - p.1.1) * p.2.1 + p.1.1 * p.2.2
  have hq : ContDiff ℝ 1 q := by fun_prop
  have hp : LocallyLipschitz (fun p : ℝ × ℝ => (p, (a p.2, b p.2))) :=
    LocallyLipschitz.id.prodMk
      ((ha.comp LipschitzWith.prod_snd).locallyLipschitz.prodMk
        (hb.comp LipschitzWith.prod_snd).locallyLipschitz)
  exact hq.locallyLipschitz.comp hp
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.q6
variable {n m : ℕ} {X : Type u} {Y : Type v} [Qb X] [Qb Y]
  [Qg (Qa ℝ (Fin n)) X]
  [Qg (Qa ℝ (Fin m)) Y]
  [Qj (𝓡 n) ∞ X] [Qj (𝓡 m) ∞ Y]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 n) (M := X)
local notation "TY" => TangentSpace (𝓡 m) (M := Y)
noncomputable def aGB (g : RiemannianMetric m Y) (f : X → Y) (x : X) :
    TX x →L[ℝ] TX x →L[ℝ] ℝ :=
  ((mfderiv (𝓡 n) (𝓡 m) f x).precomp ℝ).comp
    ((g.inner (f x)).comp (mfderiv (𝓡 n) (𝓡 m) f x))
omit [Qj (𝓡 n) ∞ X] in
theorem bEG (g : RiemannianMetric m Y) (f : X → Y)
    (x : X) (v w : TX x) :
    aGB (n := n) g f x v w =
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 m) f x v) (mfderiv (𝓡 n) (𝓡 m) f x w) := rfl
theorem gm6 (g : RiemannianMetric m Y) (f : X → Y)
    {x₀ x : X}
    (hx : x ∈ (trivializationAt E TX x₀).baseSet)
    (hy : f x ∈ (trivializationAt F TY (f x₀)).baseSet) :
    ContinuousLinearMap.inCoordinates E TX (E →L[ℝ] ℝ) (fun z => TX z →L[ℝ] ℝ)
      x₀ x x₀ x (aGB (n := n) g f x) =
      let A := inTangentCoordinates (𝓡 n) (𝓡 m) id f (mfderiv (𝓡 n) (𝓡 m) f) x₀ x
      let B := ContinuousLinearMap.inCoordinates F TY (F →L[ℝ] ℝ)
        (fun z => TY z →L[ℝ] ℝ) (f x₀) (f x) (f x₀) (f x) (g.inner (f x))
      (A.precomp ℝ).comp (B.comp A) := by
  let ex := trivializationAt E TX x₀
  let ey := trivializationAt F TY (f x₀)
  let A := inTangentCoordinates (𝓡 n) (𝓡 m) id f (mfderiv (𝓡 n) (𝓡 m) f) x₀ x
  have hcancel (v : E) : ey.symm (f x) (A v) =
      mfderiv (𝓡 n) (𝓡 m) f x (ex.symm x v) := by
    change ey.symm (f x) (ey.continuousLinearMapAt ℝ (f x)
      (mfderiv (𝓡 n) (𝓡 m) f x (ex.symmL ℝ x v))) = _
    rw [← ey.symmL_apply (R := ℝ) hy,
      ey.symmL_continuousLinearMapAt (R := ℝ) hy, ex.symmL_apply (R := ℝ) hx]
  ext v w
  change ContinuousLinearMap.inCoordinates E TX (E →L[ℝ] ℝ) (fun z => TX z →L[ℝ] ℝ)
      x₀ x x₀ x (aGB (n := n) g f x) v w =
    ContinuousLinearMap.inCoordinates F TY (F →L[ℝ] ℝ) (fun z => TY z →L[ℝ] ℝ)
      (f x₀) (f x) (f x₀) (f x) (g.inner (f x)) (A v) (A w)
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial X ℝ) hx hx (by simp),
    inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial Y ℝ) hy hy (by simp)]
  dsimp only [ex, ey] at hcancel
  simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, bEG, hcancel]
theorem eIA (g : RiemannianMetric m Y)
    {f : X → Y} {x₀ : X} (hf : Qp (𝓡 n) (𝓡 m) ∞ f x₀) :
    Qp (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (aGB (n := n) g f x)) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let A := inTangentCoordinates (𝓡 n) (𝓡 m) id f (mfderiv (𝓡 n) (𝓡 m) f) x₀
  let B := fun y => ContinuousLinearMap.inCoordinates F TY (F →L[ℝ] ℝ)
    (fun z => TY z →L[ℝ] ℝ) (f x₀) y (f x₀) y (g.inner y)
  have hA : ContMDiffAt (𝓡 n) 𝓘(ℝ, E →L[ℝ] F) ∞ A x₀ := hf.mfderiv_const (by simp)
  have hB : Qp (𝓡 m) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ B (f x₀) :=
    ((contMDiffAt_hom_bundle _).mp (g.contMDiff (f x₀))).2
  have zF := (hA.clm_precomp (F₃ := ℝ)).clm_comp ((hB.comp x₀ hf).clm_comp hA)
  apply zF.congr_of_eventuallyEq
  have hx := (trivializationAt E TX x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E TX x₀)
  have hy := hf.continuousAt.preimage_mem_nhds
    ((trivializationAt F TY (f x₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F TY (f x₀)))
  filter_upwards [hx, hy] with x hx hy
  exact gm6 g f hx hy
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace PoincareMT.q6
universe u
private abbrev Plane := Qa ℝ (Fin 2)
variable {M : Type u} [Qb M] [Qg Plane M]
  [Qj (𝓡 2) ∞ M]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem nUO
    (f : Plane → M) {S : Set Plane} (hS : IsOpen S)
    (hf : Qi (𝓡 2) (𝓡 2) ∞ f S)
    (hinv : ∀ y ∈ S, (mfderiv (𝓡 2) (𝓡 2) f y).IsInvertible)
    {x : Plane} (hx : x ∈ S) :
    ∃ e : Qe Plane M,
      x ∈ e.source ∧ e.source ⊆ S ∧ EqOn e f e.source ∧
      Qi (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qi (𝓡 2) (𝓡 2) ∞ e.symm e.target := by
  let c := extChartAt (𝓡 2) (f x)
  let F : Plane → Plane := c ∘ f
  have hfc : Qp (𝓡 2) (𝓡 2) ∞ f x := hf.contMDiffAt (hS.mem_nhds hx)
  have hcx : f x ∈ c.source := mem_extChartAt_source (f x)
  have bHx : IsOpen c.source := isOpen_extChartAt_source (f x)
  have hnhds : S ∩ f ⁻¹' c.source ∈ 𝓝 x := inter_mem (hS.mem_nhds hx)
    (hfc.continuousAt.preimage_mem_nhds (bHx.mem_nhds hcx))
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hnhds
  have hF (y : Plane) (hy : y ∈ U) : Qu ℝ ∞ F y := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (contMDiffOn_extChartAt (I := 𝓡 2) (x := f x)).contMDiffAt
      (by simpa only [c, extChartAt_source] using bHx.mem_nhds (hUsub hy).2) |>.comp y
        (hf.contMDiffAt (hS.mem_nhds (hUsub hy).1))
  have hFi (y : Plane) (hy : y ∈ U) : (fderiv ℝ F y).IsInvertible := by
    have hcf := ((contMDiffOn_extChartAt (I := 𝓡 2) (n := ∞) (x := f x)).contMDiffAt
      (by simpa only [c, extChartAt_source] using bHx.mem_nhds (hUsub hy).2)).mdifferentiableAt
        (by simp)
    have hfy := (hf.contMDiffAt (hS.mem_nhds (hUsub hy).1)).mdifferentiableAt (by simp)
    rw [← mfderiv_eq_fderiv]
    change (mfderiv (𝓡 2) (𝓡 2) (c ∘ f) y).IsInvertible
    rw [mfderiv_comp y hcf hfy]
    exact (isInvertible_mfderiv_extChartAt (I := 𝓡 2) (hUsub hy).2).comp
      (hinv y (hUsub hy).1)
  obtain ⟨L, hL⟩ := hFi x hxU
  have hd : Qr F (L : Plane →L[ℝ] Plane) x := by
    rw [hL]
    exact (hF x hxU).differentiableAt (by simp) |>.hasFDerivAt
  let e0 := (hF x hxU).toOpenPartialHomeomorph F hd (by simp)
  let e1 := e0.restr U
  have jh4 : (e1 : Plane → Plane) = F := rfl
  have faw : e1.source = e0.source ∩ U := e0.restr_source' U hU
  have fEl : e1.source ⊆ U := by rw [faw]; exact inter_subset_right
  have ht : e1.target ⊆ c.target := by
    intro y hy
    have hy' := c.map_source (hUsub (fEl (e1.map_target hy))).2
    change F (e1.symm y) ∈ c.target at hy'
    rw [← jh4, e1.right_inv hy] at hy'
    exact hy'
  have sO7 : Qv ℝ ∞ e1 e1.source := by
    rw [jh4]
    exact fun y hy => (hF y (fEl hy)).contDiffWithinAt
  have sO8 : Qv ℝ ∞ e1.symm e1.target := by
    intro y hy
    have hu := fEl (e1.map_target hy)
    obtain ⟨Ly, hLy⟩ := hFi _ hu
    apply ContDiffAt.contDiffWithinAt
    apply e1.contDiffAt_symm (f₀' := Ly) hy
    · rw [jh4, hLy]
      exact (hF _ hu).differentiableAt (by simp) |>.hasFDerivAt
    · rw [jh4]
      exact hF _ hu
  let e : Qe Plane M := e1.trans (chartAt Plane (f x)).symm
  have hsource : e.source = e1.source := by
    ext y
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy, ?_⟩
      simpa [c, extChartAt_target] using ht (e1.map_source hy)
  have heq : EqOn e f e.source := by
    intro y hy
    change c.symm (F y) = f y
    exact c.left_inv (hUsub (fEl (hsource ▸ hy))).2
  refine ⟨e, ?_, ?_, heq, ?_, ?_⟩
  · rw [hsource, faw]
    exact ⟨(hF x hxU).mem_toOpenPartialHomeomorph_source hd (by simp), hxU⟩
  · rw [hsource]
    exact fEl.trans (fun _ hy => (hUsub hy).1)
  · change Qi (𝓡 2) (𝓡 2) ∞ (c.symm ∘ e1) e.source
    rw [hsource]
    exact (contMDiffOn_extChartAt_symm (I := 𝓡 2) (f x)).comp
      (contMDiffOn_iff_contDiffOn.mpr sO7) (fun y hy => ht (e1.map_source hy))
  · change Qi (𝓡 2) (𝓡 2) ∞ (e1.symm ∘ c) e.target
    apply (contMDiffOn_iff_contDiffOn.mpr sO8).comp
      ((contMDiffOn_extChartAt (I := 𝓡 2) (x := f x)).mono (fun _ hy => hy.1))
    exact fun _ hy => hy.2
end PoincareMT.q6
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem cYa (D : aO g)
    (X Y Z : (x : M) → Qc (𝓡 n) x) {x : M}
    (hY : Qw (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qw (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (D.connection Y x (X x)) (Z x) +
        g.inner x (Y x) (D.connection Z x (X x)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact D.a7t.mvfderiv_inner_eq X hY hZ
theorem glZ (D : aO g)
    (X Y Z : (x : M) → Qc (𝓡 n) x) {x : M}
    (hX : Qw (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qw (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qw (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    2 * g.inner x (D.connection Y x (X x)) (Z x) =
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
      g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
      g.inner x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
      g.inner x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x) := by
  rw [D.cYa X Y Z hY hZ, D.cYa Y Z X hZ hX,
    D.cYa Z X Y hX hY]
  rw [← (D.connection.torsion_eq_zero_iff.mp D.aTg) hX hY,
    ← (D.connection.torsion_eq_zero_iff.mp D.aTg) hX hZ,
    ← (D.connection.torsion_eq_zero_iff.mp D.aTg) hY hZ]
  simp only [map_sub, sub_apply]
  rw [g.symm x (D.connection Z x (Y x)) (X x),
    g.symm x (Z x) (D.connection X x (Y x)),
    g.symm x (D.connection X x (Z x)) (Y x)]
  ring
end PoincareMT.aO
end
section
open Filter Set Metric
open scoped Topology
namespace Poincare.Riemannian.ayY
variable {M : Type*} [MetricSpace M]
def aDP (p : M) (r : ℝ) : Set M :=
  {x | ∀ ray : ℝ → M, a3Q ray → ray 0 = p → -r ≤ aiH ray x}
theorem nQh (p : M) (r : ℝ) :
    IsClosed (aDP p r) := by
  simp only [aDP, ofPred_forall]
  apply isClosed_iInter
  intro ray
  apply isClosed_iInter
  intro acX
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const (dxm acX).continuous
theorem e9o (p : M) (r : ℝ) :
    closedBall p r ⊆ aDP p r := by
  intro x hx ray acX aUc
  have h := nQi acX x
  rw [aUc] at h
  exact (neg_le_neg (mem_closedBall.mp hx)).trans h
theorem sCV (p : M) {r s : ℝ} (hrs : r < s) :
    aDP p r ⊆ interior (aDP p s) := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ball_mem_nhds x (sub_pos.mpr hrs))
  intro y hy ray acX aUc
  have hdist := (dxm acX).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
  have hxy : dist x y < s - r := by simpa only [mem_ball, dist_comm] using hy
  have hbound := hx ray acX aUc
  linarith [le_abs_self (aiH ray x - aiH ray y)]
theorem glH
    {curve : ℝ → M} {a b r : ℝ} {p : M}
    (aUd : ∀ ray : ℝ → M, a3Q ray → ray 0 = p →
      ConcaveOn ℝ (Icc a b) (aiH ray ∘ curve))
    (ha : curve a ∈ aDP p r)
    (hb : curve b ∈ aDP p r) :
    MapsTo curve (Icc a b) (aDP p r) := by
  intro t ht ray acX aUc
  have hab := ht.1.trans ht.2
  exact (le_min (ha ray acX aUc) (hb ray acX aUc)).trans
    ((aUd ray acX aUc).min_le_of_mem_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht)
theorem sCW [ProperSpace M] (p : M) {r : ℝ} (hr : 0 ≤ r)
    (aDQ : ∀ q ∈ aDP p r, ∃ curve : ℝ → M,
      curve 0 = p ∧ curve (dist p q) = q ∧ ces curve (Icc 0 (dist p q)) ∧
        MapsTo curve (Icc 0 (dist p q)) (aDP p r)) :
    Qz (aDP p r) := by
  by_contra hnc
  obtain ⟨ray, acX, aUc, hmem⟩ := jf8
    (nQh p r) hnc aDQ
  have h := hmem (show r + 1 ∈ Ici (0 : ℝ) by simp only [mem_Ici]; linarith)
    ray acX aUc
  rw [sCX acX (by linarith)] at h
  linarith
theorem sCY [ProperSpace M] (aDQ : glI M)
    {p x : M} {c : ℝ} (hx : x ∈ aDP p c)
    {ray : ℝ → M} (acX : a3Q ray) (aUc : ray 0 = p) :
    infDist x (aDP p c)ᶜ ≤ c + aiH ray x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht : 0 ≤ c + aiH ray x + ε := by
    have := hx ray acX aUc
    linarith
  obtain ⟨cGf, e9p, eng, eHM⟩ := kI1 aDQ acX x
  have hy : cGf (c + aiH ray x + ε) ∈ (aDP p c)ᶜ := by
    intro hy
    have hbound := hy ray acX aUc
    rw [eHM _ ht] at hbound
    linarith
  have hd : dist x (cGf (c + aiH ray x + ε)) = c + aiH ray x + ε := by
    simpa only [eng, zero_sub, abs_neg, abs_of_nonneg ht] using e9p le_rfl ht
  exact hd ▸ infDist_le_dist_of_mem hy
theorem kI2 {p x : M} {c r : ℝ}
    (hne : (aDP p c)ᶜ.Nonempty)
    (hbound : ∀ ray : ℝ → M, a3Q ray → ray 0 = p → r ≤ c + aiH ray x) :
    r ≤ infDist x (aDP p c)ᶜ := by
  apply (le_infDist hne).2
  intro y hy
  change ¬ (∀ ray : ℝ → M, a3Q ray → ray 0 = p → -c ≤ aiH ray y) at hy
  push Not at hy
  obtain ⟨ray, acX, aUc, hy⟩ := hy
  have hx := hbound ray acX aUc
  have zO := (dxm acX).le_add_mul x y
  simp only [NNReal.coe_one, one_mul] at zO
  linarith
theorem nQj [ProperSpace M] (aDQ : glI M)
    (p : M) (c : ℝ) (hne : (aDP p c)ᶜ.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) :
    {x ∈ aDP p c | r ≤ infDist x (aDP p c)ᶜ} =
      aDP p (c - r) := by
  ext x
  constructor
  · rintro ⟨hx, hd⟩ ray acX aUc
    have := hd.trans (sCY aDQ hx acX aUc)
    linarith
  · intro hx
    have hbound : ∀ ray : ℝ → M, a3Q ray → ray 0 = p → r ≤ c + aiH ray x := by
      intro ray acX aUc
      have := hx ray acX aUc
      linarith
    refine ⟨?_, kI2 hne hbound⟩
    intro ray acX aUc
    have := hbound ray acX aUc
    linarith
end Poincare.Riemannian.ayY
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace Poincare.ODE.Jacobi
variable {E : Type*} [Qd E] [Qf ℝ E]
theorem sBa (A : E →L[ℝ] E) {c : ℝ} (hc : c ≠ 0)
    (w₀ w₁ : E) (h₀ : A w₀ = 0) (h₁ : A w₁ = c ^ 2 • w₁) (a b : ℝ) :
    aWV (fun _ => A) a b
      (fun t => t • w₀ + (Real.sin (c * t) / c) • w₁)
      (fun t => w₀ + Real.cos (c * t) • w₁) := by
  constructor
  · intro t _
    have hs := ((Real.hasDerivAt_sin (c * t)).comp t
      ((hasDerivAt_id t).const_mul c)).div_const c
    have hs' : Ql (fun s => Real.sin (c * s) / c)
        (Real.cos (c * t)) t := by
      simpa [hc] using hs
    simpa only [Pi.add_def, id_eq, one_smul] using (((hasDerivAt_id t).smul_const w₀).add
      (hs'.smul_const w₁)).hasDerivWithinAt
  · intro t _
    have hs := ((Real.hasDerivAt_cos (c * t)).comp t
      ((hasDerivAt_id t).const_mul c)).smul_const w₁
    have heq : -(Real.sin (c * t) / c * c ^ 2) = -Real.sin (c * t) * (c * 1) := by
      field_simp
    simpa only [Pi.add_def, Function.comp_def, map_add, map_smul, h₀, h₁, smul_zero, zero_add,
      smul_smul, ← neg_smul, heq] using
      ((hasDerivAt_const t w₀).add hs).hasDerivWithinAt
theorem aWV.sBb
    {A : E →L[ℝ] E} {c b : ℝ} (hc : c ≠ 0)
    {w₀ w₁ : E} (h₀ : A w₀ = 0) (h₁ : A w₁ = c ^ 2 • w₁)
    {y v : ℝ → E} (h : aWV (fun _ => A) 0 b y v)
    (hy : y 0 = 0) (hv : v 0 = w₀ + w₁) {t : ℝ} (ht : t ∈ Icc 0 b) :
    y t = t • w₀ + (Real.sin (c * t) / c) • w₁ ∧
      v t = w₀ + Real.cos (c * t) • w₁ := by
  have oq := sBa A hc w₀ w₁ h₀ h₁ 0 b
  have heq := h.fDd.fDe
    (K := ‖cym (fun _ => A) 0‖₊) (fun _ _ => le_rfl)
    oq.fDd (by simp [hy, hv]) ht
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
end Poincare.ODE.Jacobi
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
def aQY (g : RiemannianMetric n M) (γ : ℝ → M) (t : ℝ) (x : M) : ℝ :=
  t - (g.edist (γ t) x).toReal
def aiH (g : RiemannianMetric n M) (γ : ℝ → M) (x : M) : ℝ :=
  ⨆ t : Set.Ici (0 : ℝ), g.aQY γ t x
variable [T3Space M] [Jk M] (g : RiemannianMetric n M)
  {γ : ℝ → M}
omit [T3Space M] [Jk M] in
private theorem ji6
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (s t : ℝ) :
    (g.edist (γ s) (γ t)).toReal = |s - t| := by
  rw [hγ, ENNReal.toReal_ofReal (abs_nonneg _)]
theorem kNB (γ : ℝ → M) (t : ℝ) :
    Qk (g.aQY γ t) :=
  continuous_const.sub (g.aSv (γ t))
theorem sVb (γ : ℝ → M) (t : ℝ) (x y : M) :
    |g.aQY γ t x - g.aQY γ t y| ≤ (g.edist x y).toReal := by
  simpa only [aQY, sub_sub_sub_cancel_left, abs_sub_comm] using
    g.cYB (γ t) x y
theorem nXm
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (x : M) :
    Monotone (fun t => g.aQY γ t x) := by
  intro s t hst
  have h := g.toReal_edist_triangle (γ t) (γ s) x
  rw [g.ji6 hγ, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  dsimp [aQY]
  linarith
theorem nXn
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (t : ℝ) (x : M) : g.aQY γ t x ≤ (g.edist (γ 0) x).toReal := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := g.toReal_edist_triangle (γ 0) x (γ t)
  have hc : g.edist x (γ t) = g.edist (γ t) x := Manifold.riemannianEDist_comm
  rw [g.ji6 hγ, zero_sub, abs_neg, hc] at h
  dsimp [aQY]
  linarith [le_abs_self t]
theorem nXo
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (x : M) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) => g.aQY γ t x) :=
  ⟨(g.edist (γ 0) x).toReal, by
    rintro _ ⟨t, rfl⟩
    exact g.nXn hγ t x⟩
theorem kNC
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {t : ℝ} (ht : 0 ≤ t) (x : M) : g.aQY γ t x ≤ g.aiH γ x :=
  le_ciSup (g.nXo hγ x) ⟨t, ht⟩
theorem ckk
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (x : M) :
    Tendsto (fun t => g.aQY γ t x) atTop (𝓝 (g.aiH γ x)) :=
  tendsto_comp_val_Ici_atTop.mp
    (tendsto_atTop_ciSup ((g.nXm hγ x).comp (Subtype.mono_coe _))
      (g.nXo hγ x))
theorem gnM
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (x y : M) :
    |g.aiH γ x - g.aiH γ y| ≤ (g.edist x y).toReal :=
  le_of_tendsto ((g.ckk hγ x).sub
    (g.ckk hγ y) |>.abs)
    (Eventually.of_forall fun t => g.sVb γ t x y)
theorem gnL
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    Qk (g.aiH γ) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jf M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := EMetricSpace.toMetricSpace (g.edist_ne_top)
  have zO : Jg 1 (g.aiH γ) := LipschitzWith.mk_one fun x y => by
    rw [Real.dist_eq, dist_edist]
    exact g.gnM hγ x y
  exact zO.continuous
theorem faO
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (s : ℝ) :
    g.aiH γ (γ s) = s := by
  apply tendsto_nhds_unique (g.ckk hγ (γ s))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  dsimp [aQY]
  rw [g.ji6 hγ, abs_of_nonneg (sub_nonneg.mpr ht)]
  ring
omit [T3Space M] [Jk M] in
theorem eoa
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∀ s t : ℝ, g.edist (γ (-s)) (γ (-t)) = ENNReal.ofReal |s - t| := by
  intro s t
  rw [hγ, neg_sub_neg, abs_sub_comm]
theorem sVc
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (x : M) :
    g.aiH γ x + g.aiH (fun t => γ (-t)) x ≤ 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_of_tendsto ((g.ckk hγ x).add
    (g.ckk (g.eoa hγ) x))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h := g.toReal_edist_triangle (γ t) x (γ (-t))
  have hc : g.edist x (γ (-t)) = g.edist (γ (-t)) x :=
    Manifold.riemannianEDist_comm
  rw [g.ji6 hγ, sub_neg_eq_add, abs_of_nonneg (by linarith), hc] at h
  dsimp [aQY]
  linarith
theorem sVd
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) (s : ℝ) :
    g.aiH γ (γ s) + g.aiH (fun t => γ (-t)) (γ s) = 0 := by
  have hr := g.faO (g.eoa hγ) (-s)
  simpa [g.faO hγ s] using congrArg (fun r => s + r) hr
end PoincareMT.RiemannianMetric
end
end
section
open Set MeasureTheory Poincare.bRN Poincare.EuclideanSpace
open scoped ENNReal
namespace PoincareMT.RiemannianMetric
theorem sWx {n : ℕ}
    {s : Set (Qa ℝ (Fin n))} {t : Set ℝ}
    {ρ : Qa ℝ (Fin n) → ℝ≥0∞}
    (hρ : AEMeasurable ρ (volume.restrict s)) :
    (∫⁻ x in eoc n '' (t ×ˢ s), ρ (aYw x)) =
      (∫⁻ y in s, ρ y) * volume t := by
  rw [← (kNU n).setLIntegral_comp_emb
    (eoc n).measurableEmbedding]
  simp only [sWF, kFr]
  change (∫⁻ z in t ×ˢ s, ρ z.2 ∂volume.prod volume) = _
  rw [← Measure.prod_restrict, lintegral_prod _ hρ.comp_snd]
  simp only [lintegral_const, Measure.restrict_apply_univ]
theorem sWy
    {X Y : Type*} [Qb X] [SecondCountableTopology X]
    [Qx X] [Ji X] [Qx Y]
    (μ : Measure (X × Y)) (ν : Measure X) (ξ : Measure Y)
    [SigmaFinite ν] [SigmaFinite ξ]
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hcover : ∀ x, x ∈ U x)
    (hlocal : ∀ x s t, MeasurableSet s → MeasurableSet t → s ⊆ U x →
      μ (s ×ˢ t) = ν s * ξ t) : μ = ν.prod ξ := by
  obtain ⟨C, hC, hCU⟩ := isLindelof_univ.elim_countable_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hcover x⟩)
  apply Measure.ext_of_biUnion_eq_univ hC
    (s := fun x => U x ×ˢ (univ : Set Y))
  · apply eq_univ_of_forall
    intro z
    obtain ⟨x, hxC, hx⟩ := mem_iUnion₂.mp (hCU (mem_univ z.1))
    exact mem_iUnion₂.mpr ⟨x, hxC, hx, mem_univ z.2⟩
  · intro x _
    rw [← Measure.restrict_prod_eq_prod_univ]
    symm
    apply Measure.prod_eq
    intro s t hs ht
    rw [Measure.restrict_apply (hs.prod ht),
      show (s ×ˢ t) ∩ (U x ×ˢ univ) = (s ∩ U x) ×ˢ t by
        ext z; simp [and_assoc, and_comm, and_left_comm],
      hlocal x (s ∩ U x) t (hs.inter (hU x).measurableSet) ht inter_subset_right,
      Measure.restrict_apply hs]
end PoincareMT.RiemannianMetric
end
section
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
theorem jlk (N : vE) (f : Plane →ᵃ[ℝ] ℝ)
    (hN : N.aFJ f) (r : ℝ) : N.aFJ (r • f) := by
  intro t ht
  rcases hN t ht with hp | hn
  · rcases le_total 0 r with hr | hr
    · exact Or.inl (fun v hv => mul_nonneg hr (hp v hv))
    · exact Or.inr (fun v hv => mul_nonpos_of_nonpos_of_nonneg hr (hp v hv))
  · rcases le_total 0 r with hr | hr
    · exact Or.inr (fun v hv => mul_nonpos_of_nonneg_of_nonpos hr (hn v hv))
    · exact Or.inl (fun v hv => mul_nonneg_of_nonpos_of_nonpos hr (hn v hv))
end PoincareMT.Topology.Surface
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
noncomputable abbrev gI (n : ℕ) := (𝓡∂ 1).prod (𝓡 n)
abbrev ahC (n : ℕ) :=
  Qa ℝ (Fin 1) × Qa ℝ (Fin n)
noncomputable def bUp {n : ℕ} {X : Type u} [Qb X]
    [Qg (ModelProd (Jb 1) (Qa ℝ (Fin n))) X]
    (time : X → ℝ) (p : X) : Submodule ℝ (Qc (gI n) p) :=
  (mfderiv (gI n) 𝓘(ℝ) time p).toLinearMap.ker
abbrev bes {X : Type u} (time : X → ℝ) (t : ℝ) :=
  {p : X // time p = t}
structure ald (n : ℕ) (X : Type u) [Qb X]
    (time : X → ℝ) (I : mO) where
  chartedSpace : Qg
    (ModelProd (Jb 1) (Qa ℝ (Fin n))) X
  isManifold : Qj (gI n) ∞ X
  t2Space : T2Space X
  t3Space : T3Space X
  abd : SecondCountableTopology X
  bdJ : Qo (gI n) 𝓘(ℝ) ∞ time
  ct9 : Set.range time = I.domain
  aBy : (gI n).boundary X = {p | time p ∈ frontier I.domain}
  ajt : ∀ p : X, Qc (gI n) p
  b1a : Qo (gI n)
    ((gI n).prod 𝓘(ℝ, ahC n)) ∞
    (fun p : X ↦ Bundle.TotalSpace.mk' (ahC n)
      (E := (Qc (gI n) : X → Type _)) p (ajt p))
  ajt_normalized : ∀ p,
    mfderiv (gI n) 𝓘(ℝ) time p (ajt p) = 1
  gNb : Qb
    (Bundle.TotalSpace (Qa ℝ (Fin n)) (fun p ↦ bUp (n := n) time p))
  gNc : FiberBundle (Qa ℝ (Fin n))
    (fun p ↦ bUp (n := n) time p)
  gNd : VectorBundle ℝ (Qa ℝ (Fin n))
    (fun p ↦ bUp (n := n) time p)
  gNe : ContMDiffVectorBundle ∞ (Qa ℝ (Fin n))
    (fun p ↦ bUp (n := n) time p) (gI n)
  dR9 :
    Qo ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n))
        (fun p ↦ bUp (n := n) time p) ↦
        Bundle.TotalSpace.mk' (ahC n)
          (E := (Qc (gI n) : X → Type _)) v.proj v.2.val)
  aou : ∀ p, Qc (gI n) p →L[ℝ]
    bUp (n := n) time p
  cRj : ∀ p v,
    (aou p v).val =
      v - (show ℝ from mfderiv (gI n) 𝓘(ℝ) time p v) • ajt p
  bIL : ∀ p (v : bUp (n := n) time p),
    aou p v.val = v
  eON : ∀ p v,
    v = (show ℝ from mfderiv (gI n) 𝓘(ℝ) time p v) • ajt p +
      (aou p v).val
  b5W :
    Qo ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : TangentBundle (gI n) X ↦
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := fun p ↦ bUp (n := n) time p) v.proj
          (aou v.proj v.2))
  metric : Bundle.ContMDiffRiemannianMetric (gI n) ∞
    (Qa ℝ (Fin n)) (fun p ↦ bUp (n := n) time p)
namespace ald
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
abbrev Point (_F : ald n X time I) := X
instance aaG (F : ald n X time I) :
    Qg (ModelProd (Jb 1) (Qa ℝ (Fin n))) F.Point :=
  F.chartedSpace
instance (F : ald n X time I) :
    Qj (gI n) ∞ F.Point := F.isManifold
instance l6 (F : ald n X time I) : T2Space F.Point := F.t2Space
instance p9 (F : ald n X time I) : T3Space F.Point := F.t3Space
instance w5 (F : ald n X time I) :
    SecondCountableTopology F.Point := F.abd
def rW (F : ald n X time I) : F.Point → ℝ := time
noncomputable abbrev Horizontal (F : ald n X time I)
    (p : F.Point) : Type := bUp (n := n) F.rW p
instance (F : ald n X time I) : Qb
    (Bundle.TotalSpace (Qa ℝ (Fin n)) F.Horizontal) := F.gNb
instance (F : ald n X time I) :
    FiberBundle (Qa ℝ (Fin n)) F.Horizontal := F.gNc
instance (F : ald n X time I) :
    VectorBundle ℝ (Qa ℝ (Fin n)) F.Horizontal := F.gNd
instance (F : ald n X time I) :
    ContMDiffVectorBundle ∞ (Qa ℝ (Fin n)) F.Horizontal (gI n) :=
  F.gNe
noncomputable abbrev q8 (F : ald n X time I) :
    Bundle.ContMDiffRiemannianMetric (B := F.Point) (gI n) ∞
      (Qa ℝ (Fin n)) F.Horizontal := F.metric
abbrev Slice (F : ald n X time I) (t : ℝ) :=
  bes F.rW t
end ald
end PoincareMT
end
attribute [-instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
section
open Set
namespace PoincareMT
theorem gxf
    (I : mO) (t : I.domain) :
    UniqueDiffWithinAt ℝ I.domain (t : ℝ) := by
  obtain ⟨a, ha, b, hb, hab⟩ := I.nontrivial
  rcases lt_or_gt_of_ne hab with hab' | hba
  · let m : ℝ := (a + b) / 2
    have hm : m ∈ Set.Ioo a b := by
      dsimp [m]
      constructor <;> linarith
    have hsubset : Set.Ioo a b ⊆ I.domain :=
      Ioo_subset_Icc_self.trans (I.ordConnected.out ha hb)
    have hinterior : (interior I.domain).Nonempty := by
      refine ⟨m, (mem_interior_iff_mem_nhds).2 ?_⟩
      exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hm) hsubset
    exact uniqueDiffWithinAt_convex I.ordConnected.convex hinterior
      (subset_closure t.property)
  · let m : ℝ := (b + a) / 2
    have hm : m ∈ Set.Ioo b a := by
      dsimp [m]
      constructor <;> linarith
    have hsubset : Set.Ioo b a ⊆ I.domain :=
      Ioo_subset_Icc_self.trans (I.ordConnected.out hb ha)
    have hinterior : (interior I.domain).Nonempty := by
      refine ⟨m, (mem_interior_iff_mem_nhds).2 ?_⟩
      exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hm) hsubset
    exact uniqueDiffWithinAt_convex I.ordConnected.convex hinterior
      (subset_closure t.property)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
structure gNk (I : mO) where
  left : ℝ
  right : ℝ
  lt : left < right
  segment_subset : Icc left right ⊆ I.domain
  window : Set ℝ
  gNi : IsOpen window
  bwm : window ∩ I.domain ⊆ Icc left right
theorem qls (I : mO) (t : I.domain) :
    ∃ D : gNk I, t.val ∈ D.window := by
  obtain ⟨a, b, hab, _, hsub, hmem⟩ := zqh I t.property
  obtain ⟨U, hU, htU, hUsub⟩ := mem_nhdsWithin.mp hmem
  exact ⟨⟨a, b, hab, hsub, U, hU, hUsub⟩, htU⟩
namespace gNk
variable {I : mO} (D : gNk I)
noncomputable def toSegment : Qe I.domain (Icc D.left D.right) where
  toFun t := projIcc D.left D.right D.lt.le t.val
  invFun t := ⟨t.val, D.segment_subset t.property⟩
  source := {t | t.val ∈ D.window}
  target := {t | t.val ∈ D.window}
  map_source' := by
    intro t ht
    change (projIcc D.left D.right D.lt.le t.val).val ∈ D.window
    rw [projIcc_of_mem D.lt.le (D.bwm ⟨ht, t.property⟩)]
    exact ht
  map_target' := fun _ ht ↦ ht
  left_inv' := by
    intro t ht
    apply Subtype.ext
    change (projIcc D.left D.right D.lt.le t.val).val = t.val
    rw [projIcc_of_mem D.lt.le (D.bwm ⟨ht, t.property⟩)]
  right_inv' := by
    intro t _
    exact projIcc_of_mem D.lt.le t.property
  open_source := D.gNi.preimage continuous_subtype_val
  open_target := D.gNi.preimage continuous_subtype_val
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop
theorem toSegment_val {t : I.domain} (ht : t.val ∈ D.window) :
    (D.toSegment t).val = t.val := by
  change (projIcc D.left D.right D.lt.le t.val).val = t.val
  rw [projIcc_of_mem D.lt.le (D.bwm ⟨ht, t.property⟩)]
end gNk
noncomputable def deQ (I : mO) (t : I.domain) :
    gNk I :=
  Classical.choose (qls I t)
theorem gNj (I : mO) (t : I.domain) :
    t.val ∈ (deQ I t).window :=
  Classical.choose_spec (qls I t)
noncomputable def fqp (I : mO) (t : I.domain) :
    Qe I.domain (Jb 1) :=
  let D := deQ I t
  letI : Fact (D.left < D.right) := ⟨D.lt⟩
  D.toSegment.trans (chartAt (Jb 1) (D.toSegment t))
theorem zqi (I : mO) (t : I.domain) :
    t ∈ (fqp I t).source := by
  let : Fact ((deQ I t).left < (deQ I t).right) :=
    ⟨(deQ I t).lt⟩
  refine ⟨gNj I t, ?_⟩
  exact mem_chart_source _ _
noncomputable abbrev aAo (I : mO) :
    Qg (Jb 1) I.domain where
  atlas := Set.range (fqp I)
  chartAt := fqp I
  mem_chart_source := zqi I
  chart_mem_atlas := fun t ↦ Set.mem_range_self t
theorem zqj {I : mO}
    (D E : gNk I) :
    letI : Fact (D.left < D.right) := ⟨D.lt⟩
    letI : Fact (E.left < E.right) := ⟨E.lt⟩
    Qi (𝓡∂ 1) (𝓡∂ 1) ∞ (E.toSegment ∘ D.toSegment.symm)
      (D.toSegment.target ∩ D.toSegment.symm ⁻¹' E.toSegment.source) := by
  let : Fact (D.left < D.right) := ⟨D.lt⟩
  let : Fact (E.left < E.right) := ⟨E.lt⟩
  apply contMDiffOn_projIcc.comp contMDiff_subtypeVal_Icc.contMDiffOn
  intro t ht
  exact E.bwm ⟨ht.2, D.segment_subset t.property⟩
theorem zqk (I : mO) (p q : I.domain) :
    Qi (𝓡∂ 1) (𝓡∂ 1) ∞
      ((fqp I p).symm.trans (fqp I q))
      ((fqp I p).symm.trans (fqp I q)).source := by
  let D := deQ I p
  let E := deQ I q
  let : Fact (D.left < D.right) := ⟨D.lt⟩
  let : Fact (E.left < E.right) := ⟨E.lt⟩
  let c := chartAt (Jb 1) (D.toSegment p)
  let d := chartAt (Jb 1) (E.toSegment q)
  have hc : Qi (𝓡∂ 1) (𝓡∂ 1) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hd : Qi (𝓡∂ 1) (𝓡∂ 1) ∞ d d.source := contMDiffOn_chart
  apply (hd.comp' ((zqj D E).comp' hc)).mono
  dsimp [fqp, D, E, c, d]
  mfld_set_tac
theorem f2p (I : mO) :
    letI := aAo I
    Qj (𝓡∂ 1) ∞ I.domain := by
  let := aAo I
  apply isManifold_of_contDiffOn
  rintro e e' ⟨p, rfl⟩ ⟨q, rfl⟩
  rw [← contMDiffOn_iff_contDiffOn]
  apply (𝓡∂ 1).contMDiff.comp_contMDiffOn
  exact (zqk I p q).comp
    ((𝓡∂ 1).contMDiffOn_symm.mono inter_subset_right) inter_subset_left
theorem mnU (I : mO) :
    letI := aAo I
    Qo (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : I.domain → ℝ) := by
  let := aAo I
  intro t
  let D := deQ I t
  let : Fact (D.left < D.right) := ⟨D.lt⟩
  apply contMDiffAt_iff.mpr
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  exact (contMDiffAt_iff.mp
    (contMDiff_subtypeVal_Icc (n := ∞) (D.toSegment t))).2
theorem zqg (I : mO) :
    letI := aAo I
    (𝓡∂ 1).boundary I.domain = {t : I.domain | t.val ∈ frontier I.domain} := by
  let := aAo I
  ext t
  let D := deQ I t
  let : Fact (D.left < D.right) := ⟨D.lt⟩
  have ko : t.val ∈ D.window := gNj I t
  have zql : t.val ∈ Icc D.left D.right := D.bwm ⟨ko, t.property⟩
  have acP : I.domain =ᶠ[𝓝 t.val] Icc D.left D.right := by
    filter_upwards [D.gNi.mem_nhds ko] with s hs
    exact propext ⟨fun h ↦ D.bwm ⟨hs, h⟩, fun h ↦ D.segment_subset h⟩
  have cW : t.val ∈ frontier I.domain ↔ t.val ∈ frontier (Icc D.left D.right) := by
    rw [mem_frontier_iff_notMem_interior t.property, mem_frontier_iff_notMem_interior zql,
      acP.mem_interior_iff]
  change (D.toSegment t ∈ (𝓡∂ 1).boundary (Icc D.left D.right)) ↔
    t.val ∈ frontier I.domain
  rw [cW, boundary_Icc, frontier_Icc D.lt.le]
  simp only [mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
    D.toSegment_val ko, Icc.coe_bot, Icc.coe_top]
end Poincare.l9.Realization
end
section
open Set Filter
open scoped Topology
open PoincareMT
namespace Poincare.l9.Realization
theorem zqn (I : mO) (t : I.domain)
    {U : Set I.domain} (hU : U ∈ 𝓝 t) :
    ∃ J : mO, ∃ h : J.domain ⊆ I.domain,
      t.val ∈ J.domain ∧ {s : I.domain | s.val ∈ J.domain} ∈ 𝓝 t ∧
        ∀ s : J.domain, (⟨s.val, h s.property⟩ : I.domain) ∈ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let S : Set ℝ := I.domain ∩ Metric.ball t.val r
  have htS : t.val ∈ S := ⟨t.property, Metric.mem_ball_self hr⟩
  have hacc : AccPt t.val (𝓟 S) :=
    ((exE I t.val t.property).inter (Metric.ball_mem_nhds _ hr)).accPt
  obtain ⟨s, hs, hst⟩ := accPt_iff_nhds.mp hacc univ univ_mem
  let J : mO := {
    domain := S
    ordConnected := ((gKH I).inter (convex_ball _ _)).ordConnected
    nontrivial := ⟨s, hs.2, t.val, htS, hst⟩
  }
  refine ⟨J, inter_subset_left, htS, ?_, ?_⟩
  · have he : {s : I.domain | s.val ∈ J.domain} = Metric.ball t r := by
      ext s
      change (s.val ∈ I.domain ∧ dist s.val t.val < r) ↔ dist s t < r
      simp only [s.property, true_and, Subtype.dist_eq]
    rw [he]
    exact Metric.ball_mem_nhds t hr
  · intro s
    apply hrU
    exact s.property.2
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
noncomputable def edq (p : M) :
    Qe (byu (n := n) p) M := by
  letI : Nonempty (byu (n := n) p) :=
    ⟨⟨chartAt (Qa ℝ (Fin n)) p p, mem_chart_target _ p⟩⟩
  exact (mbd p).toOpenPartialHomeomorph (aQI p)
theorem jYx (p : M) :
    (edq (n := n) p).target =
      (chartAt (Qa ℝ (Fin n)) p).source := by
  let c := chartAt (Qa ℝ (Fin n)) p
  rw [edq, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact c.map_target y.property
  · intro hx
    exact ⟨⟨c x, c.map_source hx⟩, c.left_inv hx⟩
theorem zqS (p x : M)
    (hx : x ∈ (edq (n := n) p).target) :
    ((edq p).symm x).val = chartAt (Qa ℝ (Fin n)) p x := by
  let e := edq (n := n) p
  let c := chartAt (Qa ℝ (Fin n)) p
  have h := congrArg c (e.right_inv hx)
  change c (c.symm (e.symm x).val) = c x at h
  rw [c.right_inv (e.symm x).property] at h
  exact h
theorem l9l [Qj (𝓡 n) ∞ M] (p : M) :
    Qi (𝓡 n) (𝓡 n) ∞ (edq (n := n) p).symm
      (edq (n := n) p).target := by
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff (byu p) _ _ x).mp
  have hc : Qi (𝓡 n) (𝓡 n) ∞ (chartAt (Qa ℝ (Fin n)) p)
      (edq (n := n) p).target := by
    rw [jYx]
    exact contMDiffOn_chart
  apply (hc x hx).congr_of_mem _ hx
  intro y hy
  exact zqS (n := n) p y hy
end Poincare.l9.Realization
end
section
open scoped Topology
universe u
namespace PoincareMT
structure qmi {n : ℕ} {X : Type u} [Qb X]
    (A : apE n X) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) where
  atlas : apE n X
  asE : atlas.time = fun p ↦ afw Q a (A.time p)
  aPg : atlas.interval = alD Q hQ a A.interval
  eX1 : atlas.alS = A.alS
  qmn : ∀ b : A.alS,
    (atlas.box (cast eX1.symm b)).interval =
      alD Q hQ a (A.box b).interval
  qmp : ∀ b : A.alS,
    (atlas.box (cast eX1.symm b)).wA = (A.box b).wA
  qmq : ∀ (b : A.alS) (t : (A.box b).interval.domain)
    (x : (A.box b).wA),
    (atlas.box (cast eX1.symm b)).tol9
      (⟨afw Q a t.val, by
        rw [qmn b]
        exact (cmD Q hQ a
          (A.box b).interval t.val).2 t.property⟩,
       ⟨x.val, by rw [qmp b]; exact x.property⟩) =
      (A.box b).tol9 (t, x)
  ahN : ∀ (b : A.alS) (t : ℝ) (x v w : Qa ℝ (Fin n)),
    (atlas.box (cast eX1.symm b)).metric (t, x) v w =
      Q * (A.box b).metric (am6 Q a t, x) v w
  zsI : ∀ (b c : A.alS) (t : ℝ)
    (x y : Qa ℝ (Fin n))
    (θ : eWo (A.box b) (A.box c) t x y),
    ∃ θ' : eWo
        (atlas.box (cast eX1.symm b))
        (atlas.box (cast eX1.symm c)) (afw Q a t) x y,
      θ'.a9n = θ.a9n ∧
      θ'.interval = alD Q hQ a θ.interval
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT
noncomputable def mof (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) : I.domain → (alD Q hQ a I).domain :=
  fun t ↦ ⟨afw Q a t.val,
    (cmD Q hQ a I t.val).2 t.property⟩
noncomputable def j0E (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) : (alD Q hQ a I).domain → I.domain :=
  fun s ↦ ⟨am6 Q a s.val,
    (a4i Q hQ a I s.val).1 s.property⟩
@[simp]
theorem afub (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) (t : I.domain) :
    (mof Q hQ a I t).val = afw Q a t.val := rfl
@[simp]
theorem afuc (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) (s : (alD Q hQ a I).domain) :
    (j0E Q hQ a I s).val = am6 Q a s.val := rfl
theorem cRX (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I J : mO) (h : I.domain ⊆ J.domain) :
    (alD Q hQ a I).domain ⊆ (alD Q hQ a J).domain :=
  Set.image_mono h
structure gNo (T : a83)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) where
  diffeomorph : ∀ I : mO,
    Qq (𝓡∂ 1) (𝓡∂ 1) (T.interval I).Point
      (T.interval (alD Q hQ a I)).Point ∞
  ew2 : ∀ (I : mO) (t : (T.interval I).Point),
    diffeomorph I t = mof Q hQ a I t
  inverse_eq : ∀ (I : mO)
    (s : (T.interval (alD Q hQ a I)).Point),
    (diffeomorph I).symm s = j0E Q hQ a I s
  derivative : ∀ (I : mO) (t : (T.interval I).Point),
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (diffeomorph I) t ((T.interval I).apD t) =
      Q • (T.interval (alD Q hQ a I)).apD (diffeomorph I t)
  ijG : ∀ (I : mO)
    (s : (T.interval (alD Q hQ a I)).Point),
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (diffeomorph I).symm s
      ((T.interval (alD Q hQ a I)).apD s) =
        (1 / Q : ℝ) • (T.interval I).apD ((diffeomorph I).symm s)
namespace gNo
end gNo
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
open PoincareMT.Homothety
namespace PoincareMT.aNR
noncomputable def j4W {I : mO}
    (D : ayA I) (p : D.Point) : ℝ → Qa ℝ (Fin 1) :=
  Function.extend (Subtype.val : D.Point → ℝ) (extChartAt (𝓡∂ 1) p) 0
theorem fQo {I : mO}
    (D : ayA I) (p x : D.Point) :
    j4W D p (x : ℝ) = extChartAt (𝓡∂ 1) p x :=
  Subtype.val_injective.extend_apply _ _ _
theorem lvs {I : mO}
    (D : ayA I) (p : D.Point) :
    Qv ℝ ∞ (j4W D p)
      ((Subtype.val : D.Point → ℝ) '' (extChartAt (𝓡∂ 1) p).source) := by
  let : Qg (Jb 1) D.Point := D.chartedSpace
  let : Qj (𝓡∂ 1) ∞ D.Point := D.isManifold
  let e := extChartAt (𝓡∂ 1) p
  let f : Qa ℝ (Fin 1) → ℝ := fun y ↦ (e.symm y : ℝ)
  have hf : Qv ℝ ∞ f e.target :=
    (D.aBh.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  have hg : Qm (j4W D p)
      ((Subtype.val : D.Point → ℝ) '' e.source) := by
    apply Topology.IsInducing.continuousOn_image_iff
      (Topology.IsEmbedding.subtypeVal.isInducing) |>.mpr
    simpa only [Function.comp_def, fQo] using
      (continuousOn_extChartAt (I := 𝓡∂ 1) p)
  apply s6D hf (uniqueDiffOn_extChartAt_target p) hg
  · rintro _ ⟨x, hx, rfl⟩
    rw [fQo]
    exact e.map_source hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [fQo]
    change (e.symm (e x) : ℝ) = (x : ℝ)
    rw [e.left_inv hx]
  · rintro _ ⟨x, hx, rfl⟩
    rw [fQo]
    have hy : e x ∈ e.target := e.map_source hx
    have hu := (uniqueDiffOn_extChartAt_target p (e x) hy).uniqueMDiffWithinAt
    have hi : Qw (𝓡∂ 1) 𝓘(ℝ)
        (Subtype.val : D.Point → ℝ) (e.symm (e x)) :=
      D.aBh.mdifferentiable (by simp) _
    have he := (mdifferentiableWithinAt_extChartAt_symm hy).mono
      (extChartAt_target_subset_range p)
    have hcomp := mfderiv_comp_mfderivWithin (e x) hi he hu
    rw [mfderivWithin_eq_fderivWithin] at hcomp
    change fderivWithin ℝ f e.target (e x) = _ at hcomp
    change (fderivWithin ℝ f e.target (e x)).IsInvertible
    rw [hcomp, ← D.dQ3]
    apply ContinuousLinearMap.IsInvertible.comp
    · exact ⟨D.aWs _, rfl⟩
    · have hmono := (mdifferentiableWithinAt_extChartAt_symm hy).mfderivWithin_mono
        hu (extChartAt_target_subset_range p)
      rw [hmono]
      exact isInvertible_mfderivWithin_extChartAt_symm hy
theorem qmr {I J : mO}
    (D : ayA I) (E : ayA J)
    (f : D.Point → E.Point)
    (hf : Qo (𝓡∂ 1) 𝓘(ℝ) ∞ (fun x ↦ (f x : ℝ))) :
    Qo (𝓡∂ 1) (𝓡∂ 1) ∞ f := by
  have hc : Qk f :=
    Topology.IsEmbedding.subtypeVal.continuous_iff.mpr hf.continuous
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨hc.continuousAt, ?_⟩
  let e := extChartAt (𝓡∂ 1) (f x)
  have hU : f ⁻¹' e.source ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  have hcomp : Qi (𝓡∂ 1) 𝓘(ℝ, Qa ℝ (Fin 1)) ∞
      (fun y ↦ j4W E (f x) (f y : ℝ)) (f ⁻¹' e.source) :=
    (lvs E (f x)).contMDiffOn.comp hf.contMDiffOn
      (fun y hy ↦ ⟨f y, hy, rfl⟩)
  have hpoint := (hcomp x (mem_extChartAt_source (f x))).contMDiffAt hU
  simpa only [Function.comp_def, fQo] using hpoint
end PoincareMT.aNR
end
section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Poincare.MeasureTheory.eKe
universe u
theorem n8a
    (n : ℕ) (A B c : ℝ) (hn : 0 < n) (hA : 1 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) [MetricSpace X] [Qx X] [Ji X]
        (μ : Measure X),
        (∀ x : X, ∀ r > 0, 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) →
        (∀ x : X, ∀ r R : ℝ, 0 < r → r ≤ R →
          μ.real (Metric.ball x R) ≤
            A * (R / r) ^ n * Real.exp (B * R) * μ.real (Metric.ball x r)) →
        ∀ (x : X) (t : ℝ), 0 < t → t ≤ 1 →
        ∀ h : X → ℝ, Measurable h → (∀ y, 0 ≤ h y) →
          (∀ y, h y ≤ A / μ.real (Metric.ball x (Real.sqrt t)) *
            Real.exp (-dist x y ^ 2 / (c * t))) →
          Integrable h μ ∧ Integrable (fun y ↦ dist x y * h y) μ ∧
            (∫ y, dist x y * h y ∂μ) ≤ C * Real.sqrt t := by
  let C := A ^ 2 * ∑' j : ℕ, ((j : ℝ) + 1) ^ (n + 1) *
    Real.exp (B * ((j : ℝ) + 1) - (j : ℝ) ^ 2 / c)
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hC : 0 < C := mul_pos (sq_pos_of_pos hA0) (aeMt (n + 1) B hc)
  refine ⟨C, hC, ?_⟩
  intro X _ _ _ μ ahJ hgrowth x t ht ht1 h hm hnonneg afr
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.2 ht
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht.le
  have hball : 0 < μ.real (Metric.ball x r) :=
    ENNReal.toReal_pos (ahJ x r hr).1.ne' (ahJ x r hr).2.ne
  have hfin : ∀ R > 0, μ (Metric.ball x R) < ⊤ := fun R hR ↦ (ahJ x R hR).2
  have hg0 := sjv μ x n 0 hA0.le hB hc hr hr1 hball hfin
    (fun R hR ↦ hgrowth x r R hr hR) (nIL (n + 0) B hc)
    hm.aestronglyMeasurable (fun y ↦ by
      simpa only [pow_zero, one_mul, hr2, Real.norm_of_nonneg (hnonneg y)] using afr y)
  have hdist : Measurable (fun y : X ↦ dist x y) :=
    (continuous_const.dist continuous_id).measurable
  have hprod : ∀ y, 0 ≤ dist x y * h y := fun y ↦ mul_nonneg dist_nonneg (hnonneg y)
  have hg1 := sjv μ x n 1 hA0.le hB hc hr hr1 hball hfin
    (fun R hR ↦ hgrowth x r R hr hR) (nIL (n + 1) B hc)
    (hdist.mul hm).aestronglyMeasurable (fun y ↦ by
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (hprod y), pow_one, hr2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (afr y) dist_nonneg)
  refine ⟨hg0.1, hg1.1, ?_⟩
  simpa only [Pi.mul_apply, Real.norm_of_nonneg (hprod _), pow_one] using hg1.2
theorem tjO
    (n : ℕ) (A B c : ℝ) (hn : 0 < n) (hA : 1 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    {X : Type u} [MetricSpace X] [Qx X] [Ji X]
    (μ : Measure X)
    (ahJ : ∀ x : X, ∀ r > 0,
      0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤)
    (hgrowth : ∀ x : X, ∀ r R : ℝ, 0 < r → r ≤ R →
      μ.real (Metric.ball x R) ≤
        A * (R / r) ^ n * Real.exp (B * R) * μ.real (Metric.ball x r))
    (H : ℝ → X → X → ℝ)
    (hH : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : X,
      Measurable (H t x) ∧ (∀ y, 0 ≤ H t x y) ∧
        (∀ y, H t x y ≤ A / μ.real (Metric.ball x (Real.sqrt t)) *
          Real.exp (-dist x y ^ 2 / (c * t)))) :
    TendstoUniformly (fun t x ↦ ∫ y, dist x y * H t x y ∂μ)
      (fun _ ↦ 0) (𝓝[>] 0) := by
  obtain ⟨C, hC, hbound⟩ := n8a.{u} n A B c hn hA hB hc
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun t : ℝ ↦ C * Real.sqrt t) (𝓝[>] 0) (𝓝 (C * Real.sqrt 0)))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin),
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 from
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with t ht ht0 ht1
  intro x
  obtain ⟨hm, hn0, hg⟩ := hH t ht0 ht1.le x
  have hi := (hbound X μ ahJ hgrowth x t ht0 ht1.le (H t x) hm hn0 hg).2.2
  have hi0 : 0 ≤ ∫ y, dist x y * H t x y ∂μ :=
    integral_nonneg (fun y ↦ mul_nonneg dist_nonneg (hn0 y))
  simpa only [dist_zero_left, Real.norm_of_nonneg hi0] using hi.trans_lt ht
end Poincare.MeasureTheory.eKe
end
section
open Set Metric
open scoped Topology
universe u v
namespace Poincare.Topology
noncomputable section
open _root_.Topology.RelCWComplex
theorem i8v
    {X : Type u} [Qb X] [T2Space X]
    {Y : Type v} [Qb Y]
    (C D : Set X) [_root_.Topology.RelCWComplex C D] (m : Nat)
    (f : C(↥(skeletonLT C m), Y))
    (G : cell C m → C(closedBall (0 : Fin m → ℝ) 1, Y))
    (hG : ∀ (j : cell C m) (z : sphere (0 : Fin m → ℝ) 1),
      G j ⟨z.val, sphere_subset_closedBall z.property⟩ =
        f ⟨map m j z, cellFrontier_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩) :
    ∃ F : C(↥(skeletonLT C (m + 1)), Y),
      (∀ x : ↥(skeletonLT C m), F ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩ = f x) ∧
      (∀ (j : cell C m) (z : closedBall (0 : Fin m → ℝ) 1),
        F ⟨map m j z, closedCell_subset_skeletonLT m j ⟨z, z.property, rfl⟩⟩ = G j z) := by
  classical
  let A := skeletonLT C m
  let B := skeletonLT C (m + 1)
  have hAB : (A : Set X) ⊆ B := skeletonLT_mono (by norm_num)
  have hnew (x : B) (hx : x.val ∉ A) :
      ∃ (j : cell C m) (z : ball (0 : Fin m → ℝ) 1), map m j z = x.val := by
    rcases mem_skeletonLT_iff.mp x.property with hD | ⟨k, hk, j, hxj⟩
    · exact (hx (A.base_subset hD)).elim
    · have hkm : k < m + 1 := by exact_mod_cast hk
      by_cases hlt : k < m
      · apply (hx ?_).elim
        exact mem_skeletonLT_iff.mpr (Or.inr ⟨k, by exact_mod_cast hlt, j, hxj⟩)
      · have heq : k = m := by omega
        subst k
        obtain ⟨z, hz, hzx⟩ := hxj
        exact ⟨j, ⟨z, hz⟩, hzx⟩
  choose nwv g2h jU using hnew
  let g (x : B) : Y :=
    if hx : x.val ∈ A then f ⟨x.val, hx⟩ else
      G (nwv x hx) ⟨(g2h x hx).val, ball_subset_closedBall (g2h x hx).property⟩
  have bMI (x : A) : g ⟨x.val, hAB x.property⟩ = f x := by
    simp only [g, dif_pos x.property]
    exact congrArg f (Subtype.ext rfl)
  have r0W (j : cell C m) (z : closedBall (0 : Fin m → ℝ) 1) :
      map m j z ∈ B := closedCell_subset_skeletonLT m j ⟨z, z.property, rfl⟩
  have r0X (j : cell C m) (z : closedBall (0 : Fin m → ℝ) 1) :
      g ⟨map m j z, r0W j z⟩ = G j z := by
    by_cases hz : (z : Fin m → ℝ) ∈ sphere 0 1
    · have ha : map m j z ∈ A := cellFrontier_subset_skeletonLT m j ⟨z, hz, rfl⟩
      exact (bMI ⟨map m j z, ha⟩).trans (hG j ⟨z.val, hz⟩).symm
    · have aYy : z.val ∈ ball (0 : Fin m → ℝ) 1 := by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property)
          (fun h => hz (mem_sphere_zero_iff_norm.mpr h))
      let x : B := ⟨map m j z, r0W j z⟩
      have fbK : x.val ∈ openCell m j := ⟨z, aYy, rfl⟩
      have hx : x.val ∉ A :=
        (disjoint_skeletonLT_openCell (C := C) (j := j) le_rfl).notMem_of_mem_right fbK
      have aUm : x.val ∈ openCell m (nwv x hx) :=
        ⟨g2h x hx, (g2h x hx).property, jU x hx⟩
      have hj : nwv x hx = j := by
        by_contra hne
        exact (disjoint_openCell_of_ne (C := C) (by simpa using hne)).notMem_of_mem_left
          aUm fbK
      have aae : (g2h x hx).val = z.val := by
        apply (map m j).injOn
        · rw [source_eq]
          exact (g2h x hx).property
        · rw [source_eq]
          exact aYy
        · simpa only [hj] using jU x hx
      change g x = G j z
      dsimp only [g]
      rw [dif_neg hx, hj]
      exact congrArg (G j) (Subtype.ext aae)
  have hg : Qk g := by
    apply adHa (B : Set X) D g
    · intro k j
      have hk : k < m + 1 := by
        have hk' := j.property
        simp only [B, skeletonLT_I, mem_ofPred_eq] at hk'
        exact_mod_cast hk'
      by_cases hlt : k < m
      · have b2A (z : closedBall (0 : Fin k → ℝ) 1) : map (C := C) k j.val z ∈ A := by
          apply skeletonLT_mono (show (k + 1 : ℕ∞) ≤ m by exact_mod_cast hlt) ?_
          exact closedCell_subset_skeletonLT k j.val ⟨z, z.property, rfl⟩
        have hc : Qk (fun z : closedBall (0 : Fin k → ℝ) 1 =>
            (⟨map (C := C) k j.val z, b2A z⟩ : A)) :=
          ((continuousOn k j.val).domRestrict).subtype_mk _
        exact (f.continuous.comp hc).congr (fun z => (bMI ⟨_, b2A z⟩).symm)
      · have heq : k = m := by omega
        subst k
        exact (G j.val).continuous.congr (fun z => (r0X j.val z).symm)
    · have hc : Qk (fun z : D => (⟨z.val, A.base_subset z.property⟩ : A)) :=
        continuous_subtype_val.subtype_mk _
      exact (f.continuous.comp hc).congr (fun z => (bMI ⟨_, A.base_subset z.property⟩).symm)
  exact ⟨⟨g, hg⟩, bMI, r0X⟩
end
end Poincare.Topology
end
section
set_option autoImplicit true
namespace Poincare.Topology
noncomputable section
open CategoryTheory Filter FundamentalGroupoid Set _root_.Topology
variable {X : Type*} [Qb X]
def ek2 (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ (base : U),
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) base).range = ⊥
theorem rYe {x : X} :
    ek2 x ↔
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ {u : X} (γ : Path u u) (_ : range γ ⊆ U),
        Path.Homotopic γ (Path.refl u) := by
  constructor
  ·
    intro ⟨U, hU_nhd, nun⟩
    obtain ⟨V, hVU, hV_open, kyP⟩ := mem_nhds_iff.mp hU_nhd
    refine ⟨V, hV_open, kyP, ?_⟩
    intro u γ adze
    have rYf : ∀ t, γ t ∈ U := fun t ↦ hVU (adze ⟨t, rfl⟩)
    have h := (FundamentalGroup.rYc ⟨Subtype.val, continuous_subtype_val⟩
      (⟨u, γ.source ▸ rYf 0⟩ : U)).mp (nun _) (γ.codRestrict rYf)
    rwa [Path.map_codRestrict] at h
  ·
    intro ⟨U, blW, i7V, adzf⟩
    refine ⟨U, blW.mem_nhds i7V, fun base ↦
      (FundamentalGroup.rYc ⟨Subtype.val, continuous_subtype_val⟩ base).mpr fun γ ↦
        adzf (γ.map continuous_subtype_val) ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (γ t).property
theorem adzg {x : X} :
    ek2 x ↔
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ {u u' : X} (γ γ' : Path u u'),
        range γ ⊆ U → range γ' ⊆ U → γ.Homotopic γ' := by
  rw [rYe]
  constructor
  · intro ⟨U, blW, i7V, nun⟩
    refine ⟨U, blW, i7V, ?_⟩
    intro u u' γ γ' hγ hγ'
    have aM0 : range (γ.trans γ'.symm) ⊆ U := by
      intro y hy
      simp only [Path.trans_range, Path.symm_range] at hy
      exact hy.elim (fun h ↦ hγ h) (fun h ↦ hγ' h)
    have aag := nun (γ.trans γ'.symm) aM0
    exact Path.Homotopic.ksP aag
  · intro ⟨U, blW, i7V, adzh⟩
    refine ⟨U, blW, i7V, ?_⟩
    intro u γ hγ
    have hrefl : range (Path.refl u) ⊆ U := by
      simp only [Path.refl_range, singleton_subset_iff]
      exact hγ ⟨0, γ.source⟩
    exact adzh γ (Path.refl u) hγ hrefl
variable {s t : Set X} {x : X}
def ekZ (s : Set X) : Prop :=
  ∀ x ∈ s, ek2 x
theorem ekZ.at (h : ekZ s) (hx : x ∈ s) :
    ek2 x :=
  h x hx
def dvU (U : Set X) : Prop :=
  ∀ ⦃a b : X⦄ (p q : Path a b), range p ⊆ U → range q ⊆ U → Path.Homotopic p q
theorem dvU.apply {U : Set X} (hU : dvU U)
    ⦃a b : X⦄ (p q : Path a b) (hp : range p ⊆ U) (hq : range q ⊆ U) :
    Path.Homotopic p q :=
  hU p q hp hq
theorem ek2.i7Q
    [Je X] [byC X] (x : X) :
    ek2 x := by
  obtain ⟨U, hUopen, hxU, aM0⟩ :=
    byC.adza x
  refine rYe.mpr
    ⟨pathComponentIn U x, hUopen.pathComponentIn x, mem_pathComponentIn_self hxU, ?_⟩
  intro u γ hγ
  have hu : u ∈ pathComponentIn U x := hγ ⟨0, γ.source⟩
  let hjoin : JoinedIn (pathComponentIn U x) x u :=
    (isPathConnected_pathComponentIn hxU).joinedIn _ (mem_pathComponentIn_self hxU) _ hu
  let δ : Path x u := hjoin.somePath
  have hδ : Set.range δ ⊆ pathComponentIn U x := Set.range_subset_iff.mpr hjoin.somePath_mem
  have hδU : ∀ s, δ s ∈ pathComponentIn U x := fun s ↦ hδ ⟨s, rfl⟩
  have hsub : Set.range ((δ.trans γ).trans δ.symm) ⊆ pathComponentIn U x := by
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact Set.union_subset (Set.union_subset (fun _ ⟨s, hs⟩ ↦ hs ▸ hδU s) hγ)
      (fun _ ⟨s, hs⟩ ↦ hs ▸ hδU s)
  have hconj : ((δ.trans γ).trans δ.symm).Homotopic (Path.refl x) :=
    aM0 _ fun t ↦ pathComponentIn_subset (hsub ⟨t, rfl⟩)
  have hδγ : (δ.trans γ).Homotopic δ := Path.Homotopic.ksP hconj
  exact Path.Homotopic.rXX (hδγ.trans (Path.Homotopic.trans_refl δ).symm)
theorem ekZ.i7Q
    [Je X] [byC X] (s : Set X) :
    ekZ s :=
  fun x _ ↦ .i7Q x
theorem ek2.adzi {x : X}
    (h : ek2 x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ dvU U :=
  adzg.mp h
theorem ek2.kyL
    [Je X] {x : X} (h : ek2 x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Jj U ∧ dvU U := by
  obtain ⟨V, hV_open, kyP, adzj⟩ := h.adzi
  refine ⟨pathComponentIn V x, hV_open.pathComponentIn x, mem_pathComponentIn_self kyP,
    isPathConnected_pathComponentIn kyP, fun _ _ p q hp hq ↦ ?_⟩
  exact adzj.apply p q (hp.trans pathComponentIn_subset) (hq.trans pathComponentIn_subset)
theorem kyL
    [byC X] [Je X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Jj U ∧ dvU U := by
  have hx := ek2.i7Q x
  exact hx.kyL
end
end Poincare.Topology
end
section
open Set Metric Topology
open scoped unitInterval
namespace Poincare.Topology
theorem e7a
    {N Z : Type*} [Finite N] [Qb Z]
    (f0 f1 : C(I^N, Z)) (H : f0.Homotopy f1)
    (K : C(unitInterval × (unitInterval × Cube.boundary N), Z))
    (hK0 : ∀ t (z : Cube.boundary N), K (0, (t, z)) = H (t, z))
    (hKL : ∀ s (z : Cube.boundary N), K (s, (0, z)) = f0 z)
    (hKR : ∀ s (z : Cube.boundary N), K (s, (1, z)) = f1 z) :
    ∃ H' : f0.Homotopy f1, ∀ t (z : Cube.boundary N), H' (t, z) = K (1, (t, z)) := by
  classical
  let A : Set (unitInterval × (I^N)) :=
    {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ Cube.boundary N}
  let bottom : Set (unitInterval × A) := {z | z.2.1.1 = 0}
  let top : Set (unitInterval × A) := {z | z.2.1.1 = 1}
  let side : Set (unitInterval × A) := {z | z.2.1.2 ∈ Cube.boundary N}
  let g : unitInterval × A → Z := fun z =>
    if h0 : z.2.1.1 = 0 then f0 z.2.1.2
    else if h1 : z.2.1.1 = 1 then f1 z.2.1.2
    else K (z.1, (z.2.1.1, ⟨z.2.1.2,
      (z.2.property.resolve_left h0).resolve_left h1⟩))
  have hg0 (z : unitInterval × A) (hz : z ∈ bottom) : g z = f0 z.2.1.2 := by
    change z.2.1.1 = 0 at hz
    dsimp [g]
    rw [dif_pos hz]
  have hg1 (z : unitInterval × A) (hz : z ∈ top) : g z = f1 z.2.1.2 := by
    change z.2.1.1 = 1 at hz
    have hn : z.2.1.1 ≠ 0 := by
      rw [hz]
      exact one_ne_zero
    dsimp [g]
    rw [dif_neg hn, dif_pos hz]
  have eDE (z : unitInterval × A) (hz : z ∈ side) :
      g z = K (z.1, (z.2.1.1, ⟨z.2.1.2, hz⟩)) := by
    dsimp [g]
    split_ifs with h0 h1
    · simpa only [h0] using (hKL z.1 ⟨z.2.1.2, hz⟩).symm
    · simpa only [h1] using (hKR z.1 ⟨z.2.1.2, hz⟩).symm
    · rfl
  have htime : Qk (fun z : unitInterval × A => z.2.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have oD : Qk (fun z : unitInterval × A => z.2.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have acR : IsClosed bottom := isClosed_eq htime continuous_const
  have htop : IsClosed top := isClosed_eq htime continuous_const
  have fq : IsClosed (Cube.boundary N) := by
    simp only [Cube.boundary, ofPred_exists, ofPred_or]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have kH : IsClosed side := fq.preimage oD
  have hcover : (bottom ∪ top) ∪ side = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    rcases z.2.property with hz | hz | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz
  have nym : Qm g bottom :=
    (f0.continuous.comp oD).continuousOn.congr hg0
  have fbx : Qm g top :=
    (f1.continuous.comp oD).continuousOn.congr hg1
  have adS2 : Qm g side := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let j : C(side, unitInterval × (unitInterval × Cube.boundary N)) :=
      ⟨fun z => (z.val.1, (z.val.2.val.1, ⟨z.val.2.val.2, z.property⟩)), by fun_prop⟩
    have cFZ : side.domRestrict g = (K.comp j : side → Z) :=
      funext fun z => eDE z.val z.property
    rw [cFZ]
    exact (K.comp j).continuous
  have bK4 : Qk g := by
    apply continuousOn_univ.mp
    rw [← hcover]
    exact (nym.union_of_isClosed fbx acR htop).union_of_isClosed
      adS2 (acR.union htop) kH
  have kZv (z : A) : g (0, z) = H z.val := by
    change g (0, z) = H (z.1.1, z.1.2)
    dsimp [g]
    split_ifs with h0 h1
    · simpa only [h0] using (H.apply_zero z.1.2).symm
    · simpa only [h1] using (H.apply_one z.1.2).symm
    · exact hK0 _ _
  obtain ⟨e, _, _, he⟩ := g2V N
  let aCm : C(Cube.boundary (Option N), A) :=
    ⟨fun z => ⟨e.symm z, (he (e.symm z)).mp (by
      rw [e.apply_symm_apply]
      exact z.property)⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let f : C(I^(Option N), Z) := H.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩
  let h : C(unitInterval × Cube.boundary (Option N), Z) :=
    (⟨g, bK4⟩ : C(unitInterval × A, Z)).comp
      ⟨fun z => (z.1, aCm z.2),
        continuous_fst.prodMk (aCm.continuous.comp continuous_snd)⟩
  obtain ⟨F, _, hFB⟩ := d7O f h
    (fun z => kZv (aCm z))
  have hFe (s : unitInterval) (z : A) : F (s, e z.val) = g (s, z) := by
    let v : Cube.boundary (Option N) := ⟨e z.val, (he z.val).mpr z.property⟩
    have hbz : aCm v = z := by
      apply Subtype.ext
      exact e.symm_apply_apply z.val
    have hv := hFB s v
    change F (s, e z.val) = g (s, aCm v) at hv
    simpa only [hbz] using hv
  refine ⟨{
    toFun := fun z => F (1, e z)
    continuous_toFun := F.continuous.comp (continuous_const.prodMk e.continuous)
    map_zero_left := ?_
    map_one_left := ?_
  }, ?_⟩
  · intro z
    exact (hFe 1 ⟨(0, z), Or.inl rfl⟩).trans
      (hg0 (1, ⟨(0, z), Or.inl rfl⟩) rfl)
  · intro z
    exact (hFe 1 ⟨(1, z), Or.inr (Or.inl rfl)⟩).trans
      (hg1 (1, ⟨(1, z), Or.inr (Or.inl rfl)⟩) rfl)
  · intro t z
    exact (hFe 1 ⟨(t, z), Or.inr (Or.inr z.property)⟩).trans
      (eDE (1, ⟨(t, z), Or.inr (Or.inr z.property)⟩) z.property)
theorem g2W
    {N Z : Type*} [Finite N] [Qb Z]
    (u v w : C(I^N, Z)) (H : u.Homotopy v) (G : u.Homotopy w)
    (htrace : ∀ t (z : Cube.boundary N), H (t, z) = G (t, z)) :
    v.HomotopicRel w (Cube.boundary N) := by
  have fq : IsClosed (Cube.boundary N) := by
    simp only [Cube.boundary, ofPred_exists, ofPred_or]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  let : LocallyCompactSpace (Cube.boundary N) := fq.locallyCompactSpace
  let side : C(unitInterval × Cube.boundary N, Z) := H.toContinuousMap.comp
    ⟨fun z => (z.1, (z.2 : I^N)), continuous_fst.prodMk continuous_snd.subtype_val⟩
  let gamma : Path (u.restrict (Cube.boundary N)) (v.restrict (Cube.boundary N)) := {
    toContinuousMap := side.curry
    source' := by
      ext z
      exact H.apply_zero z
    target' := by
      ext z
      exact H.apply_one z
  }
  have e3p (t : unitInterval) (z : Cube.boundary N) :
      (H.symm.trans G) (t, z) = (gamma.symm.trans gamma) t z := by
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact (htrace _ z).symm
  have hvw (z : Cube.boundary N) : v z = w z :=
    (H.apply_one z).symm.trans ((htrace 1 z).trans (G.apply_one z))
  obtain ⟨P⟩ := Path.Homotopic.symm_trans gamma
  let K : C(unitInterval × (unitInterval × Cube.boundary N), Z) :=
    ⟨fun z => P (z.1, z.2.1) z.2.2,
      (P.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).eval (continuous_snd.comp continuous_snd)⟩
  have hK0 (t : unitInterval) (z : Cube.boundary N) :
      K (0, (t, z)) = (H.symm.trans G) (t, z) :=
    (congrArg (fun a : C(Cube.boundary N, Z) => a z) (P.apply_zero t)).trans
      (e3p t z).symm
  have hKL (s : unitInterval) (z : Cube.boundary N) : K (s, (0, z)) = v z :=
    congrArg (fun a : C(Cube.boundary N, Z) => a z) (P.source s)
  have hKR (s : unitInterval) (z : Cube.boundary N) : K (s, (1, z)) = w z :=
    (congrArg (fun a : C(Cube.boundary N, Z) => a z) (P.target s)).trans (hvw z)
  obtain ⟨F, hF⟩ := e7a v w
    (H.symm.trans G) K hK0 hKL hKR
  refine ⟨{ toHomotopy := F, prop' := ?_ }⟩
  intro t z hz
  exact (hF t ⟨z, hz⟩).trans
    (congrArg (fun a : C(Cube.boundary N, Z) => a ⟨z, hz⟩) (P.apply_one t))
end Poincare.Topology
end
section
universe u
namespace Poincare.Topology
theorem adS6 (n : Nat) :
    Exists fun w : C(stdSimplex Real (Fin (n + 2)), stdSimplex Real (Fin (n + 3))) =>
      And (forall z, w z 0 = z 0 - min (z 0) (z 1))
        (And (forall z, w z 1 = 2 * min (z 0) (z 1))
          (And (forall z, w z 2 = z 1 - min (z 0) (z 1))
            (forall z (j : Fin n), w z j.succ.succ.succ = z j.succ.succ))) := by
  let a (z : stdSimplex Real (Fin (n + 2))) : Fin (n + 3) → Real :=
    Fin.cases (z 0 - min (z 0) (z 1))
      (Fin.cases (2 * min (z 0) (z 1))
        (Fin.cases (z 1 - min (z 0) (z 1)) (fun j => z j.succ.succ)))
  have ha (z : stdSimplex Real (Fin (n + 2))) :
      a z ∈ stdSimplex Real (Fin (n + 3)) := by
    constructor
    · intro k
      refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.cases ?_ (fun j => ?_) m) l) k
      · exact sub_nonneg.mpr (min_le_left _ _)
      · exact mul_nonneg zero_le_two (le_min (z.property.1 0) (z.property.1 1))
      · exact sub_nonneg.mpr (min_le_right _ _)
      · exact z.property.1 j.succ.succ
    · have hz := z.property.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hz
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      change (z 0 - min (z 0) (z 1)) + (2 * min (z 0) (z 1) +
        ((z 1 - min (z 0) (z 1)) + ∑ j : Fin n, z j.succ.succ)) = 1
      calc
        _ = z 0 + (z 1 + ∑ j : Fin n, z j.succ.succ) := by ring
        _ = 1 := hz
  have hc (k : Fin (n + 2)) : Qk (fun z : stdSimplex Real (Fin (n + 2)) => z k) :=
    (continuous_apply k).comp continuous_subtype_val
  have hca : Qk a := by
    apply continuous_pi
    intro k
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.cases ?_ (fun j => ?_) m) l) k
    · exact (hc 0).sub ((hc 0).min (hc 1))
    · exact continuous_const.mul ((hc 0).min (hc 1))
    · exact (hc 1).sub ((hc 0).min (hc 1))
    · exact hc j.succ.succ
  exact ⟨⟨fun z => ⟨a z, ha z⟩, hca.subtype_mk ha⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem adS7 {X : Type u} [Qb X]
    (n : Nat)
    (w : C(stdSimplex Real (Fin (n + 2)), stdSimplex Real (Fin (n + 3))))
    (hw0 : forall z, w z 0 = z 0 - min (z 0) (z 1))
    (hw1 : forall z, w z 1 = 2 * min (z 0) (z 1))
    (hw2 : forall z, w z 2 = z 1 - min (z 0) (z 1))
    (hws : forall z (j : Fin n), w z j.succ.succ.succ = z j.succ.succ)
    (F : C(stdSimplex Real (Fin (n + 3)), X)) (x : X)
    (hF : forall j : Fin (n + 3), Ne j 0 -> Ne j 1 -> Ne j 2 ->
      forall z : stdSimplex Real (Fin (n + 2)), F (stdSimplex.map j.succAbove z) = x) :
    ContinuousMap.HomotopicRel
      (F.comp (ContinuousMap.mk (stdSimplex.map (1 : Fin (n + 3)).succAbove)
        (stdSimplex.continuous_map _)))
      (F.comp w)
      (Set.ofPred (fun z : stdSimplex Real (Fin (n + 2)) =>
        Exists fun j : Fin (n + 2) => z j = 0)) := by
  let a : C(stdSimplex Real (Fin (n + 2)), stdSimplex Real (Fin (n + 3))) :=
    ⟨stdSimplex.map (1 : Fin (n + 3)).succAbove, stdSimplex.continuous_map _⟩
  have ha0 (z : stdSimplex Real (Fin (n + 2))) : a z 0 = z 0 := by
    have h := diW (n + 1) (1 : Fin (n + 3)) z 0
    rw [Fin.one_succAbove_zero] at h
    exact h
  have ha1 (z : stdSimplex Real (Fin (n + 2))) : a z 1 = 0 :=
    ghL (n + 1) 1 z
  have ha2 (z : stdSimplex Real (Fin (n + 2))) : a z 2 = z 1 := by
    have h := diW (n + 1) (1 : Fin (n + 3)) z 1
    rw [Fin.one_succAbove_one] at h
    exact h
  have has (z : stdSimplex Real (Fin (n + 2))) (j : Fin n) :
      a z j.succ.succ.succ = z j.succ.succ := by
    have h := diW (n + 1) (1 : Fin (n + 3)) z j.succ.succ
    rw [Fin.one_succAbove_succ] at h
    exact h
  have aap (z : stdSimplex Real (Fin (n + 2))) (hd : min (z 0) (z 1) = 0) :
      a z = w z := by
    apply Subtype.ext
    funext k
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.cases ?_ (fun j => ?_) m) l) k
    · change a z 0 = w z 0
      rw [ha0, hw0, hd, sub_zero]
    · change a z 1 = w z 1
      rw [ha1, hw1, hd, mul_zero]
    · change a z 2 = w z 2
      rw [ha2, hw2, hd, sub_zero]
    · exact (has z j).trans (hws z j).symm
  let A : C(stdSimplex Real (Fin (n + 2)), Fin (n + 3) → Real) :=
    ⟨fun z => (a z).val, continuous_subtype_val.comp a.continuous⟩
  let W : C(stdSimplex Real (Fin (n + 2)), Fin (n + 3) → Real) :=
    ⟨fun z => (w z).val, continuous_subtype_val.comp w.continuous⟩
  let H := ContinuousMap.Homotopy.affine A W
  have hm (p : unitInterval × stdSimplex Real (Fin (n + 2))) :
      H p ∈ stdSimplex Real (Fin (n + 3)) :=
    (convex_stdSimplex Real _).lineMap_mem (a p.2).property (w p.2).property p.1.property
  have aX7 (s : unitInterval) (z : stdSimplex Real (Fin (n + 2)))
      (hd : min (z 0) (z 1) = 0) : F ⟨H (s, z), hm (s, z)⟩ = F (a z) := by
    apply congrArg F
    apply Subtype.ext
    change AffineMap.lineMap (a z).val (w z).val (s : Real) = (a z).val
    rw [← aap z hd, AffineMap.lineMap_same_apply]
  refine ⟨{ toFun := fun p => F ⟨H p, hm p⟩
            continuous_toFun := F.continuous.comp (H.continuous.subtype_mk hm)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro z
    exact congrArg F (Subtype.ext (H.apply_zero z))
  · intro z
    exact congrArg F (Subtype.ext (H.apply_one z))
  · intro s z hz
    obtain ⟨k, hk⟩ := hz
    cases k using Fin.cases with
    | zero =>
      apply aX7
      rw [hk]
      exact min_eq_left (z.property.1 1)
    | succ k =>
      cases k using Fin.cases with
      | zero =>
        apply aX7
        change z 1 = 0 at hk
        rw [hk]
        exact min_eq_right (z.property.1 0)
      | succ j =>
        have hj0 : j.succ.succ.succ ≠ (0 : Fin (n + 3)) := Fin.succ_ne_zero _
        have hj1 : j.succ.succ.succ ≠ (1 : Fin (n + 3)) :=
          fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
        have hj2 : j.succ.succ.succ ≠ (2 : Fin (n + 3)) :=
          fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp (Fin.succ_inj.mp h))
        have hzero (v : stdSimplex Real (Fin (n + 3)))
            (hv : v j.succ.succ.succ = 0) : F v = x := by
          obtain ⟨u, rfl⟩ := (g2N (n + 1) j.succ.succ.succ v).mpr hv
          exact hF _ hj0 hj1 hj2 u
        have haz : a z j.succ.succ.succ = 0 := (has z j).trans hk
        have hwz : w z j.succ.succ.succ = 0 := (hws z j).trans hk
        have hhz : H (s, z) j.succ.succ.succ = 0 := by
          change AffineMap.lineMap (a z).val (w z).val (s : Real) _ = 0
          rw [AffineMap.lineMap_apply_module]
          change (1 - (s : Real)) * a z _ + (s : Real) * w z _ = 0
          rw [haz, hwz, mul_zero, mul_zero, add_zero]
        exact (hzero ⟨H (s, z), hm (s, z)⟩ hhz).trans (hzero (a z) haz).symm
end Poincare.Topology
end
section
open CategoryTheory Simplicial
open scoped BigOperators
universe u v
namespace Poincare.Topology
set_option maxHeartbeats 3000000 in
theorem adSa
    (X : SSet.{u}) [SSet.KanComplex X] (n : Nat)
    (x : X.obj (Opposite.op (SimplexCategory.mk 0)))
    {A : Type v} [AddCommGroup A]
    (v : X.PtSimplex (n + 2) x -> A)
    (hzero : v SSet.RelativeMorphism.const = 0)
    (hrel : forall (a b : X.PtSimplex (n + 2) x) (i : Fin (n + 3)),
      SSet.PtSimplex.RelStruct a b i -> v a = v b)
    (hmul : forall (f g c : X.PtSimplex (n + 2) x),
      SSet.PtSimplex.MulStruct f g c (0 : Fin (n + 2)) ->
        v c = v f + v g)
    (F : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X)
    (a : Fin (n + 4) -> X.PtSimplex (n + 2) x)
    (q7 : forall j : Fin (n + 4), SSet.stdSimplex.δ j ≫ F = (a j).map) :
    (∑ j : Fin (n + 4), ((-1 : Int) ^ j.val) • v (a j)) = 0 := by
  classical
  let e : X.PtSimplex (n + 2) x := SSet.RelativeMorphism.const
  let S (a : Fin (n + 4) -> X.PtSimplex (n + 2) x) : A :=
    ∑ j : Fin (n + 4), ((-1 : Int) ^ j.val) • v (a j)
  have he : v e = 0 := hzero
  have add_mul (f g c : X.PtSimplex (n + 2) x) (i : Fin (n + 2))
      (r : SSet.PtSimplex.MulStruct f g c i) : v c = v f + v g :=
    adSb X n x v hzero hmul f g c i r
  have i8Z (f g c : X.PtSimplex (n + 2) x) (i : Fin (n + 2))
      (r : SSet.PtSimplex.MulStruct f g c i) (j : Fin (n + 4)) :
      SSet.stdSimplex.δ j ≫ r.map =
        if j.val = i.val then g.map else
        if j.val = i.val + 1 then c.map else
        if j.val = i.val + 2 then f.map else SSet.const x := by
    by_cases h0 : j.val = i.val
    · have hj : j = i.castSucc.castSucc := Fin.ext h0
      subst j
      simp
    by_cases h1 : j.val = i.val + 1
    · have hj : j = i.castSucc.succ := Fin.ext h1
      subst j
      simp
    by_cases h2 : j.val = i.val + 2
    · have hj : j = i.succ.succ := Fin.ext h2
      subst j
      simp [Nat.add_assoc]
    rw [if_neg h0, if_neg h1, if_neg h2]
    by_cases hj : j < i.castSucc.castSucc
    · exact r.δ_map_of_lt j hj
    · apply r.δ_map_of_gt j
      change i.val + 1 + 1 < j.val
      change ¬j.val < i.val at hj
      omega
  have i80 (f : X.PtSimplex (n + 2) x) (i : Fin (n + 3))
      (j : Fin (n + 4)) :
      SSet.stdSimplex.δ j ≫ (SSet.PtSimplex.RelStruct.refl f i).map =
        if j.val = i.val then f.map else
        if j.val = i.val + 1 then f.map else SSet.const x := by
    by_cases h0 : j.val = i.val
    · have hj : j = i.castSucc := Fin.ext h0
      subst j
      simpa only [Fin.val_castSucc, if_pos rfl, ite_true] using
        (SSet.PtSimplex.RelStruct.refl f i).δ_castSucc_map
    by_cases h1 : j.val = i.val + 1
    · have hj : j = i.succ := Fin.ext h1
      subst j
      simpa only [Fin.val_succ, Nat.add_one_ne_self, if_false, if_pos rfl, ite_true] using
        (SSet.PtSimplex.RelStruct.refl f i).δ_succ_map
    rw [if_neg h0, if_neg h1]
    by_cases hj : j < i.castSucc
    · exact (SSet.PtSimplex.RelStruct.refl f i).δ_map_of_lt j hj
    · apply (SSet.PtSimplex.RelStruct.refl f i).δ_map_of_gt j
      change i.val + 1 < j.val
      change ¬j.val < i.val at hj
      omega
  have adSc (f c : X.PtSimplex (n + 2) x) (i : Fin (n + 2)) :
      Exists fun g : X.PtSimplex (n + 2) x =>
        Nonempty (SSet.PtSimplex.MulStruct f g c i) := by
    let L : Fin (n + 4) := i.castSucc.castSucc
    let C : Fin (n + 4) := i.castSucc.succ
    let U : Fin (n + 4) := i.succ.succ
    let family (j : Fin (n + 4)) (_ : j ≠ L) : X.PtSimplex (n + 2) x :=
      if j = C then c else if j = U then f else e
    obtain ⟨B, g, hg, hB⟩ :=
      kAt X (n + 1) x L family
    refine ⟨g, ⟨
      { map := B
        δ_castSucc_castSucc_map := hg
        δ_succ_castSucc_map := ?_
        δ_succ_succ_map := ?_
        δ_map_of_lt := ?_
        δ_map_of_gt := ?_ }⟩⟩
    · have hCL : C ≠ L := by apply Fin.ne_of_val_ne; change i.val + 1 ≠ i.val; omega
      simpa [family] using hB C hCL
    · have hUL : U ≠ L := by apply Fin.ne_of_val_ne; change i.val + 1 + 1 ≠ i.val; omega
      have hUC : U ≠ C := by apply Fin.ne_of_val_ne; change i.val + 1 + 1 ≠ i.val + 1; omega
      simpa [family, hUC] using hB U hUL
    · intro j hj
      have hjL : j ≠ L := ne_of_lt hj
      have hjC : j ≠ C := by
        apply Fin.ne_of_val_ne
        change j.val < i.val at hj
        change j.val ≠ i.val + 1
        omega
      have hjU : j ≠ U := by
        apply Fin.ne_of_val_ne
        change j.val < i.val at hj
        change j.val ≠ i.val + 1 + 1
        omega
      simpa [family, hjC, hjU, e] using hB j hjL
    · intro j hj
      have hjU : j ≠ U := ne_of_gt hj
      have hjL : j ≠ L := by
        apply Fin.ne_of_val_ne
        change i.val + 1 + 1 < j.val at hj
        change j.val ≠ i.val
        omega
      have hjC : j ≠ C := by
        apply Fin.ne_of_val_ne
        change i.val + 1 + 1 < j.val at hj
        change j.val ≠ i.val + 1
        omega
      simpa [family, hjC, hjU, e] using hB j hjL
  have adSd (g : X.PtSimplex (n + 2) x) (i : Fin (n + 2)) :
      Exists fun b : X.PtSimplex (n + 2) x =>
        Nonempty (SSet.PtSimplex.MulStruct b g e i) := by
    let U : Fin (n + 4) := i.succ.succ
    let family (j : Fin (n + 4)) (_ : j ≠ U) : X.PtSimplex (n + 2) x :=
      if j.val = i.val then g else e
    obtain ⟨B, b, hb, hB⟩ :=
      kAt X (n + 1) x U family
    refine ⟨b, ⟨
      { map := B
        δ_castSucc_castSucc_map := ?_
        δ_succ_castSucc_map := ?_
        δ_succ_succ_map := hb
        δ_map_of_lt := ?_
        δ_map_of_gt := ?_ }⟩⟩
    · have h : i.castSucc.castSucc ≠ U := by
        apply Fin.ne_of_val_ne
        change i.val ≠ i.val + 1 + 1
        omega
      simpa [family] using hB i.castSucc.castSucc h
    · have h : i.castSucc.succ ≠ U := by
        apply Fin.ne_of_val_ne
        change i.val + 1 ≠ i.val + 1 + 1
        omega
      simpa [family, e] using hB i.castSucc.succ h
    · intro j hj
      have hv : j.val < i.val := hj
      have hU : j ≠ U := by apply Fin.ne_of_val_ne; change j.val ≠ i.val + 1 + 1; omega
      simpa [family, ne_of_lt hv, e] using hB j hU
    · intro j hj
      have hv : i.val + 1 + 1 < j.val := hj
      have hU : j ≠ U := ne_of_gt hj
      have h0 : j.val ≠ i.val := by omega
      simpa [family, h0, e] using hB j hU
  have adSe
      (F : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X)
      (a : Fin (n + 4) -> X.PtSimplex (n + 2) x)
      (ha : forall j : Fin (n + 4), SSet.stdSimplex.δ j ≫ F = (a j).map) :
      Exists fun F' : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X =>
        Exists fun a' : Fin (n + 4) -> X.PtSimplex (n + 2) x =>
          (forall j : Fin (n + 4), SSet.stdSimplex.δ j ≫ F' = (a' j).map) ∧
            a' 0 = e ∧ S a' = -S a := by
    choose b R using fun j : Fin (n + 4) =>
      adSc (a j) (if j = 2 then a 1 else e) 0
    let M (j : Fin (n + 4)) := (R j).some
    have adSf (j : Fin (n + 4)) :
        v (b j) = (if j = 2 then v (a 1) else 0) - v (a j) := by
      have h := add_mul (a j) (b j) (if j = 2 then a 1 else e) 0 (M j)
      have hc : v (if j = 2 then a 1 else e) = if j = 2 then v (a 1) else 0 := by
        split_ifs <;> first | rfl | exact he
      rw [hc] at h
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm)
    let D (j : Fin (n + 5)) (hj : j ≠ (0 : Fin (n + 5))) :
        (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X :=
      if j.val = 1 then (SSet.PtSimplex.RelStruct.refl (a 1) 1).map else
      if j.val = 2 then F else (M (j.pred hj)).map
    have dLc (j : Fin (n + 5)) (hj : j ≠ (0 : Fin (n + 5)))
        (t : Fin (n + 4)) :
        SSet.stdSimplex.δ t ≫ D j hj =
          if j.val = 1 then
            (if t.val = 1 then (a 1).map else if t.val = 2 then (a 1).map else SSet.const x) else
          if j.val = 2 then (a t).map else
            (if t.val = 0 then (b (j.pred hj)).map else
             if t.val = 1 then (if j.pred hj = 2 then (a 1).map else SSet.const x) else
             if t.val = 2 then (a (j.pred hj)).map else SSet.const x) := by
      dsimp only [D]
      by_cases h1 : j.val = 1
      · simp only [if_pos h1]
        simpa using i80 (a 1) 1 t
      simp only [if_neg h1]
      by_cases h2 : j.val = 2
      · simp only [if_pos h2]
        exact ha t
      simp only [if_neg h2]
      rw [i8Z (a (j.pred hj)) (b (j.pred hj)) _ 0 (M (j.pred hj)) t]
      simp only [Fin.val_zero, zero_add]
      split_ifs <;> rfl
    have compat : SSet.horn.IsCompatible D := by
      intro j k hj hk hjk
      rw [dLc j hj, dLc k hk]
      have htwo : (2 : Fin (n + 4)).val = 2 := by
        change 2 % (n + 4) = 2
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.ext_iff, Fin.val_pred, Fin.castPred, Fin.val_castLT, htwo]
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      have hjkv : j.val < k.val := hjk
      split_ifs <;> first
        | rfl
        | omega
        | (solve | simp [*])
        | (congr 2; apply Fin.ext;
            simp only [Fin.val_castLT, Fin.val_one]; omega)
    obtain ⟨H, hH⟩ := compat.exists_lift_of_kanComplex
    let a' (j : Fin (n + 4)) : X.PtSimplex (n + 2) x :=
      if j = 0 then e else if j = 1 then a 0 else b j
    have ha' (j : Fin (n + 4)) :
        SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ (0 : Fin (n + 5)) ≫ H = (a' j).map := by
      rw [← CosimplicialObject.δ_comp_δ''_assoc SSet.stdSimplex
        (show (0 : Fin (n + 5)) ≤ j.castSucc from Fin.zero_le _),
        hH j.succ (Fin.succ_ne_zero j), dLc j.succ (Fin.succ_ne_zero j)]
      simp only [Fin.val_succ, Fin.val_castLT, Fin.val_zero, Fin.pred_succ]
      dsimp only [a']
      by_cases h0 : j = 0
      · subst j
        simp [e]
      by_cases h1 : j = 1
      · subst j
        simp
      have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
      simp [h0, h1, show j.val + 1 ≠ 2 by omega]
    have nyh (j : Fin (n + 4)) :
        v (a' j) = -v (a j) + (if j = 0 then v (a 0) else 0) +
          (if j = 1 then v (a 0) + v (a 1) else 0) +
          (if j = 2 then v (a 1) else 0) := by
      have h02 : (0 : Fin (n + 4)) ≠ 2 := by
        apply Fin.ne_of_val_ne
        change (0 : Nat) ≠ 2
        decide
      have h12 : (1 : Fin (n + 4)) ≠ 2 := by
        apply Fin.ne_of_val_ne
        change (1 : Nat) ≠ 2
        decide
      by_cases h0 : j = 0
      · subst j
        simp [a', he, h02]
      by_cases h1 : j = 1
      · subst j
        simp [a', h12, add_comm, add_assoc]
      simp only [a', if_neg h0, if_neg h1, adSf, add_zero]
      split_ifs <;> simp [sub_eq_add_neg, add_comm]
    have hsum : S a' = -S a := by
      dsimp only [S]
      simp_rw [nyh, zsmul_add, zsmul_neg, smul_ite, zsmul_zero,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      simp [Nat.mod_eq_of_lt (show 2 < n + 4 by omega), add_assoc, add_comm, add_left_comm]
    exact ⟨SSet.stdSimplex.δ (0 : Fin (n + 5)) ≫ H, a', ha', by simp [a'], hsum⟩
  have eliminate
      (F : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X)
      (a : Fin (n + 4) -> X.PtSimplex (n + 2) x)
      (ha : forall j : Fin (n + 4), SSet.stdSimplex.δ j ≫ F = (a j).map)
      (k : Nat) (hk : k ≤ n)
      (hp : forall j : Fin (n + 4), j.val ≤ k -> a j = e) :
      Exists fun F' : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X =>
        Exists fun a' : Fin (n + 4) -> X.PtSimplex (n + 2) x =>
          (forall j : Fin (n + 4), SSet.stdSimplex.δ j ≫ F' = (a' j).map) ∧
            (forall j : Fin (n + 4), j.val ≤ k + 1 -> a' j = e) ∧ S a' = S a := by
    let p : Fin (n + 2) := ⟨k, by omega⟩
    let p1 : Fin (n + 4) := ⟨k + 1, by omega⟩
    let p2 : Fin (n + 4) := ⟨k + 2, by omega⟩
    obtain ⟨b, ⟨B⟩⟩ := adSd (a p1) p
    obtain ⟨c, ⟨C⟩⟩ := adSg X (n + 1) x b (a p2) p
    have hb : v b = -v (a p1) := by
      have h := add_mul b (a p1) e p B
      rw [he] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hc : v c = -v (a p1) + v (a p2) := by
      rw [add_mul b (a p2) c p C, hb]
    let q : Fin (n + 5) := ⟨k + 1, by omega⟩
    let d : Fin (n + 3) := ⟨k, by omega⟩
    let D (j : Fin (n + 5)) (_ : j ≠ q) :
        (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X :=
      if j.val = k then F else
      if j.val = k + 2 then B.map else
      if j.val = k + 3 then C.map else
      if h : k + 4 ≤ j.val then
        (SSet.PtSimplex.RelStruct.refl
          (a (j.pred (by apply Fin.ne_of_val_ne; change j.val ≠ 0; omega))) d).map
      else SSet.const x
    have dLc (j : Fin (n + 5)) (hj : j ≠ q) (t : Fin (n + 4)) :
        SSet.stdSimplex.δ t ≫ D j hj =
          if j.val = k then (a t).map else
          if j.val = k + 2 then
            (if t.val = k then (a p1).map else
             if t.val = k + 1 then SSet.const x else
             if t.val = k + 2 then b.map else SSet.const x) else
          if j.val = k + 3 then
            (if t.val = k then (a p2).map else
             if t.val = k + 1 then c.map else
             if t.val = k + 2 then b.map else SSet.const x) else
          if h : k + 4 ≤ j.val then
            (if t.val = k then
              (a (j.pred (by apply Fin.ne_of_val_ne; change j.val ≠ 0; omega))).map else
             if t.val = k + 1 then
              (a (j.pred (by apply Fin.ne_of_val_ne; change j.val ≠ 0; omega))).map else
             SSet.const x) else SSet.const x := by
      dsimp only [D]
      by_cases h0 : j.val = k
      · simp only [if_pos h0]
        exact ha t
      simp only [if_neg h0]
      by_cases h2 : j.val = k + 2
      · simp only [if_pos h2]
        simpa only [p, e, SSet.RelativeMorphism.const_map] using i8Z b (a p1) e p B t
      simp only [if_neg h2]
      by_cases h3 : j.val = k + 3
      · simp only [if_pos h3]
        exact i8Z b (a p2) c p C t
      simp only [if_neg h3]
      by_cases h4 : k + 4 ≤ j.val
      · simp only [dif_pos h4]
        exact i80 _ d t
      · simp only [dif_neg h4, SSet.comp_const]
    have compat : SSet.horn.IsCompatible D := by
      intro j l hj hl hjl
      rw [dLc j hj, dLc l hl]
      simp only [Fin.val_pred, Fin.castPred, Fin.val_castLT]
      have hjq : j.val ≠ k + 1 := fun h => hj (Fin.ext h)
      have hlq : l.val ≠ k + 1 := fun h => hl (Fin.ext h)
      have hjlv : j.val < l.val := hjl
      split_ifs <;> first
        | rfl
        | omega
        | (rw [hp _ (by simp only [Fin.val_pred, Fin.val_castLT]; omega)]; rfl)
        | (solve | simp [*])
        | (simp only [*]; congr 2; apply Fin.ext;
            simp only [Fin.val_pred, p1, p2]; omega)
    obtain ⟨H, hH⟩ := compat.exists_lift_of_kanComplex
    let a' (j : Fin (n + 4)) : X.PtSimplex (n + 2) x :=
      if j = p1 then e else if j = p2 then c else a j
    have ha' (j : Fin (n + 4)) :
        SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ q ≫ H = (a' j).map := by
      by_cases hj : j.castSucc < q
      · have hjv : j.val < k + 1 := hj
        rw [CosimplicialObject.δ_comp_δ'_assoc SSet.stdSimplex hj,
          hH j.castSucc (ne_of_lt hj), dLc j.castSucc (ne_of_lt hj)]
        simp only [Fin.val_castSucc, Fin.val_pred]
        dsimp only [q, a']
        have h1 : j ≠ p1 := by apply Fin.ne_of_val_ne; change j.val ≠ k + 1; omega
        have h2 : j ≠ p2 := by apply Fin.ne_of_val_ne; change j.val ≠ k + 2; omega
        simp only [if_neg h1, if_neg h2]
        split_ifs <;> first
          | rfl
          | omega
          | (rw [hp j (by omega)]; rfl)
          | (simp [*])
      · have hqj : q ≤ j.castSucc := le_of_not_gt hj
        have hjv : k + 1 ≤ j.val := hqj
        have hqs : q < j.succ := by change k + 1 < j.val + 1; omega
        rw [← CosimplicialObject.δ_comp_δ''_assoc SSet.stdSimplex hqj,
          hH j.succ (ne_of_gt hqs), dLc j.succ (ne_of_gt hqs)]
        simp only [Fin.val_succ, Fin.val_castLT, Fin.pred_succ]
        dsimp only [q, a']
        simp only [Fin.ext_iff, p1, p2]
        split_ifs <;> first
          | rfl
          | omega
    have adSh (j : Fin (n + 4)) (hj : j.val ≤ k + 1) : a' j = e := by
      dsimp only [a']
      by_cases h1 : j = p1
      · rw [if_pos h1]
      have hv1 : j.val ≠ k + 1 := fun h => h1 (Fin.ext h)
      have h2 : j ≠ p2 := by apply Fin.ne_of_val_ne; change j.val ≠ k + 2; omega
      rw [if_neg h1, if_neg h2, hp j (by omega)]
    have r5w : p1 ≠ p2 := by apply Fin.ne_of_val_ne; change k + 1 ≠ k + 2; omega
    have nyh (j : Fin (n + 4)) :
        v (a' j) = v (a j) - (if j = p1 then v (a p1) else 0) -
          (if j = p2 then v (a p1) else 0) := by
      by_cases h1 : j = p1
      · subst j
        simp [a', he, r5w]
      by_cases h2 : j = p2
      · subst j
        simp [a', hc, r5w.symm, sub_eq_add_neg, add_comm]
      simp [a', h1, h2]
    have hsum : S a' = S a := by
      dsimp only [S]
      simp_rw [nyh, zsmul_sub, smul_ite, zsmul_zero, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hsign : ((-1 : Int) ^ p2.val) • v (a p1) =
          -((-1 : Int) ^ p1.val) • v (a p1) := by
        simp [p1, p2, pow_succ]
      rw [hsign]
      simp
    exact ⟨SSet.stdSimplex.δ q ≫ H, a', ha', adSh, hsum⟩
  obtain ⟨F0, a0, ha0, hz0, hS0⟩ := adSe F a q7
  have reduce (k : Nat) (hk : k ≤ n + 1) :
      Exists fun F' : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X =>
        Exists fun a' : Fin (n + 4) -> X.PtSimplex (n + 2) x =>
          (forall j : Fin (n + 4), SSet.stdSimplex.δ j ≫ F' = (a' j).map) ∧
            (forall j : Fin (n + 4), j.val ≤ k -> a' j = e) ∧ S a' = S a0 := by
    induction k with
    | zero =>
      refine ⟨F0, a0, ha0, ?_, rfl⟩
      intro j hj
      have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      simpa only [hj0] using hz0
    | succ k ih =>
      obtain ⟨Fk, ak, hak, hpk, hSk⟩ := ih (by omega)
      obtain ⟨F', a', ha', hp', hS'⟩ := eliminate Fk ak hak k (by omega) hpk
      exact ⟨F', a', ha', hp', hS'.trans hSk⟩
  obtain ⟨Ff, af, haf, hpf, hSf⟩ := reduce (n + 1) le_rfl
  let i : Fin (n + 3) := Fin.last (n + 2)
  have R : SSet.PtSimplex.RelStruct (af i.castSucc) (af i.succ) i :=
    { map := Ff
      δ_castSucc_map := haf i.castSucc
      δ_succ_map := haf i.succ
      δ_map_of_lt := by
        intro j hj
        rw [haf j, hpf j (by change j.val < n + 2 at hj; omega)]
        rfl
      δ_map_of_gt := by
        intro j hj
        have hjv : n + 2 + 1 < j.val := hj
        have hjn := j.isLt
        omega }
  have hvf : v (af i.castSucc) = v (af i.succ) := hrel _ _ i R
  have adSi :
      (∑ j : Fin (n + 2), ((-1 : Int) ^ j.val) • v (af j.castSucc.castSucc)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hpf _ (by change j.val ≤ n + 1; have := j.isLt; omega), he, zsmul_zero]
  have hfinal : S af = 0 := by
    dsimp only [S]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [adSi, zero_add]
    change ((-1 : Int) ^ (n + 2)) • v (af i.castSucc) +
      ((-1 : Int) ^ (n + 3)) • v (af i.succ) = 0
    rw [hvf]
    simp [pow_succ]
  have hneg : -S a = 0 := hS0.symm.trans (hSf.symm.trans hfinal)
  exact neg_eq_zero.mp hneg
end Poincare.Topology
end
section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.LoopSpace
variable {E H M : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qb H] (I : Qy ℝ E H)
  [Qb M] [Qg H M]
noncomputable def dLb
    (L : List (Σ c : M, Jc I c)) (v : ℝ × (M × M)) : M :=
  match L with
  | [] => v.2.2
  | a :: L => eli I a.1 a.2
      (v.1, v.2.1, dLb L v)
theorem adRT
    (L : List (Σ c : M, Jc I c)) (p q : M) :
    dLb I L (0, p, q) = q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simpa only [dLb, adRQ] using ih
theorem nyg
    (L : List (Σ c : M, Jc I c)) (t : ℝ) (p : M) :
    dLb I L (t, p, p) = p := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [dLb, ih, r5t]
theorem adRU (hcompact : Qz (univ : Set M)) :
    ∃ L : List (Σ c : M, Jc I c),
      ∀ p : M, ∃ a ∈ L, (a.2 : M → ℝ) =ᶠ[𝓝 p] 1 := by
  classical
  let b : ∀ c : M, Jc I c := fun _ => Classical.choice inferInstance
  let U : M → Set M := fun c => interior {p | b c p = 1}
  have hcover : (univ : Set M) ⊆ ⋃ c, U c := by
    intro p _
    apply mem_iUnion.mpr
    refine ⟨p, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (b p).eventuallyEq_one
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover U (fun _ => isOpen_interior) hcover
  refine ⟨s.toList.map (fun c => ⟨c, b c⟩), ?_⟩
  intro p
  obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  refine ⟨⟨c, b c⟩, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩, ?_⟩
  exact mem_interior_iff_mem_nhds.mp hpc
variable [T2Space M] [I.Boundaryless] [Qj I ∞ M]
theorem r5u
    (L : List (Σ c : M, Jc I c)) (t : ℝ) (p : M) :
    Qp (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
      (dLb I L) (t, p, p) := by
  induction L with
  | nil => exact contMDiffAt_snd.comp _ contMDiffAt_snd
  | cons a L ih =>
    have anc : Qp (𝓘(ℝ, ℝ).prod (I.prod I))
        (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
        (fun v : ℝ × (M × M) => (v.1, v.2.1, dLb I L v))
        (t, p, p) :=
      contMDiffAt_fst.prodMk ((contMDiffAt_fst.comp _ contMDiffAt_snd).prodMk ih)
    exact (adRS I a.1 a.2 a.2.contMDiff
      a.2.tsupport_subset_extChartAt_source t p).comp_of_eq anc (by
        simp only [nyg])
theorem adRV
    (L : List (Σ c : M, Jc I c)) (p : M)
    (bu5 : ∃ a ∈ L, (a.2 : M → ℝ) =ᶠ[𝓝 p] 1) :
    ∀ᶠ v : M × M in 𝓝 (p, p), dLb I L (1, v) = v.1 := by
  induction L with
  | nil => simp only [List.not_mem_nil, false_and, exists_false] at bu5
  | cons a L ih =>
    obtain ⟨b, hb, hbp⟩ := bu5
    rcases List.mem_cons.mp hb with hba | hb
    · subst b
      have hb1 : a.2 p = 1 := hbp.eq_of_nhds
      have hp : p ∈ (extChartAt I a.1).source :=
        a.2.tsupport_subset_extChartAt_source (subset_closure (by
          change a.2 p ≠ 0
          rw [hb1]
          exact one_ne_zero))
      have htail : ContinuousAt
          (fun v : M × M => dLb I L (1, v)) (p, p) :=
        (r5u I L 1 p).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)
      have cfi : Tendsto (fun v : M × M => dLb I L (1, v))
          (𝓝 (p, p)) (𝓝 p) := by
        simpa only [ContinuousAt, nyg] using htail
      have fO : ∀ᶠ v : M × M in 𝓝 (p, p), v.1 ∈ (extChartAt I a.1).source :=
        (continuous_fst.tendsto (p, p)) ((isOpen_extChartAt_source a.1).mem_nhds hp)
      have hlast : ∀ᶠ v : M × M in 𝓝 (p, p),
          dLb I L (1, v) ∈ (extChartAt I a.1).source :=
        cfi ((isOpen_extChartAt_source a.1).mem_nhds hp)
      filter_upwards [fO, hlast, hbp.comp_tendsto (continuous_fst.tendsto (p, p))]
        with v hvp hvq hvb
      exact adRR I a.1 a.2 _ _ hvp hvq hvb
    · filter_upwards [ih ⟨b, hb, hbp⟩] with v hv
      simp only [dLb, hv, r5t]
end PoincareMT.LoopSpace
end
section
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.LoopSpace
instance afFd : CompactSpace q9 := by
  let e : (Metric.sphere (0 : aW) 1) ≃ₜ q9 :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  exact e.compactSpace
variable {M : Type u} [Qb M]
  [Qg lQ M] [Qj (𝓡 3) ∞ M]
def ceG : C(yW (M := M), C(q9, M)) :=
  ⟨fun γ => ⟨γ.toFun, γ.continuous⟩, by
    have h : Qk (fun γ : yW (M := M) =>
        ((⟨γ.toFun, γ.continuous⟩ : C(q9, M)), aSw γ)) :=
      continuous_induced_dom
    exact h.fst⟩
noncomputable def en2 :
    C(yW (M := M), C(q9, TangentBundle (𝓡 3) M)) :=
  ⟨aSw, by
    have h : Qk (fun γ : yW (M := M) =>
        ((⟨γ.toFun, γ.continuous⟩ : C(q9, M)), aSw γ)) :=
      continuous_induced_dom
    exact h.snd⟩
theorem d3m :
    Qk (fun p : yW (M := M) × q9 => p.1 p.2) :=
  continuous_eval.comp ((ceG (M := M)).continuous.prodMap continuous_id)
theorem e9G :
    Qk (fun p : yW (M := M) × q9 =>
      aSw p.1 p.2) :=
  continuous_eval.comp ((en2 (M := M)).continuous.prodMap continuous_id)
theorem c7O {X : Type v} [Qb X]
    (f : X → yW (M := M)) :
    Qk f ↔ Qk (fun x => ceG (f x)) ∧
      Qk (fun x => en2 (f x)) := by
  exact continuous_induced_rng.trans continuous_prodMk
def e9D (z : q9) : C(yW (M := M), M) :=
  ⟨fun γ => γ z, (continuous_eval_const z).comp (ceG (M := M)).continuous⟩
theorem r5r (x : M) :
    aSw (aky x) =
      ContinuousMap.const q9 (⟨x, 0⟩ : TangentBundle (𝓡 3) M) := by
  apply ContinuousMap.ext
  intro z
  dsimp only [aSw, aky]
  simp only [mfderiv_const]
  rfl
theorem jig :
    Qk (aky : M → yW (M := M)) := by
  apply (c7O _).mpr
  constructor
  · change Qk (ContinuousMap.const q9 : M → C(q9, M))
    exact ContinuousMap.continuous_const'
  · change Qk (fun x : M => aSw (aky x))
    simp_rw [r5r]
    exact ContinuousMap.continuous_const'.comp
      (Bundle.Trivialization.continuous_zeroSection ℝ)
noncomputable def eIK : C(M, yW (M := M)) :=
  ⟨aky, jig⟩
end PoincareMT.LoopSpace
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qg lQ M] [Qj (𝓡 3) ∞ M]
structure adRC
    (basepoint : M)
    (family : abk → yW (M := M))
    (α : HomotopyGroup.Pi 2 (yW (M := M))
      (aky basepoint)) where
  daX : ContinuousMap (Fin 2 → I) (yW (M := M))
  d7K : ∀ y ∈ Cube.boundary (Fin 2),
    daX y = aky basepoint
  b5U : ContinuousMap (Fin 2 → I) abk
  jz4 : Function.Surjective b5U
  jz5 : ∃ c : abk, ∀ y,
    y ∈ Cube.boundary (Fin 2) → b5U y = c
  jz6 : ∀ y z,
    b5U y = b5U z ↔
      y = z ∨ (y ∈ Cube.boundary (Fin 2) ∧ z ∈ Cube.boundary (Fin 2))
  esE : ∀ y,
    daX y = family (b5U y)
  class_eq : α = Quotient.mk'
    (⟨daX, d7K⟩ :
      GenLoop (Fin 2) (yW (M := M)) (aky basepoint))
structure beX where
  basepoint : M
  family : abk → yW (M := M)
  cYb : HomotopyGroup.Pi 2 (yW (M := M))
    (aky basepoint)
  bCG : adRC basepoint family cYb
  continuous : Qk family
  jz7 : ∀ i : Fin 2,
    Qk (fun p : abk × q9 =>
      esF (family p.1) p.2 i)
  eOE : ∀ c, a9Q (family c)
  jz8 : ∃ extension : abk × aW → M,
    Qm extension (Set.univ ×ˢ b84) ∧
      (∀ c (z : q9), extension (c, z.1) = family c z) ∧
      ∀ c, Qi (𝓡 2) (𝓡 3) 1 (fun z => extension (c, z)) b84
def bCF (Γ : beX (M := M)) :
    Σ x : M, HomotopyGroup.Pi 2 (yW (M := M))
      (aky x) :=
  ⟨Γ.basepoint, Γ.cYb⟩
def oMG (Γ₁ Γ₂ : beX (M := M)) : Prop :=
  ∃ H : Set.Icc (0 : ℝ) 1 → beX,
    Γ₁.basepoint = Γ₂.basepoint ∧
      bCF Γ₁ = bCF Γ₂ ∧
      (∀ s, (H s).basepoint = Γ₁.basepoint) ∧
      Qk (fun p : Set.Icc (0 : ℝ) 1 × abk => (H p.1).family p.2) ∧
      H ⟨0, by simp⟩ = Γ₁ ∧ H ⟨1, by simp⟩ = Γ₂
noncomputable def dxp {M : Type u} [Qb M]
    [Qg lQ M] [Qj (𝓡 3) ∞ M] (x : M) :
    ContinuousMap abk (yW (M := M)) :=
  ⟨fun _ => aky x, continuous_const⟩
end PoincareMT
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe w v u
namespace Poincare.Topology
theorem adTh {A B X : TopCat.{w}}
    {f g : A ⟶ X} {p q : B ⟶ X} (H : TopCat.Homotopy f g) (K : TopCat.Homotopy p q)
    {n : ℕ} (s : (TopCat.toSSet.obj A) _⦋n⦌) (r : (TopCat.toSSet.obj B) _⦋n⦌)
    (hagree : ∀ (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
      H (t, A.toSSetObjEquiv _ s z) = K (t, B.toSSetObjEquiv _ r z))
    (i : Fin (n + 1)) :
    H.toSSet.toSimplicialObjectHomotopy.h i s =
      K.toSSet.toSimplicialObjectHomotopy.h i r := by
  let g21 : (TopCat.toSSet.obj TopCat.I) _⦋n + 1⦌ :=
    SSet.stdSimplex.toSSetObjI.app _ (SSet.stdSimplex.objMk₁ i.succ.castSucc)
  let nyr : (TopCat.toSSet.obj A ⊗ TopCat.toSSet.obj TopCat.I) _⦋n + 1⦌ :=
    ⟨(TopCat.toSSet.obj A).σ i s, g21⟩
  let nyt : (TopCat.toSSet.obj B ⊗ TopCat.toSSet.obj TopCat.I) _⦋n + 1⦌ :=
    ⟨(TopCat.toSSet.obj B).σ i r, g21⟩
  let ghQ := (Functor.LaxMonoidal.μ TopCat.toSSet A TopCat.I).app _ nyr
  let ghS := (Functor.LaxMonoidal.μ TopCat.toSSet B TopCat.I).app _ nyt
  have hYJ : (TopCat.toSSet.map (fst A TopCat.I)).app _ ghQ =
      (TopCat.toSSet.obj A).σ i s :=
    congrArg (fun k => k.app _ nyr)
      (Functor.Monoidal.μ_fst (F := TopCat.toSSet) A TopCat.I)
  have adTi : (TopCat.toSSet.map (fst B TopCat.I)).app _ ghS =
      (TopCat.toSSet.obj B).σ i r :=
    congrArg (fun k => k.app _ nyt)
      (Functor.Monoidal.μ_fst (F := TopCat.toSSet) B TopCat.I)
  have hYM : (TopCat.toSSet.map (snd A TopCat.I)).app _ ghQ = g21 :=
    congrArg (fun k => k.app _ nyr)
      (Functor.Monoidal.μ_snd (F := TopCat.toSSet) A TopCat.I)
  have adTj : (TopCat.toSSet.map (snd B TopCat.I)).app _ ghS = g21 :=
    congrArg (fun k => k.app _ nyt)
      (Functor.Monoidal.μ_snd (F := TopCat.toSSet) B TopCat.I)
  change (TopCat.toSSet.map H.h).app _ ghQ = (TopCat.toSSet.map K.h).app _ ghS
  refine (X.toSSetObjEquiv _).injective (ContinuousMap.ext (fun z => ?_))
  have r5T := congrArg (fun c => A.toSSetObjEquiv _ c z) hYJ
  have r5U := congrArg (fun c => B.toSSetObjEquiv _ c z) adTi
  have r5V := congrArg (fun c => TopCat.I.toSSetObjEquiv _ c z) hYM
  have foQ := congrArg (fun c => TopCat.I.toSSetObjEquiv _ c z) adTj
  change ((A ⊗ TopCat.I).toSSetObjEquiv _ ghQ z).1 =
    A.toSSetObjEquiv _ ((TopCat.toSSet.obj A).σ i s) z at r5T
  change ((B ⊗ TopCat.I).toSSetObjEquiv _ ghS z).1 =
    B.toSSetObjEquiv _ ((TopCat.toSSet.obj B).σ i r) z at r5U
  change ((A ⊗ TopCat.I).toSSetObjEquiv _ ghQ z).2 =
    TopCat.I.toSSetObjEquiv _ g21 z at r5V
  change ((B ⊗ TopCat.I).toSSetObjEquiv _ ghS z).2 =
    TopCat.I.toSSetObjEquiv _ g21 z at foQ
  change H (TopCat.I.homeomorph ((A ⊗ TopCat.I).toSSetObjEquiv _ ghQ z).2,
      ((A ⊗ TopCat.I).toSSetObjEquiv _ ghQ z).1) =
    K (TopCat.I.homeomorph ((B ⊗ TopCat.I).toSSetObjEquiv _ ghS z).2,
      ((B ⊗ TopCat.I).toSSetObjEquiv _ ghS z).1)
  rw [r5T, r5U, r5V, foQ,
    TopCat.toSSetObjEquiv_σ_apply, TopCat.toSSetObjEquiv_σ_apply]
  exact hagree _ _
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
noncomputable def elk (R : C) (X : TopCat.{w}) {n : ℕ}
    {s t : (TopCat.toSSet.obj X) _⦋n⦌}
    (H : ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ t)) :
    R ⟶ ((TopCat.toSSet.obj X).chainComplex R).X (n + 1) :=
  let D : TopCat.{w} := SimplexCategory.toTop.obj ⦋n⦌
  let H' : TopCat.Homotopy s.down t.down :=
    H.compContinuousMap ⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩
  (TopCat.toSSet.obj D).ιChainComplex (⟨𝟙 D⟩ : (TopCat.toSSet.obj D) _⦋n⦌) ≫
    (H'.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom n (n + 1)
theorem adTk (R : C) (X : TopCat.{w}) {n : ℕ}
    {s t : (TopCat.toSSet.obj X) _⦋n + 1⦌}
    (H : ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ t))
    (h : ∀ i : Fin (n + 2), ContinuousMap.Homotopy
      (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i s))
      (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i t)))
    (n8 : ∀ (i : Fin (n + 2)) (a : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
      H (a, stdSimplex.map i.succAbove z) = h i (a, z)) :
    elk R X H ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) +
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • elk R X (h i) =
        (TopCat.toSSet.obj X).ιChainComplex s - (TopCat.toSSet.obj X).ιChainComplex t := by
  let D : TopCat.{w} := SimplexCategory.toTop.obj ⦋n + 1⦌
  let E : TopCat.{w} := SimplexCategory.toTop.obj ⦋n⦌
  let idD : (TopCat.toSSet.obj D) _⦋n + 1⦌ := ⟨𝟙 D⟩
  let idE : (TopCat.toSSet.obj E) _⦋n⦌ := ⟨𝟙 E⟩
  let f : D ⟶ X := s.down
  let g : D ⟶ X := t.down
  let H' : TopCat.Homotopy f g :=
    H.compContinuousMap ⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩
  let K (i : Fin (n + 2)) : TopCat.Homotopy ((TopCat.toSSet.obj X).δ i s).down
      ((TopCat.toSSet.obj X).δ i t).down :=
    (h i).compContinuousMap ⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩
  have aqP (i : Fin (n + 2)) (j : Fin (n + 1)) :
      H'.toSSet.toSimplicialObjectHomotopy.h j ((TopCat.toSSet.obj D).δ i idD) =
        (K i).toSSet.toSimplicialObjectHomotopy.h j idE := by
    apply adTh
    intro a z
    exact n8 i a z
  have adTl (i : Fin (n + 2)) :
      (TopCat.toSSet.obj D).ιChainComplex ((TopCat.toSSet.obj D).δ i idD) ≫
        (H'.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom n (n + 1) =
      elk R X (h i) := by
    change _ = (TopCat.toSSet.obj E).ιChainComplex idE ≫
      ((K i).toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom n (n + 1)
    simp only [ghU]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact congrArg (fun a => (-1 : ℤ) ^ j.val •
      (TopCat.toSSet.obj X).ιChainComplex (R := R) a) (aqP i j)
  have kH : (TopCat.toSSet.obj D).ιChainComplex idD ≫
      ((TopCat.toSSet.obj D).chainComplex R).d (n + 1) n ≫
        (H'.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • elk R X (h i) := by
    simp only [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp,
      Preadditive.zsmul_comp, adTl]
  have hcomm := congrArg (fun a => (TopCat.toSSet.obj D).ιChainComplex idD ≫ a)
    ((H'.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).comm (n + 1))
  rw [dNext_eq (i' := n) _ (by simp), prevD_eq (j' := n + 2) _ (by simp)] at hcomm
  simp only [Preadditive.comp_add, SSet.ι_chainComplexMap_f] at hcomm
  have hs : (TopCat.toSSet.map f).app _ idD = s := by
    apply ULift.ext
    exact Category.id_comp f
  have ht : (TopCat.toSSet.map g).app _ idD = t := by
    apply ULift.ext
    exact Category.id_comp g
  rw [hs, ht, kH] at hcomm
  change ((TopCat.toSSet.obj D).ιChainComplex idD ≫
      (H'.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom (n + 1) (n + 2)) ≫
    ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) + _ = _
  rw [Category.assoc, hcomm]
  abel
noncomputable def kAA (R : C) (X : TopCat.{w}) {n : ℕ}
    (r : (TopCat.toSSet.obj X) _⦋n⦌ → (TopCat.toSSet.obj X) _⦋n⦌) :
    ((TopCat.toSSet.obj X).chainComplex R).X n ⟶ ((TopCat.toSSet.obj X).chainComplex R).X n :=
  _root_.CategoryTheory.Limits.Sigma.desc fun s => (TopCat.toSSet.obj X).ιChainComplex (r s)
noncomputable def g22 (R : C) (X : TopCat.{w}) {n : ℕ}
    (r : (TopCat.toSSet.obj X) _⦋n⦌ → (TopCat.toSSet.obj X) _⦋n⦌)
    (H : ∀ s, ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ (r s))) :
    ((TopCat.toSSet.obj X).chainComplex R).X n ⟶
      ((TopCat.toSSet.obj X).chainComplex R).X (n + 1) :=
  _root_.CategoryTheory.Limits.Sigma.desc fun s => elk R X (H s)
theorem adTm (R : C) (X : TopCat.{w}) {n : ℕ}
    (r : (TopCat.toSSet.obj X) _⦋n + 1⦌ → (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (r0 : (TopCat.toSSet.obj X) _⦋n⦌ → (TopCat.toSSet.obj X) _⦋n⦌)
    (H : ∀ s, ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ (r s)))
    (K : ∀ s, ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ (r0 s)))
    (n8 : ∀ (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2))
      (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
      H s (t, stdSimplex.map i.succAbove z) = K ((TopCat.toSSet.obj X).δ i s) (t, z)) :
    g22 R X r H ≫
        ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) +
      ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n ≫
        g22 R X r0 K =
      𝟙 _ - kAA R X r := by
  apply SSet.chainComplex_hom_ext
  intro s
  have htarget (i : Fin (n + 2)) :
      X.toSSetObjEquiv _ (r0 ((TopCat.toSSet.obj X).δ i s)) =
        X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i (r s)) := by
    ext z
    rw [TopCat.toSSetObjEquiv_δ_apply]
    exact ((K ((TopCat.toSSet.obj X).δ i s)).apply_one z).symm.trans
      ((n8 s i 1 z).symm.trans ((H s).apply_one (stdSimplex.map i.succAbove z)))
  let K' (i : Fin (n + 2)) := (K ((TopCat.toSSet.obj X).δ i s)).cast rfl (htarget i)
  have hcast (i : Fin (n + 2)) : elk R X (K' i) =
      elk R X (K ((TopCat.toSSet.obj X).δ i s)) := rfl
  have hb := adTk R X (H s) K' (n8 s)
  simp only [hcast] at hb
  have htop : (TopCat.toSSet.obj X).ιChainComplex s ≫
      g22 R X r H = elk R X (H s) := by
    exact Sigma.ι_desc (fun a => elk R X (H a)) s
  have jG (a : (TopCat.toSSet.obj X) _⦋n⦌) : (TopCat.toSSet.obj X).ιChainComplex a ≫
      g22 R X r0 K = elk R X (K a) := by
    exact Sigma.ι_desc (fun b => elk R X (K b)) a
  have hmap : (TopCat.toSSet.obj X).ιChainComplex s ≫ kAA R X r =
      (TopCat.toSSet.obj X).ιChainComplex (r s) := by
    exact Sigma.ι_desc (fun a => (TopCat.toSSet.obj X).ιChainComplex (r a)) s
  simpa only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, htop, SSet.ιChainComplex_d, Preadditive.sum_comp,
    Preadditive.zsmul_comp, jG, hmap] using hb
theorem adTn (R : C) (X : TopCat.{w}) {n : ℕ}
    (r : (TopCat.toSSet.obj X) _⦋n + 1⦌ → (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (r0 : (TopCat.toSSet.obj X) _⦋n⦌ → (TopCat.toSSet.obj X) _⦋n⦌)
    (H : ∀ s, ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ (r s)))
    (K : ∀ s, ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ (r0 s)))
    (n8 : ∀ (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (i : Fin (n + 2))
      (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
      H s (t, stdSimplex.map i.succAbove z) = K ((TopCat.toSSet.obj X).δ i s) (t, z))
    {A : C} (z : A ⟶ ((TopCat.toSSet.obj X).chainComplex R).X (n + 1))
    (hz : z ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n = 0) :
    z - z ≫ kAA R X r =
      (z ≫ g22 R X r H) ≫
        ((TopCat.toSSet.obj X).chainComplex R).d (n + 2) (n + 1) := by
  have hb := congrArg (fun a => z ≫ a)
    (adTm R X r r0 H K n8)
  simpa only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hz, zero_comp, add_zero] using hb.symm
end Poincare.Topology
end
section
open CategoryTheory Simplicial
open scoped Topology
universe u
namespace Poincare.Topology
theorem nyl (n : Nat) (i : Fin (n + 2)) :
    Function.Injective (stdSimplex.map (S := Real) i.succAbove) := by
  intro z w h
  apply Subtype.ext
  funext l
  calc
    z l = stdSimplex.map i.succAbove z (i.succAbove l) :=
      (diW n i z l).symm
    _ = stdSimplex.map i.succAbove w (i.succAbove l) :=
      DFunLike.congr_fun h (i.succAbove l)
    _ = w l := diW n i w l
theorem r5G (n : Nat) (j k : Fin (n + 3)) (hjk : j < k)
    (t : stdSimplex Real (Fin (n + 1))) :
    stdSimplex.map j.succAbove
      (stdSimplex.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove t) =
    stdSimplex.map k.succAbove
      (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove t) := by
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  apply congrArg (fun a : Fin (n + 1) → Fin (n + 3) => stdSimplex.map a t)
  funext l
  have h := Fin.succAbove_succAbove_succAbove_predAbove j
    (k.pred (Fin.ne_zero_of_lt hjk)) l
  rw [Fin.succAbove_pred_of_lt j k hjk, Fin.predAbove_pred_of_lt k j hjk] at h
  exact h.symm
theorem adSL (n : Nat) (j k : Fin (n + 3))
    (hjk : j < k) (z w : stdSimplex Real (Fin (n + 2)))
    (hzw : stdSimplex.map j.succAbove z = stdSimplex.map k.succAbove w) :
    ∃ t : stdSimplex Real (Fin (n + 1)),
      stdSimplex.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove t = z ∧
        stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove t = w := by
  have hzk : z (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
    calc
      z (k.pred (Fin.ne_zero_of_lt hjk)) =
          stdSimplex.map j.succAbove z (j.succAbove (k.pred (Fin.ne_zero_of_lt hjk))) :=
        (diW (n + 1) j z _).symm
      _ = stdSimplex.map j.succAbove z k := by rw [Fin.succAbove_pred_of_lt j k hjk]
      _ = stdSimplex.map k.succAbove w k := DFunLike.congr_fun hzw k
      _ = 0 := ghL (n + 1) k w
  obtain ⟨t, ht⟩ :=
    (g2N n (k.pred (Fin.ne_zero_of_lt hjk)) z).mpr hzk
  refine ⟨t, ht, nyl (n + 1) k ?_⟩
  rw [← r5G n j k hjk t, ht]
  exact hzw
theorem adSM (X : TopCat.{u}) (n : Nat) (i : Fin (n + 2))
    (f : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X))
    (hf : SSet.horn.IsCompatible f)
    (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i)
    (z w : stdSimplex Real (Fin (n + 1)))
    (hzw : stdSimplex.map j.succAbove z = stdSimplex.map k.succAbove w) :
    X.toSSetObjEquiv _ (SSet.yonedaEquiv (f j hj)) z =
      X.toSSetObjEquiv _ (SSet.yonedaEquiv (f k hk)) w := by
  cases n with
  | zero =>
    have hjk : j = k := by
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hk
      exact ha.symm.trans ((congrArg i.succAbove (Subsingleton.elim a b)).trans hb)
    subst k
    have h := nyl 0 j hzw
    subst w
    rfl
  | succ n =>
    let g (j : Fin (n + 3)) (hj : j ≠ i) :=
      X.toSSetObjEquiv _ (SSet.yonedaEquiv (f j hj))
    have hlt (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k)
        (z w : stdSimplex Real (Fin (n + 2)))
        (hzw : stdSimplex.map j.succAbove z = stdSimplex.map k.succAbove w) :
        g j hj z = g k hk w := by
      obtain ⟨t, htj, htk⟩ := adSL n j k hjk z w hzw
      have h := congrArg (fun a : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X =>
        X.toSSetObjEquiv _ (SSet.yonedaEquiv a) t) (hf j k hj hk hjk)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
        TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply, htj, htk] at h
      exact h
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · exact hlt j k hj hk hjk z w hzw
    · subst k
      have h := nyl (n + 1) j hzw
      subst w
      rfl
    · exact (hlt k j hk hj hjk w z hzw.symm).symm
theorem adSA (X : TopCat.{u}) :
    SSet.KanComplex (TopCat.toSSet.obj X) := by
  apply SSet.KanComplex.iff.mpr
  intro n i f hf
  obtain ⟨F, hF⟩ := adSN n i
    (fun j hj => X.toSSetObjEquiv _ (SSet.yonedaEquiv (f j hj)))
    (fun j k hj hk z w hzw => adSM X n i f hf j k hj hk z w hzw)
  refine ⟨SSet.yonedaEquiv.symm ((X.toSSetObjEquiv _).symm F), ?_⟩
  intro j hj
  apply SSet.yonedaEquiv.injective
  apply (X.toSSetObjEquiv _).injective
  ext z
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
  exact hF j hj z
end Poincare.Topology
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.Topology
open Metric Set
theorem r5m {n : ℕ}
    (x : Metric.sphere (0 : Qa ℝ (Fin (n + 1))) 1) :
    Nonempty ((({x}ᶜ : Set
      (Metric.sphere (0 : Qa ℝ (Fin (n + 1))) 1))) ≃ₜ
      Qa ℝ (Fin n)) := by
  letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  refine ⟨(Homeomorph.setCongr (stereographic'_source (n := n) x).symm).trans
    (((stereographic' n x).toHomeomorphSourceTarget.trans
      (Homeomorph.setCongr (stereographic'_target (n := n) x))).trans
      (Homeomorph.Set.univ _))⟩
theorem ns6 {n : ℕ}
    (v : Metric.sphere (0 : Qa ℝ (Fin (n + 2))) 1) :
    Nonempty ((({v, -v}ᶜ : Set
      (Metric.sphere (0 : Qa ℝ (Fin (n + 2))) 1))) ≃ₜ
      ({0}ᶜ : Set (Qa ℝ (Fin (n + 1))))) := by
  letI : Fact
      (Module.finrank ℝ (Qa ℝ (Fin (n + 2))) = (n + 1) + 1) :=
    Fact.mk (by rw [finrank_euclideanSpace_fin])
  let e : Qe
      (Metric.sphere (0 : Qa ℝ (Fin (n + 2))) 1)
      (Qa ℝ (Fin (n + 1))) :=
    stereographic' (n + 1) (-v)
  have adRp : v ∈ e.source := by
    simp [e, stereographic'_source, ne_neg_of_mem_unit_sphere ℝ v]
  have hv_zero : e v = 0 := by
    dsimp [e, stereographic']
    exact
      (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (n + 1)
          (ne_zero_of_mem_unit_sphere (-v))).repr.map_eq_zero_iff.mpr
        (stereographic_neg_apply v)
  have hs : ({v, -v}ᶜ : Set
      (Metric.sphere (0 : Qa ℝ (Fin (n + 2))) 1)) ⊆ e.source := by
    intro x hx
    simp [e, stereographic'_source] at hx ⊢
    exact hx.2
  have himage :
      e '' ({v, -v}ᶜ : Set
        (Metric.sphere (0 : Qa ℝ (Fin (n + 2))) 1)) =
        ({0}ᶜ : Set (Qa ℝ (Fin (n + 1)))) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have adRq : x ∈ e.source := hs hx
      simp at hx ⊢
      intro hy
      have hxeq : x = v := e.injOn adRq adRp (by simp [hv_zero, hy])
      exact hx.1 hxeq
    · intro hy
      have adRr : y ≠ 0 := hy
      have gHL : y ∈ e.target := by simp [e, stereographic'_target]
      refine ⟨e.symm y, ?_, e.right_inv gHL⟩
      have adRs : e.symm y ∈ e.source := e.map_target gHL
      have adRt : e.symm y ≠ -v := by
        simpa [e, stereographic'_source] using adRs
      have adRu : e.symm y ≠ v := by
        intro hEq
        have : y = 0 := by rw [← e.right_inv gHL, hEq, hv_zero]
        exact adRr this
      simp [adRu, adRt]
  exact ⟨e.homeomorphOfImageSubsetSource hs himage⟩
def by8 (k : ℕ) :
    Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩
def i8Y (k : ℕ) :
    Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1 :=
  ⟨EuclideanSpace.single 1 1, by simp⟩
private theorem adRv (k : ℕ) :
    i8Y k ≠ by8 k := by
  intro h
  have h0 := congrArg
    (fun x : Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1 =>
      (x : Qa ℝ (Fin (k + 3))) 0) h
  simp [i8Y, by8] at h0
private theorem adRw (k : ℕ) :
    i8Y k ≠ -by8 k := by
  intro h
  have h0 := congrArg
    (fun x : Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1 =>
      (x : Qa ℝ (Fin (k + 3))) 0) h
  simp [i8Y, by8] at h0
private theorem adRx (k : ℕ) :
    by8 k ≠ -by8 k :=
  ne_neg_of_mem_unit_sphere ℝ (by8 k)
private theorem kAs
    (k : ℕ) (v : Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1) :
    Jj ({v}ᶜ : Set
      (Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1)) := by
  obtain ⟨e⟩ := r5m (n := k + 2) v
  letI : PathConnectedSpace
      ({v}ᶜ : Set (Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1)) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
private theorem r5n
    (k : ℕ) (v : Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1) :
    IsSimplyConnected ({v}ᶜ : Set
      (Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1)) := by
  obtain ⟨e⟩ := r5m (n := k + 2) v
  exact e.toHomotopyEquiv.simplyConnectedSpace
private theorem r5o (k : ℕ) :
    Jj ({by8 k, -by8 k}ᶜ : Set
      (Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1)) := by
  obtain ⟨e⟩ := ns6
    (n := k + 1) (by8 k)
  have hrank :
      1 < Module.rank ℝ (Qa ℝ (Fin (k + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < k + 2 by omega)
  have h4Q : Jj
      ({0}ᶜ : Set (Qa ℝ (Fin (k + 2)))) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  letI : PathConnectedSpace
      ({0}ᶜ : Set (Qa ℝ (Fin (k + 2)))) :=
    isPathConnected_iff_pathConnectedSpace.mp h4Q
  letI : PathConnectedSpace
      ({by8 k, -by8 k}ᶜ : Set
        (Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1)) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
def r5p (k : ℕ) :
    nye (i8Y k) Bool where
  carrier
    | false => {by8 k}ᶜ
    | true => {-by8 k}ᶜ
  isOpen i := by
    cases i <;> exact isOpen_compl_singleton
  cover := by
    intro x _
    by_cases hx : x = by8 k
    · refine Set.mem_iUnion.2 ⟨true, ?_⟩
      subst x
      exact adRx k
    · refine Set.mem_iUnion.2 ⟨false, ?_⟩
      exact hx
  aKG i := by
    cases i
    · exact adRv k
    · exact adRw k
  mPU i := by
    cases i
    · exact kAs k (by8 k)
    · exact kAs k (-by8 k)
  r5i i j := by
    cases i <;> cases j
    · simpa [inter_self] using
        kAs k (by8 k)
    · rw [show {by8 k}ᶜ ∩ {-by8 k}ᶜ =
          {by8 k, -by8 k}ᶜ by
        ext x
        simp]
      exact r5o k
    · rw [show {-by8 k}ᶜ ∩ {by8 k}ᶜ =
          {by8 k, -by8 k}ᶜ by
        ext x
        simp [and_comm]]
      exact r5o k
    · simpa [inter_self] using
        kAs k (-by8 k)
private theorem adRy (k : ℕ) :
    ∀ i, IsSimplyConnected ((r5p k).carrier i) := by
  intro i
  cases i
  · exact r5n k (by8 k)
  · exact r5n k (-by8 k)
theorem dbA (k : ℕ) :
    SimplyConnectedSpace
      (Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1) := by
  have hpc : Jj
      (Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1) := by
    have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin (k + 3))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (show 1 < k + 3 by omega)
    exact isPathConnected_sphere hrank 0 zero_le_one
  letI : PathConnectedSpace
      (Metric.sphere (0 : Qa ℝ (Fin (k + 3))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp hpc
  exact adQ9
    (r5p k)
    (adRy k)
theorem eG2 {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace
      (Metric.sphere (0 : Qa ℝ (Fin (n + 1))) 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hdim : 2 + k + 1 = k + 3 := by omega
  rw [hdim]
  exact dbA k
end Poincare.Topology
end
end
section
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology
noncomputable section
private theorem adSp
    (F : Jd Int →* Jd Int) (hsurj : Function.Surjective F) :
    Function.Injective F := by
  have oA (z : Int) :
      (F (Multiplicative.ofAdd z)).toAdd =
        z * (F (Multiplicative.ofAdd 1)).toAdd := by
    have h := congrArg Multiplicative.toAdd
      (map_zpow F (Multiplicative.ofAdd (1 : Int)) z)
    simpa [← ofAdd_zsmul, Int.zsmul_eq_mul] using h
  have hne : (F (Multiplicative.ofAdd 1)).toAdd ≠ 0 := by
    intro hzero
    obtain ⟨a, ha⟩ := hsurj (Multiplicative.ofAdd 1)
    have h := oA a.toAdd
    simp only [ofAdd_toAdd, ha, toAdd_ofAdd, hzero,
      mul_zero] at h
    exact one_ne_zero h
  intro a b hab
  change a.toAdd = b.toAdd
  apply mul_right_cancel₀ hne
  rw [← oA, ← oA]
  exact congrArg Multiplicative.toAdd hab
private theorem adSq
    {G : Type u} [Group G] {H : Type v} [Group H]
    (eG : G ≃* Jd Int) (eH : H ≃* Jd Int)
    (F : G →* H) (a : G) (ha : eH (F a) = Multiplicative.ofAdd 1) :
    Function.Bijective F := by
  have hsurj : Function.Surjective F := by
    intro b
    refine ⟨a ^ (eH b).toAdd, eH.injective ?_⟩
    rw [map_zpow, map_zpow, ha]
    simp [← ofAdd_zsmul]
  let ZF : Jd Int →* Jd Int :=
    eH.toMonoidHom.comp (F.comp eG.symm.toMonoidHom)
  have hZF : Function.Injective ZF := adSp ZF
    (eH.surjective.comp (hsurj.comp eG.symm.surjective))
  refine ⟨?_, hsurj⟩
  intro a b hab
  apply eG.injective
  apply hZF
  simpa only [ZF, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] using congrArg eH hab
theorem adGG
    {S : Type u} [Qb S]
    {Y : Type v} [Qb Y]
    (n : Nat) (q : C((Fin (n + 1) → unitInterval), S))
    (hq : _root_.Topology.IsQuotientMap q)
    (aiS : ∀ a b, q a = q b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1))))
    (y0 : Y)
    (eS : HomotopyGroup.Pi (n + 1) S (q (fun _ => 0)) ≃* Jd Int)
    (eY : HomotopyGroup.Pi (n + 1) Y y0 ≃* Jd Int) :
    ∃ f : C(S, Y), f (q (fun _ => 0)) = y0 ∧
      Function.Bijective (daY n f (q (fun _ => 0))) := by
  let zero : Fin (n + 1) → unitInterval := fun _ => 0
  let s0 : S := q zero
  have hz : zero ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  have cy0 (z : Fin (n + 1) → unitInterval)
      (h : z ∈ Cube.boundary (Fin (n + 1))) : q z = s0 :=
    (aiS z zero).mpr (Or.inr ⟨h, hz⟩)
  let b : GenLoop (Fin (n + 1)) S s0 := ⟨q, cy0⟩
  obtain ⟨a, ha⟩ := Quotient.exists_rep (eY.symm (Multiplicative.ofAdd 1))
  have hgen : eY (Quotient.mk _ a) = Multiplicative.ofAdd 1 := by
    rw [ha]
    exact eY.apply_symm_apply _
  have adSr (f : C(S, Y)) (hbase : f s0 = y0)
      (hfa : ∀ z, f (q z) = a z) :
      Function.Bijective (daY n f s0) := by
    subst y0
    apply adSq eS eY (daY n f s0)
      (Quotient.mk _ b)
    have he : bMP n f s0 b = a := by
      apply GenLoop.ext
      exact hfa
    change eY (Quotient.mk _ (bMP n f s0 b)) = Multiplicative.ofAdd 1
    rw [he]
    exact hgen
  have xg : Function.FactorsThrough a.val q := by
    intro z w h
    rcases (aiS z w).mp h with rfl | ⟨hz', hw⟩
    · rfl
    · exact (GenLoop.boundary a z hz').trans (GenLoop.boundary a w hw).symm
  let f : C(S, Y) := hq.lift a.val xg
  have hfa (z : Fin (n + 1) → unitInterval) : f (q z) = a z :=
    DFunLike.congr_fun (hq.lift_comp a.val xg) z
  have hbase : f s0 = y0 := (hfa zero).trans (GenLoop.boundary a zero hz)
  exact ⟨f, hbase, adSr f hbase hfa⟩
end
end Poincare.Topology
end
section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => sphere (0 : E3) 1
theorem z2g {a : E3} (ha : ‖a‖ < 1) :
    ∃ (η : ℝ) (F : Qq (𝓡 3) (𝓡 3) E3 E3 ∞),
      0 < η ∧ F 0 = a ∧ F '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ (q : S2) (t : ℝ), |t| < η → F (Real.exp t • (q : E3)) = Real.exp t • (q : E3) := by
  obtain ⟨r, F, hr, hr1, hF0, hfix⟩ := qBK ha
  have hball : F '' closedBall 0 1 = closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_contra hy
      have hnorm : 1 < ‖F x‖ := by simpa using hy
      have heq : F x = x := F.injective (hfix (F x) (hr1.le.trans hnorm.le))
      exact hy (heq.symm ▸ hx)
    · intro hy
      refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
      by_contra hx
      have hnorm : 1 < ‖F.symm y‖ := by simpa using hx
      have heq : y = F.symm y := (F.apply_symm_apply y).symm.trans
        (hfix (F.symm y) (hr1.le.trans hnorm.le))
      exact hx (heq ▸ hy)
  let η := -Real.log r / 2
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  have hη : 0 < η := by dsimp [η]; linarith
  have hrη : r < Real.exp (-η) := by
    rw [← Real.exp_log hr]
    apply Real.exp_lt_exp.mpr
    dsimp [η]
    linarith
  refine ⟨η, F, hη, hF0, hball, ?_⟩
  intro q t ht
  apply hfix
  have hrt : r < Real.exp t := hrη.trans (Real.exp_lt_exp.mpr (abs_lt.mp ht).1)
  simpa [norm_smul, Real.norm_eq_abs, Real.abs_exp] using hrt.le
theorem z2h
    {M : Type*} [Qb M] [Qg E3 M]
    (b : Qe E3 M)
    (hs : closedBall 0 1 ⊆ b.source)
    (hb : Qi (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qi (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    {p : M} (hp : p ∈ b '' ball 0 1) :
    ∃ (η : ℝ) (c : Qe E3 M),
      0 < η ∧ closedBall 0 1 ⊆ c.source ∧ c.target = b.target ∧
      Qi (𝓡 3) (𝓡 3) ∞ c c.source ∧
      Qi (𝓡 3) (𝓡 3) ∞ c.symm c.target ∧
      c '' closedBall 0 1 = b '' closedBall 0 1 ∧ c 0 = p ∧
      ∀ (q : S2) (t : ℝ), |t| < η →
        (Real.exp t • (q : E3) ∈ c.source ↔ Real.exp t • (q : E3) ∈ b.source) ∧
        c (Real.exp t • (q : E3)) = b (Real.exp t • (q : E3)) := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨η, F, hη, hF0, bpQ, hfix⟩ := z2g (mem_ball_zero_iff.mp ha)
  let c := F.toHomeomorph.toOpenPartialHomeomorph.trans b
  refine ⟨η, c, hη, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨mem_univ _, hs (bpQ ▸ mem_image_of_mem F hx)⟩
  · simp [c]
  · exact hb.comp F.contMDiff.contMDiffOn inter_subset_right
  · exact F.symm.contMDiff.comp_contMDiffOn (hbi.mono inter_subset_left)
  · change (b ∘ F) '' closedBall 0 1 = b '' closedBall 0 1
    calc
      (b ∘ F) '' closedBall 0 1 = b '' (F '' closedBall 0 1) :=
        (image_image (⇑b) (⇑F) _).symm
      _ = b '' closedBall 0 1 := by rw [bpQ]
  · change b (F 0) = b a
    rw [hF0]
  · intro q t ht
    constructor
    · change (Real.exp t • (q : E3) ∈ univ ∧ F (Real.exp t • (q : E3)) ∈ b.source) ↔ _
      simp only [mem_univ, true_and, hfix q t ht]
    · change b (F (Real.exp t • (q : E3))) = _
      rw [hfix q t ht]
end Poincare
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
def mx1 (F : Qq (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hF : F 0 = 0) : Qq (𝓡 3) (𝓡 3)
      a4O a4O ∞ := by
  have hi : F.symm 0 = 0 := by
    simpa only [hF] using F.symm_apply_apply 0
  let e : a4O ≃ a4O :=
    { toFun := fun x => ⟨F x, fun hx => x.property (F.injective (hx.trans hF.symm))⟩
      invFun := fun x => ⟨F.symm x, fun hx => x.property (F.symm.injective (hx.trans hi.symm))⟩
      left_inv := fun x => Subtype.ext (F.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (F.apply_symm_apply x) }
  refine ⟨e, ?_, ?_⟩
  · apply (ContMDiff.subtypeVal_comp_iff a4O e).mp
    exact F.contMDiff.comp contMDiff_subtype_val
  · apply (ContMDiff.subtypeVal_comp_iff a4O e.symm).mp
    exact F.symm.contMDiff.comp contMDiff_subtype_val
@[simp] theorem afwh
    (F : Qq (𝓡 3) (𝓡 3) E3 E3 ∞) (hF : F 0 = 0)
    (x : a4O) : (mx1 F hF x : E3) = F x := rfl
theorem qBN
    (F : Qq (𝓡 3) (𝓡 3) E3 E3 ∞)
    (lU : (0 : E3) ∈ F '' ball 0 1) :
    ∃ G : Qq (𝓡 3) (𝓡 3) E3 E3 ∞,
      G 0 = 0 ∧ ∀ q ∈ sphere (0 : E3) 1, G q = F q := by
  have ha : ‖F.symm 0‖ < 1 := by
    obtain ⟨x, hx, heq⟩ := lU
    rw [← heq, F.symm_apply_apply]
    simpa [mem_ball, dist_zero_right] using hx
  obtain ⟨r, D, -, hr, hD, hfix⟩ := qBK ha
  refine ⟨D.trans F, ?_, ?_⟩
  · change F (D 0) = 0
    rw [hD, F.apply_symm_apply]
  · intro q hq
    have bHB : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
    change F (D q) = F q
    rw [hfix q (by simpa only [bHB] using hr.le)]
theorem z1e
    (F : Qq (𝓡 3) (𝓡 3) E3 E3 ∞)
    (A B : Set E3) (hA : IsPreconnected A) (hB : IsPreconnected B)
    (kO : (0 : E3) ∉ F '' sphere 0 1)
    (hcover : A ∪ B = {0}ᶜ \ (F '' sphere 0 1))
    (alQ : ∀ L : Set E3, Qz L → L ⊆ {0}ᶜ →
      ¬ A ⊆ L ∧ ¬ B ⊆ L) :
    ∃ G : Qq CylModel (𝓡 3) (S2 × ℝ) a4O ∞,
      ∀ q : S2, (G (q, 0) : E3) = F q := by
  let K := F '' closedBall (0 : E3) 1
  have hK : Qz K := (isCompact_closedBall 0 1).image F.continuous
  have hint : interior K = F '' ball 0 1 := by
    change interior (F.toHomeomorph '' closedBall (0 : E3) 1) = _
    rw [← F.toHomeomorph.image_interior, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    rfl
  have cW : frontier K = F '' sphere 0 1 := by
    change frontier (F.toHomeomorph '' closedBall (0 : E3) 1) = _
    rw [← F.toHomeomorph.image_frontier, frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    rfl
  have hnonempty : (interior K).Nonempty := by
    rw [hint]
    exact ⟨F 0, mem_image_of_mem F (mem_ball_self zero_lt_one)⟩
  have lU : (0 : E3) ∈ F '' ball 0 1 := by
    rw [← hint]
    apply Topology.z07 hK hnonempty
      (by simpa [cW] using kO) hA hB
      (by simpa [cW] using hcover) alQ
  obtain ⟨G, hG0, fZf⟩ := qBN F lU
  refine ⟨bBi.trans (mx1 G hG0), ?_⟩
  intro q
  change G (bBi (q, 0) : E3) = F q
  rw [iJU]
  exact fZf q q.property
end Poincare
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Manifold
namespace Poincare.Manifold.dsF
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
private theorem f4u
    {X : Type*} [Qd X] [Qf ℝ X]
    {f g : X → ℝ} (hf : Qh ℝ ∞ f) (hg : Qh ℝ ∞ g) :
    Qh ℝ ∞ (fun x => (!₂[f x, g x] : E₂)) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg
theorem z1w
    (f : (ℝ × ℝ) × ℝ → ℝ) (hf : Qh ℝ ∞ f)
    (hpos : ∀ q t, 0 < deriv (fun s => f (q, s)) t)
    (hbound : ∀ q, ∃ M : ℝ, ∀ t, |f (q, t) - t| ≤ M) :
    ∃ U : ℝ → Qq (𝓡 2) (𝓡 2) E₂ E₂ ∞,
      Qh ℝ ∞ (fun z : ℝ × E₂ => U z.1 z.2) ∧
      ∀ p z, U p z = !₂[z 0, f ((p, z 0), z 1)] := by
  have hbij (q : ℝ × ℝ) : Function.Bijective (fun t => f (q, t)) :=
    j5E
      (hf.comp (contDiff_const.prodMk contDiff_id)).continuous (hpos q) (hbound q)
  obtain ⟨g, hg, hfg, hgf⟩ := iGZ hf hbij
    (fun q t => (hpos q t).ne')
  let A : ℝ × E₂ → E₂ := fun z => !₂[z.2 0, f ((z.1, z.2 0), z.2 1)]
  let B : ℝ × E₂ → E₂ := fun z => !₂[z.2 0, g ((z.1, z.2 0), z.2 1)]
  have aae : Qh ℝ ∞
      (fun z : ℝ × E₂ => ((z.1, z.2 0), z.2 1)) :=
    (contDiff_fst.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
  have hA : Qh ℝ ∞ A := f4u
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd) (hf.comp aae)
  have hB : Qh ℝ ∞ B := f4u
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd) (hg.comp aae)
  let U (p : ℝ) : Qq (𝓡 2) (𝓡 2) E₂ E₂ ∞ := {
    toEquiv := {
      toFun := fun z => A (p, z)
      invFun := fun z => B (p, z)
      left_inv := by
        intro z
        ext i
        fin_cases i <;> simp [A, B, hgf]
      right_inv := by
        intro z
        ext i
        fin_cases i <;> simp [A, B, hfg] }
    contMDiff_toFun := (hA.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    contMDiff_invFun := (hB.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  exact ⟨U, hA, fun _ _ => rfl⟩
theorem z1x
    (f : (ℝ × ℝ) × ℝ → ℝ) (hf : Qh ℝ ∞ f)
    (hpos : ∀ q t, 0 < deriv (fun s => f (q, s)) t)
    (hbound : ∀ q, ∃ M : ℝ, ∀ t, |f (q, t) - t| ≤ M) :
    ∃ U : ℝ → Qq (𝓡 2) (𝓡 2) E₂ E₂ ∞,
      Qh ℝ ∞ (fun z : ℝ × E₂ => U z.1 z.2) ∧
      ∀ p z, U p z = !₂[f ((p, z 1), z 0), z 1] := by
  have hbij (q : ℝ × ℝ) : Function.Bijective (fun t => f (q, t)) :=
    j5E
      (hf.comp (contDiff_const.prodMk contDiff_id)).continuous (hpos q) (hbound q)
  obtain ⟨g, hg, hfg, hgf⟩ := iGZ hf hbij
    (fun q t => (hpos q t).ne')
  let A : ℝ × E₂ → E₂ := fun z => !₂[f ((z.1, z.2 1), z.2 0), z.2 1]
  let B : ℝ × E₂ → E₂ := fun z => !₂[g ((z.1, z.2 1), z.2 0), z.2 1]
  have aae : Qh ℝ ∞
      (fun z : ℝ × E₂ => ((z.1, z.2 1), z.2 0)) :=
    (contDiff_fst.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)
  have hA : Qh ℝ ∞ A := f4u (hf.comp aae)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
  have hB : Qh ℝ ∞ B := f4u (hg.comp aae)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
  let U (p : ℝ) : Qq (𝓡 2) (𝓡 2) E₂ E₂ ∞ := {
    toEquiv := {
      toFun := fun z => A (p, z)
      invFun := fun z => B (p, z)
      left_inv := by
        intro z
        ext i
        fin_cases i <;> simp [A, B, hgf]
      right_inv := by
        intro z
        ext i
        fin_cases i <;> simp [A, B, hfg] }
    contMDiff_toFun := (hA.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    contMDiff_invFun := (hB.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  exact ⟨U, hA, fun _ _ => rfl⟩
end Poincare.Manifold.dsF
end
end
section
open Set Metric Topology
namespace PoincareMT.M25.abJ
theorem adlR
    {X : Type*} [Qb X] {C U V : Set X} {q : X}
    (e : X ≃ₜ (ℝ × ℝ)) (hU : IsOpen U) (hqU : q ∈ U) (hq : q ∈ C)
    (heC : ∀ z ∈ U, z ∈ C ↔ (e z).2 = 0) (hV : IsOpen V) (hqV : q ∈ V) :
    ∃ W A B : Set X, IsOpen W ∧ q ∈ W ∧ W ⊆ U ∩ V ∧
      IsConnected A ∧ IsConnected B ∧ A ∪ B = W \ C ∧
      C ∩ W ⊆ closure A ∧ C ∩ W ⊆ closure B := by
  have ajO : (e q).2 = 0 := (heC q hqU).mp hq
  obtain ⟨r, hr, klz⟩ := Metric.isOpen_iff.mp (e.isOpenMap (U ∩ V) (hU.inter hV))
    (e q) (mem_image_of_mem e ⟨hqU, hqV⟩)
  let a := (e q).1
  let R : Set (ℝ × ℝ) := Ioo (a - r) (a + r) ×ˢ Ioo (-r) r
  let A0 : Set (ℝ × ℝ) := Ioo (a - r) (a + r) ×ˢ Ioo (-r) 0
  let B0 : Set (ℝ × ℝ) := Ioo (a - r) (a + r) ×ˢ Ioo 0 r
  have dWb : R = ball (e q) r := by
    have heq : e q = (a, 0) := Prod.ext rfl ajO
    rw [heq, ← ball_prod_same, Real.ball_eq_Ioo, Real.ball_zero_eq_Ioo]
  have e6z : e ⁻¹' R ⊆ U ∩ V := by
    intro z hz
    obtain ⟨w, hw, hew⟩ := klz (dWb ▸ hz)
    exact e.injective hew ▸ hw
  have har : a - r < a + r := by linarith
  have hAr : A0 ⊆ R := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hr⟩
  have hBr : B0 ⊆ R := fun z hz => ⟨hz.1, (neg_neg_of_pos hr).trans hz.2.1, hz.2.2⟩
  refine ⟨e ⁻¹' R, e ⁻¹' A0, e ⁻¹' B0,
    (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous, ?_, e6z, ?_, ?_, ?_, ?_, ?_⟩
  · change e q ∈ R
    rw [dWb]
    exact mem_ball_self hr
  · exact e.isConnected_preimage.mpr
      ((isConnected_Ioo har).prod (isConnected_Ioo (neg_neg_of_pos hr)))
  · exact e.isConnected_preimage.mpr ((isConnected_Ioo har).prod (isConnected_Ioo hr))
  · apply subset_antisymm
    · rintro z (hz | hz)
      · refine ⟨hAr hz, ?_⟩
        intro hzC
        exact hz.2.2.ne ((heC z (e6z (hAr hz)).1).mp hzC)
      · refine ⟨hBr hz, ?_⟩
        intro hzC
        exact hz.2.1.ne' ((heC z (e6z (hBr hz)).1).mp hzC)
    · rintro z ⟨hz, hzC⟩
      have hz0 : (e z).2 ≠ 0 := fun hez => hzC ((heC z (e6z hz).1).mpr hez)
      rcases hz0.lt_or_gt with hneg | hpos
      · exact Or.inl ⟨hz.1, hz.2.1, hneg⟩
      · exact Or.inr ⟨hz.1, hpos, hz.2.2⟩
  · rintro z ⟨hzC, hzR⟩
    rw [← e.preimage_closure]
    change e z ∈ closure A0
    rw [closure_prod_eq, closure_Ioo har.ne, closure_Ioo (neg_neg_of_pos hr).ne]
    exact ⟨⟨hzR.1.1.le, hzR.1.2.le⟩, by
      rw [(heC z (e6z hzR).1).mp hzC]
      exact ⟨(neg_neg_of_pos hr).le, le_rfl⟩⟩
  · rintro z ⟨hzC, hzR⟩
    rw [← e.preimage_closure]
    change e z ∈ closure B0
    rw [closure_prod_eq, closure_Ioo har.ne, closure_Ioo hr.ne]
    exact ⟨⟨hzR.1.1.le, hzR.1.2.le⟩, by
      rw [(heC z (e6z hzR).1).mp hzC]
      exact ⟨le_rfl, hr.le⟩⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ
variable {E : Type*}
def adlO (f : E × ℝ → ℝ) (tau : E → ℝ) (p : E × ℝ) : E × ℝ :=
  (p.1, cKZ (fun x => f (p.1, x)) (tau p.1) p.2)
variable [Qd E] [Qf ℝ E]
theorem adlP {f : E × ℝ → ℝ} {tau : E → ℝ}
    {n : ℕ∞ω} (hf : Qh ℝ n f) (kB : Qh ℝ n tau) :
    Qh ℝ n (fun p : E × ℝ =>
      cKZ (fun x => f (p.1, x)) (tau p.1) p.2) := by
  exact ((contDiff_const.sub (kB.comp contDiff_fst)).mul contDiff_snd).add
    ((kB.comp contDiff_fst).mul hf)
noncomputable def rUs [CompleteSpace E]
    {f : E × ℝ → ℝ} {tau : E → ℝ}
    (hf : Qh ℝ ∞ f) (kB : Qh ℝ ∞ tau)
    (nr3 : ∀ z, tau z ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ z x, 0 < deriv (fun y => f (z, y)) x)
    (a b : ℝ) (hfix : ∀ z x, x ≤ a ∨ b ≤ x → f (z, x) = x) :
    (E × ℝ) ≃ₘ[ℝ] (E × ℝ) := by
  apply ez5 (adlP hf kB)
  · intro z x
    have sO : Differentiable ℝ (fun y => f (z, y)) :=
      (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    rw [(mr8 (sO x).hasDerivAt (tau z)).deriv]
    exact iId (hpos z x) (nr3 z)
  · intro z
    exact qsa
      (hf.continuous.comp (continuous_const.prodMk continuous_id)) a b (hfix z) (tau z)
@[simp] theorem afCy [CompleteSpace E]
    {f : E × ℝ → ℝ} {tau : E → ℝ}
    (hf : Qh ℝ ∞ f) (kB : Qh ℝ ∞ tau)
    (nr3 : ∀ z, tau z ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ z x, 0 < deriv (fun y => f (z, y)) x)
    (a b : ℝ) (hfix : ∀ z x, x ≤ a ∨ b ≤ x → f (z, x) = x) (p : E × ℝ) :
    rUs hf kB nr3 hpos a b hfix p =
      adlO f tau p := rfl
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Metric Function
open scoped ContDiff
namespace PoincareMT.M25.abJ
theorem adk4
    (T : Qe
      ((ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)))
    (hInv : Qv ℝ ∞ T.symm T.target)
    {K : Set ℝ} (hK : Qz K)
    {c d : ℝ → ℝ → ℝ × ℝ} {l u : ℝ}
    (hc : Qm (fun p : ℝ × ℝ => c p.1 p.2) (K ×ˢ Icc l u))
    (hd : ∀ z ∈ K, ∀ s ∈ Icc l u, Ql (c z) (d z s) s)
    (hcont : Qm (fun p : ℝ × ℝ => d p.1 p.2) (K ×ˢ Icc l u))
    (htarget : ∀ z ∈ K, ∀ s ∈ Icc l u, ((z, 0), c z s) ∈ T.target)
    (r8 : ∀ z ∈ K, ∀ s : ℝ, (T.symm ((z, 0), c z s)).2.1 = s)
    (hzero : ∀ z ∈ K, ∀ s ∈ Icc l u, (T.symm ((z, 0), c z s)).2.2 = 0)
    {A : ℝ} (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ K, ∀ a ∈ Icc l u, ∀ b ∈ Icc l u, a < b → b - a < δ →
        let L : ℝ → ℝ × ℝ := AffineMap.lineMap (c z a) (c z b)
        let P : ℝ × (ℝ × ℝ) → ℝ :=
          fun p => (T.symm ((p.1, 0), p.2)).2.1
        let f : ℝ → ℝ := fun t => P (z, L t)
        (∀ t ∈ Icc (0 : ℝ) 1,
          ((z, 0), L t) ∈ T.target ∧
          0 < fderiv ℝ P (z, L t) (0, slope (c z) a b) ∧
          |(T.symm ((z, 0), L t)).2.2| < A) ∧
        StrictMonoOn f (Icc (0 : ℝ) 1) ∧
        f '' Icc (0 : ℝ) 1 = Icc a b := by
  let j : (ℝ × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun p => ((p.1, 0), p.2)
  let V : Set (ℝ × (ℝ × ℝ)) := j ⁻¹' T.target
  let P : ℝ × (ℝ × ℝ) → ℝ :=
    fun p => (T.symm ((p.1, 0), p.2)).2.1
  let H : ℝ × (ℝ × ℝ) → ℝ :=
    fun p => (T.symm ((p.1, 0), p.2)).2.2
  have hj : Qh ℝ ∞ j := by
    have fO : Qh ℝ ∞
        (fun p : ℝ × (ℝ × ℝ) => (p.1, (0 : ℝ))) :=
      contDiff_fst.prodMk (contDiff_const :
        Qh ℝ ∞ (fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ)))
    simpa only [j] using fO.prodMk contDiff_snd
  have hV : IsOpen V := T.open_target.preimage hj.continuous
  have aae : Qv ℝ ∞ (fun p => T.symm (j p)) V := by
    apply hInv.comp hj.contDiffOn
    intro p hp
    exact hp
  have hP : Qv ℝ ∞ P V := by
    simpa only [P, j] using aae.snd.fst
  have hH : Qv ℝ ∞ H V := by
    simpa only [H, j] using aae.snd.snd
  let S : ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) → (ℝ × (ℝ × ℝ)) :=
    fun q => (q.1.1, q.2.1)
  let B : Set ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) := S ⁻¹' V
  let J : ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ :=
    fun q => fderiv ℝ P (S q) (0, q.2.2)
  let N : ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ := fun q => H (S q)
  have hS : Qh ℝ ∞ S := by
    simpa only [S] using contDiff_fst.fst.prodMk contDiff_snd.fst
  have hB : IsOpen B := hV.preimage hS.continuous
  have hfd : Qm (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ P p) V := by
    exact hP.continuousOn_fderiv_of_isOpen hV (by simp)
  have hJ : Qm J B := by
    have hbase : Qm (fun q => fderiv ℝ P (S q)) B :=
      hfd.comp hS.continuous.continuousOn (fun _ hq => hq)
    exact hbase.clm_apply ((continuous_const.prodMk continuous_snd.snd).continuousOn)
  have hN : Qm N B := hH.continuousOn.comp hS.continuous.continuousOn
    (fun _ hq => hq)
  let W : Set ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    B ∩ J ⁻¹' Ioi 0 ∩ (B ∩ N ⁻¹' Ioo (-A) A)
  have hW : IsOpen W := by
    have hJ' : IsOpen (B ∩ J ⁻¹' Ioi 0) :=
      hJ.isOpen_inter_preimage hB isOpen_Ioi
    have hN' : IsOpen (B ∩ N ⁻¹' Ioo (-A) A) :=
      hN.isOpen_inter_preimage hB (isOpen_Ioo)
    exact hJ'.inter hN'
  have hbase : ∀ z ∈ K, ∀ s ∈ Icc l u,
      ((z, s), (c z s, d z s)) ∈ W := by
    intro z hz s hs
    have hmem : (z, c z s) ∈ V := by
      change ((z, 0), c z s) ∈ T.target
      exact htarget z hz s hs
    have atI : fderiv ℝ P (z, c z s) (0, d z s) = 1 := by
      have hp : Qr P (fderiv ℝ P (z, c z s)) (z, c z s) :=
        (hP.contDiffAt (hV.mem_nhds hmem)).differentiableAt (by simp) |>.hasFDerivAt
      have hconst : Qr (fun _ : ℝ => z) (0 : ℝ →L[ℝ] ℝ) s :=
        hasFDerivAt_const z s
      have hcp := hconst.prodMk (hd z hz s hs).hasFDerivAt
      have hc := hp.comp s hcp
      have hid : Ql (fun v : ℝ => v) 1 s := hasDerivAt_id s
      have hcomp : Ql (fun v : ℝ => P (z, c z v))
          ((fderiv ℝ P (z, c z s)) (0, d z s)) s := by
        simpa [Function.comp_def] using hc.hasDerivAt
      exact (hid.unique (by simpa only [P, r8 z hz] using hcomp)).symm
    have hzero' : H (z, c z s) = 0 := hzero z hz s hs
    have cEf : N ((z, s), (c z s, d z s)) ∈ Ioo (-A) A := by
      change -A < H (z, c z s) ∧ H (z, c z s) < A
      rw [hzero']
      exact ⟨by linarith, hA⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, cEf⟩⟩
    · change (z, c z s) ∈ V
      exact hmem
    · change 0 < (fderiv ℝ P (z, c z s)) (0, d z s)
      rw [atI]
      norm_num
    · change (z, c z s) ∈ V
      exact hmem
  obtain ⟨δ, hδ, tO⟩ := qsq hK hc
    (fun z hz s hs => (hd z hz s hs).hasDerivWithinAt) hcont hW hbase
  refine ⟨δ, hδ, ?_⟩
  intro z hz a ha b hb hab aIG
  let L : ℝ → ℝ × ℝ := AffineMap.lineMap (c z a) (c z b)
  let f : ℝ → ℝ := fun t => P (z, L t)
  have hch : ∀ t ∈ Icc (0 : ℝ) 1,
      ((z, a), (L t, slope (c z) a b)) ∈ W := by
    intro t ht
    exact tO z hz a ha b hb hab aIG t ht
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (z, L t) ∈ V := by
    intro t ht
    have hh := (hch t ht).1.1
    change (z, L t) ∈ V at hh
    exact hh
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < fderiv ℝ P (z, L t) (0, slope (c z) a b) := by
    intro t ht
    have hh := (hch t ht).1.2
    change 0 < (fderiv ℝ P (z, L t)) (0, slope (c z) a b) at hh
    exact hh
  have ju : ∀ t ∈ Icc (0 : ℝ) 1, |H (z, L t)| < A := by
    intro t ht
    have hh := (hch t ht).2.2
    change -A < H (z, L t) ∧ H (z, L t) < A at hh
    exact (abs_lt.mpr hh)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      Ql f (fderiv ℝ P (z, L t) (0, c z b - c z a)) t := by
    intro t ht
    have sO : Qs ℝ (fun y : ℝ × ℝ => P (z, y)) (L t) := by
      have hp := hP.contDiffAt (hV.mem_nhds (hmem t ht))
      exact (ContDiffAt.comp (g := P) (f := fun y : ℝ × ℝ => (z, y)) (L t)
        hp (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hh := sO.hasFDerivAt.comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := c z a) (b := c z b) (x := t))
    have eOa : Qr P (fderiv ℝ P (z, L t)) (z, L t) :=
      (hP.contDiffAt (hV.mem_nhds (hmem t ht))).differentiableAt (by simp) |>.hasFDerivAt
    have hpair := hasFDerivAt_prodMk_right (𝕜 := ℝ) z (L t)
    have heq := (eOa.comp (L t) hpair).fderiv
    have adk5 : (fderiv ℝ (fun y : ℝ × ℝ => P (z, y)) (L t))
        (c z b - c z a) = (fderiv ℝ P (z, L t)) (0, c z b - c z a) := by
      have hv := congrArg (fun q => q (c z b - c z a)) heq
      simpa [Function.comp_def] using hv
    have hh' : Ql (fun t => P (z, L t))
        ((fderiv ℝ (fun y : ℝ × ℝ => P (z, y)) (L t)) (c z b - c z a)) t := by
      simpa [Function.comp_def] using hh
    rw [adk5] at hh'
    exact hh'
  have hf : Qm f (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hder t ht).continuousAt.continuousWithinAt
  have hm : StrictMonoOn f (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hsec : (b - a) • slope (c z) a b = c z b - c z a := by
      simpa only [vsub_eq_sub] using sub_smul_slope (c z) a b
    have hdir : ((0 : ℝ), (b - a) • slope (c z) a b) =
        (b - a) • ((0 : ℝ), slope (c z) a b) := by ext <;> simp
    rw [(hder t ht').deriv, ← hsec, hdir, map_smul, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hab) (hpos t ht')
  have hf0 : f 0 = a := by
    change P (z, AffineMap.lineMap (c z a) (c z b) 0) = a
    rw [AffineMap.lineMap_apply_zero]
    exact r8 z hz a
  have hf1 : f 1 = b := by
    change P (z, AffineMap.lineMap (c z a) (c z b) 1) = b
    rw [AffineMap.lineMap_apply_one]
    exact r8 z hz b
  refine ⟨?_, hm, ?_⟩
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · change ((z, 0), L t) ∈ T.target
      have hh := hmem t ht
      change ((z, 0), L t) ∈ T.target at hh
      exact hh
    · exact hpos t ht
    · simpa only [H] using ju t ht
  · simpa only [hf0, hf1] using hf.image_Icc_of_monotoneOn (by norm_num) hm.monotoneOn
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function MeasureTheory
open scoped ContDiff Manifold Interval
namespace PoincareMT.M25.abJ
theorem adkL :
    ∃ S : ℝ → ℝ, Qh ℝ ∞ S ∧
      (∀ y, |y| ≤ 1 → S y = y) ∧
      (∀ y, 2 ≤ y → S y = S 2) ∧
      (∀ y, y ≤ -2 → S y = S (-2)) ∧
      ∀ y, 0 ≤ deriv S y ∧ deriv S y ≤ 1 := by
  let β : ℝ → ℝ := fun y => Real.smoothTransition (2 - y ^ 2)
  have hβ : Qh ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hone (y : ℝ) (hy : |y| ≤ 1) : β y = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hh := abs_le.mp hy
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith : 0 ≤ y + 1)]
  have hzero (y : ℝ) (hy : 2 ≤ |y|) : β y = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [sq_abs y, mul_nonneg (sub_nonneg.mpr hy) (by positivity : 0 ≤ |y| + 2)]
  let S : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..y, β x
  have hd (y : ℝ) : Ql S (β y) y :=
    (hβ.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
  have heq : deriv S = β := funext (fun y => (hd y).deriv)
  have hS : Qh ℝ ∞ S := contDiff_infty_iff_deriv.mpr
    ⟨fun y => (hd y).differentiableAt, by rw [heq]; exact hβ⟩
  refine ⟨S, hS, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hi : (∫ x in (0 : ℝ)..y, β x) = ∫ _ in (0 : ℝ)..y, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      apply hone
      exact abs_le.mpr (uIcc_subset_Icc (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
        (abs_le.mp hy) hx)
    simpa only [S, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hi
  · intro y hy
    have hi : (∫ x in (2 : ℝ)..y, β x) = 0 := by
      calc
        _ = ∫ _ in (2 : ℝ)..y, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hy] at hx
          exact hzero x (hx.1.trans (le_abs_self x))
        _ = 0 := by simp
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hβ.continuous.intervalIntegrable (μ := volume) 0 2)
      (hβ.continuous.intervalIntegrable (μ := volume) 2 y)
    rw [hi, add_zero] at ha
    exact ha.symm
  · intro y hy
    have hi : (∫ x in (-2 : ℝ)..y, β x) = 0 := by
      calc
        _ = ∫ _ in (-2 : ℝ)..y, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_ge hy] at hx
          exact hzero x (by linarith [neg_le_abs x, hx.2])
        _ = 0 := by simp
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hβ.continuous.intervalIntegrable (μ := volume) 0 (-2))
      (hβ.continuous.intervalIntegrable (μ := volume) (-2) y)
    rw [hi, add_zero] at ha
    exact ha.symm
  · intro y
    rw [heq]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem adkM {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ η : ℝ → ℝ, Qh ℝ ∞ η ∧
      (∀ y, |y| ≤ 1 → η y = y) ∧
      (∀ y, R ≤ |y| → η y = 0) ∧
      ∀ y, -ε ≤ deriv η y ∧ deriv η y ≤ 1 + ε := by
  obtain ⟨S, hS, iJ, j4, jG, hderiv⟩ := adkL
  let T := 2 + 1 / ε
  have hT : 2 < T := by dsimp [T]; linarith [one_div_pos.mpr hε]
  have aIi : 0 < T := by linarith
  have hden : 0 < 1 - 1 / T := by
    have hh : 1 / T < 1 := (div_lt_iff₀ aIi).mpr (by linarith)
    linarith
  have cQ : 1 / T ≤ ε * (1 - 1 / T) := by
    have he : T * ε = 2 * ε + 1 := by
      dsimp [T]
      rw [add_mul, one_div_mul_cancel hε.ne']
    apply (div_le_iff₀ aIi).mpr
    rw [mul_assoc, sub_mul, one_mul, one_div_mul_cancel aIi.ne']
    nlinarith
  let η : ℝ → ℝ := fun y => (S y - S (y / T)) / (1 - 1 / T)
  have hη : Qh ℝ ∞ η :=
    (hS.sub (hS.comp (contDiff_id.div_const T))).div_const _
  have hd (y : ℝ) : Ql η
      ((deriv S y - deriv S (y / T) / T) / (1 - 1 / T)) y := by
    have hs := (hS.differentiable (by simp) y).hasDerivAt
    have hs' := (hS.differentiable (by simp) (y / T)).hasDerivAt
    convert! (hs.sub (hs'.comp y ((hasDerivAt_id y).div_const T))).div_const
      (1 - 1 / T) using 1
    simp [div_eq_mul_inv]
  refine ⟨2 * T, by positivity, η, hη, ?_, ?_, ?_⟩
  · intro y hy
    have hyT : |y / T| ≤ 1 := by
      rw [abs_div, abs_of_pos aIi]
      exact (div_le_iff₀ aIi).mpr (by linarith)
    dsimp only [η]
    rw [iJ y hy, iJ (y / T) hyT]
    apply (div_eq_iff hden.ne').mpr
    ring
  · intro y hy
    dsimp only [η]
    by_cases hy0 : 0 ≤ y
    · rw [abs_of_nonneg hy0] at hy
      rw [j4 y (by linarith),
        j4 (y / T) ((le_div_iff₀ aIi).mpr (by linarith)), sub_self, zero_div]
    · rw [abs_of_neg (lt_of_not_ge hy0)] at hy
      rw [jG y (by linarith),
        jG (y / T) ((div_le_iff₀ aIi).mpr (by linarith)), sub_self, zero_div]
  · intro y
    rw [(hd y).deriv]
    have hlo : 0 ≤ deriv S (y / T) / T := div_nonneg (hderiv _).1 aIi.le
    have hhi : deriv S (y / T) / T ≤ 1 / T :=
      div_le_div_of_nonneg_right (hderiv _).2 aIi.le
    constructor
    · apply (le_div_iff₀ hden).mpr
      nlinarith [(hderiv y).1]
    · apply (div_le_iff₀ hden).mpr
      nlinarith [(hderiv y).2]
theorem adkN
    {V : Type*} [Qd V] [Qf ℝ V] [CompleteSpace V]
    (c : V → ℝ) (hc : Qh ℝ ∞ c) {m M : ℝ} (hm : 0 < m)
    (hbound : ∀ z, m ≤ c z ∧ c z ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∃ D : (V × ℝ) ≃ₘ[ℝ] (V × ℝ),
      (∀ p, (D p).1 = p.1) ∧
      (∀ z y, |y| ≤ 1 → D (z, y) = (z, c z * y)) ∧
      (∀ z y, R ≤ |y| → D (z, y) = (z, y)) ∧
      (∀ z, c z = 1 → ∀ y, D (z, y) = (z, y)) ∧
      ∃ η : ℝ → ℝ, Qh ℝ ∞ η ∧
        ∀ z y, D (z, y) = (z, y + (c z - 1) * η y) := by
  let m0 := min m 1
  let B := max M 1
  let ε := m0 / (2 * (B + 1))
  have hm0 : 0 < m0 := lt_min hm zero_lt_one
  have hB : 1 ≤ B := le_max_right _ _
  have hε : 0 < ε := div_pos hm0 (by positivity)
  have hεB : ε * (B + 1) = m0 / 2 := by
    dsimp only [ε]
    field_simp
  have cQ (z : V) : ε * |c z - 1| < min 1 (c z) := by
    have hcb : c z ≤ B := (hbound z).2.trans (le_max_left _ _)
    have hcz : 0 < c z := hm.trans_le (hbound z).1
    have habs : |c z - 1| ≤ B + 1 := by rw [abs_le]; constructor <;> linarith
    have hh := mul_le_mul_of_nonneg_left habs hε.le
    rw [hεB] at hh
    exact lt_of_le_of_lt hh (lt_of_lt_of_le (half_lt_self hm0)
      (le_min (min_le_right m 1) ((min_le_left m 1).trans (hbound z).1)))
  obtain ⟨R, hR, η, hη, iJ, hzero, fhZ⟩ := adkM hε
  let f : V × ℝ → ℝ := fun p => p.2 + (c p.1 - 1) * η p.2
  have hf : Qh ℝ ∞ f := contDiff_snd.add
    (((hc.comp contDiff_fst).sub contDiff_const).mul (hη.comp contDiff_snd))
  have hd (z : V) (y : ℝ) : Ql (fun s => f (z, s))
      (1 + (c z - 1) * deriv η y) y :=
    (hasDerivAt_id y).add
      (((hη.differentiable (by simp) y).hasDerivAt).const_mul (c z - 1))
  have hpos (z : V) (y : ℝ) : 0 < deriv (fun s => f (z, s)) y := by
    rw [(hd z y).deriv]
    by_cases hz : 1 ≤ c z
    · have hh := (cQ z).trans_le (min_le_left _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hh
      have hmul := mul_le_mul_of_nonneg_left (fhZ y).1 (sub_nonneg.mpr hz)
      nlinarith
    · have hz' : c z ≤ 1 := (lt_of_not_ge hz).le
      have hh := (cQ z).trans_le (min_le_right _ _)
      rw [abs_of_nonpos (sub_nonpos.mpr hz')] at hh
      have hmul := mul_le_mul_of_nonpos_left (fhZ y).2 (sub_nonpos.mpr hz')
      nlinarith
  have htail (z : V) (y : ℝ) (hy : y ≤ -R ∨ R ≤ y) : f (z, y) = y := by
    have hyR : R ≤ |y| := by
      rcases hy with hy | hy
      · linarith [neg_le_abs y]
      · exact hy.trans (le_abs_self y)
    simp only [f, hzero y hyR, mul_zero, add_zero]
  have hsurj (z : V) : Surjective (fun y => f (z, y)) :=
    f3u
      (hf.continuous.comp (continuous_const.prodMk continuous_id)) (-R) R (htail z)
  let D := ez5 hf hpos hsurj
  have oA (z : V) (y : ℝ) : D (z, y) = (z, y + (c z - 1) * η y) := rfl
  refine ⟨R, hR, D, (fun _ => rfl), ?_, ?_, ?_, η, hη, oA⟩
  · intro z y hy
    rw [oA, iJ y hy]
    congr 1
    ring
  · intro z y hy
    rw [oA, hzero y hy, mul_zero, add_zero]
  · intro z hz y
    rw [oA, hz, sub_self, zero_mul, add_zero]
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
variable {ρ : ℝ → ℝ}
  {P : (ℝ × ℝ) → ℤ → (ℝ × ℝ)}
structure i68
    (ρ : ℝ → ℝ)
    (P : (ℝ × ℝ) → ℤ → (ℝ × ℝ)) : Type where
  δ : ℝ
  avI : 0 < δ
  i69 : δ < 1 / 4
  rUz : ∀ s, δ ≤ |s| → ρ s = |s|
  rUA : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ
  kxZ : Qh ℝ ∞ ρ
  nr5 : ∀ s, |deriv ρ s| ≤ 1
  adlZ : ∀ i, Qh ℝ ∞ (fun z : ℝ × ℝ => P z i)
  nr6 : ∀ z i, ∃ ℓ : (ℝ × ℝ) →L[ℝ] ℝ,
    0 < ℓ (P z i - P z (i - 1)) ∧
      0 < ℓ (P z (i + 1) - P z i)
  gxy : ℝ
  adl0 : 0 < gxy
  adl1 : ∀ (z : ℝ × ℝ) (i : ℤ), gxy + 2 ≤ |(i : ℝ)| →
    P z i = ((i : ℝ), 0)
noncomputable def ggO
    (ρ : ℝ → ℝ) (P : (ℝ × ℝ) → ℤ → (ℝ × ℝ))
    (z : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  aFU ρ (P z) u
theorem nr8
    (data : i68 ρ P) (i : ℤ) {z : ℝ × ℝ} {u : ℝ}
    (hu : u ∈ Ioo ((i : ℝ) - 1 + data.δ) ((i : ℝ) + 1 - data.δ)) :
    ggO ρ P z u =
      aIp ρ (P z i) (P z i - P z (i - 1))
        (P z (i + 1) - P z i) (u - i) := by
  exact cKN (P z) data.avI (by linarith [data.i69])
    data.rUz data.rUA i hu
theorem adl2
    (data : i68 ρ P) (z : ℝ × ℝ) :
    ∀ s t : ℝ, |s - t| < 1 / 4 →
      ggO ρ P z s = ggO ρ P z t → s = t := by
  intro s t hst heq
  let i : ℤ := ⌊s + 1 / 2⌋
  have hlo : (i : ℝ) ≤ s + 1 / 2 := Int.floor_le _
  have hhi : s + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  rcases abs_lt.mp hst with ⟨zuQ, zuR⟩
  have hs : s ∈ Ioo ((i : ℝ) - 1 + data.δ) ((i : ℝ) + 1 - data.δ) := by
    constructor <;> linarith [data.i69]
  have ht : t ∈ Ioo ((i : ℝ) - 1 + data.δ) ((i : ℝ) + 1 - data.δ) := by
    constructor <;> linarith [data.i69]
  obtain ⟨ℓ, hu, hv⟩ := data.nr6 z i
  have hinj := (gNG
    (P z i) (P z i - P z (i - 1)) (P z (i + 1) - P z i)
    (data.kxZ.differentiable (by simp)) data.nr5 ℓ hu hv).2.2
  have fZv := nr8 data i (z := z) hs
  have cZp := nr8 data i (z := z) ht
  have u7 : s - (i : ℝ) = t - i := hinj (by
    rw [← fZv, ← cZp]
    exact heq)
  linarith
theorem adl4
    (data : i68 ρ P) (z : ℝ × ℝ) (t : ℝ) :
    deriv (ggO ρ P z) t ≠ 0 := by
  let i : ℤ := ⌊t + 1 / 2⌋
  have hlo : (i : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hhi : t + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have ht : t ∈ Ioo ((i : ℝ) - 1 + data.δ) ((i : ℝ) + 1 - data.δ) := by
    constructor <;> linarith [data.i69]
  obtain ⟨ℓ, hu, hv⟩ := data.nr6 z i
  let Γ := aIp ρ (P z i) (P z i - P z (i - 1))
    (P z (i + 1) - P z i)
  have hΓ := ezr (P z i) (P z i - P z (i - 1))
    (P z (i + 1) - P z i) ((data.kxZ.differentiable (by simp)) (t - i))
  have hΓ' : Ql Γ (deriv Γ (t - i)) (t - i) :=
    hΓ.congr_deriv hΓ.deriv.symm
  have adx : Ql (fun s : ℝ => Γ (s - i))
      (deriv Γ (t - i)) t := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      hΓ'.scomp t ((hasDerivAt_id t).sub_const (i : ℝ))
  have adD : Ql (ggO ρ P z)
      (deriv Γ (t - i)) t := by
    apply adx.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact nr8 data i (z := z) hs
  rw [adD.deriv]
  intro hz
  have hpos := (gNG
    (P z i) (P z i - P z (i - 1)) (P z (i + 1) - P z i)
    (data.kxZ.differentiable (by simp)) data.nr5 ℓ hu hv).1
    (t - i)
  change 0 < ℓ (deriv Γ (t - i)) at hpos
  rw [hz, map_zero] at hpos
  exact (lt_irrefl 0) hpos
theorem adl3
    (data : i68 ρ P) (z : ℝ × ℝ) (t : ℝ) :
    fderiv ℝ (ggO ρ P z) t 1 ≠ 0 := by
  simpa only [fderiv_apply_one_eq_deriv] using
    adl4 data z t
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
theorem adnY {V : Type*} [Finite V]
    (f : V → V) (A : Set V) (x0 : V) (hx0 : x0 ∈ A) :
    ∃ N : ℕ, 0 < N ∧ (∀ t : ℕ, t < N → f^[t] x0 ∈ A) ∧
      Function.Injective (fun i : Fin N => f^[i.val] x0) ∧
      ((f^[N] x0 ∉ A ∧ Function.Injective (fun i : Fin (N + 1) => f^[i.val] x0)) ∨
        ∃ j : Fin N, f^[N] x0 = f^[j.val] x0) := by
  classical
  let v (t : ℕ) := f^[t] x0
  let B (t : ℕ) := v t ∉ A ∨ ∃ s : ℕ, s < t ∧ v t = v s
  have hex : ∃ t, B t := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨j, Or.inr ⟨i, hlt, heq.symm⟩⟩
    · exact ⟨i, Or.inr ⟨j, hlt, heq⟩⟩
  let N := Nat.find hex
  have ae3 : B N := Nat.find_spec hex
  have hnot (t : ℕ) (ht : t < N) : ¬ B t := Nat.find_min hex ht
  have hzero : ¬ B 0 := by simp [B, v, hx0]
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h => hzero (h ▸ ae3))
  have hact (t : ℕ) (ht : t < N) : v t ∈ A := by
    by_contra h
    exact hnot t ht (Or.inl h)
  have hinj : Function.Injective (fun i : Fin N => v i.val) := by
    intro i j heq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hlt
    · exact (hnot j.val j.isLt (Or.inr ⟨i.val, hlt, heq.symm⟩)).elim
    · exact he
    · exact (hnot i.val i.isLt (Or.inr ⟨j.val, hlt, heq⟩)).elim
  refine ⟨N, hN, hact, hinj, ?_⟩
  rcases ae3 with hout | ⟨j, hj, heq⟩
  · left
    refine ⟨hout, ?_⟩
    intro i j heq
    change v i.val = v j.val at heq
    apply Fin.ext
    by_cases hi : i.val < N
    · by_cases hj : j.val < N
      · exact congrArg (fun k : Fin N => k.val)
          (hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq)
      · have hjN : j.val = N := by omega
        exact (hout (hjN ▸ heq ▸ hact i.val hi)).elim
    · have hiN : i.val = N := by omega
      by_cases hj : j.val < N
      · exact (hout (hiN ▸ heq.symm ▸ hact j.val hj)).elim
      · omega
  · exact Or.inr ⟨⟨j, hj⟩, heq⟩
theorem adnZ {V E : Type*}
    [Qd E] [Qf ℝ E]
    (f : V → V) (A : Set V) (x0 : V) (e : V → E) (G : Set E)
    (he : Function.Injective e) (heG : ∀ u : V, e u ∈ G)
    (h1 : ∀ u ∈ A, f u ≠ u)
    (h2 : ∀ u ∈ A, f u ∈ A → f (f u) ≠ u)
    (cdN : ∀ u ∈ A, Disjoint (openSegment ℝ (e u) (e (f u))) G)
    (hinc : ∀ u ∈ A, ∀ w ∈ A, u ≠ w →
      segment ℝ (e u) (e (f u)) ∩ segment ℝ (e w) (e (f w)) =
        {e u, e (f u)} ∩ {e w, e (f w)})
    (N j : ℕ) (hj : j < N) (hact : ∀ t : ℕ, t < N → f^[t] x0 ∈ A)
    (hinj : Function.Injective (fun i : Fin N => f^[i.val] x0))
    (lZ : f^[N] x0 = f^[j] x0) :
    3 ≤ N - j ∧ ∃ r : Polygon E (N - j),
      (∀ i : Fin (N - j), r i = e (f^[j + i.val] x0)) ∧ amq r ∧
      (∀ i : Fin (N - j), f^[j + i.val] x0 ∈ A ∧
        f^[j + (finRotate (N - j) i).val] x0 = f (f^[j + i.val] x0)) ∧
      (∀ i : Fin (N - j), r.edgeSet ℝ i =
        segment ℝ (e (f^[j + i.val] x0)) (e (f (f^[j + i.val] x0)))) ∧
      r.boundary ℝ ∩ G = range r := by
  let v (t : ℕ) := f^[t] x0
  have hstep (t : ℕ) : v (t + 1) = f (v t) := Function.iterate_succ_apply' f t x0
  have aGy : 3 ≤ N - j := by
    by_contra h
    have hcases : N = j + 1 ∨ N = j + 2 := by omega
    rcases hcases with hN | hN
    · apply h1 (v j) (hact j hj)
      rw [← hstep, ← hN]
      exact lZ
    · have hja : v (j + 1) ∈ A := hact _ (by omega)
      apply h2 (v j) (hact j hj) (hstep j ▸ hja)
      rw [← hstep, ← hstep, ← hN]
      exact lZ
  let c (i : Fin (N - j)) := v (j + i.val)
  have hbound (i : Fin (N - j)) : j + i.val < N := by have := i.isLt; omega
  have hcA (i : Fin (N - j)) : c i ∈ A := hact _ (hbound i)
  have bbZ : Function.Injective c := by
    intro i k heq
    have hh := congrArg Fin.val
      (hinj (a₁ := ⟨j + i.val, hbound i⟩) (a₂ := ⟨j + k.val, hbound k⟩) heq)
    apply Fin.ext
    dsimp only at hh
    omega
  have cHf (L : ℕ) (hL : N - j = L) (i : Fin L) :
      v (j + (finRotate L i).val) = f (v (j + i.val)) := by
    cases L with
    | zero => exact Fin.elim0 i
    | succ m =>
      by_cases hi : i = Fin.last m
      · subst i
        rw [finRotate_last]
        simp only [Fin.val_zero, Fin.val_last, Nat.add_zero]
        rw [← hstep, show j + m + 1 = N from by omega]
        exact lZ.symm
      · rw [coe_finRotate_of_ne_last hi, ← Nat.add_assoc, hstep]
  have hnext (i : Fin (N - j)) : c (finRotate (N - j) i) = f (c i) :=
    cHf _ rfl i
  let r : Polygon E (N - j) := Polygon.mk (fun i => e (c i))
  have hr (i : Fin (N - j)) : r i = e (c i) := rfl
  have u6 (i : Fin (N - j)) :
      r.edgeSet ℝ i = segment ℝ (e (c i)) (e (f (c i))) := by
    rw [aRu, hr, hr, hnext]
  have bFs : amq r := by
    refine ⟨aGy, he.comp bbZ, ?_⟩
    intro i k hik
    rw [u6, u6]
    simpa only [hr, hnext] using
      (hinc (c i) (hcA i) (c k) (hcA k) (fun h => hik (bbZ h))).le
  have kS : r.boundary ℝ ∩ G = range r := by
    apply subset_antisymm
    · rintro x ⟨hxB, hxG⟩
      obtain ⟨i, hi⟩ := (cK0 r x).mp hxB
      rw [u6, ← insert_endpoints_openSegment] at hi
      rcases hi with rfl | rfl | hi
      · exact ⟨i, rfl⟩
      · refine ⟨finRotate (N - j) i, ?_⟩
        rw [hr, hnext]
      · exact (Set.disjoint_left.mp (cdN (c i) (hcA i)) hi hxG).elim
    · rintro x ⟨i, rfl⟩
      exact ⟨cDn r i, heG (c i)⟩
  exact ⟨aGy, r, hr, bFs, fun i => ⟨hcA i, hnext i⟩, u6, kS⟩
end PoincareMT.M25.abJ
end
section
open Set Metric
namespace PoincareMT.M25.abJ
variable {E F : Type*} [Qd E] [Qf ℝ E]
variable [Qd F] [Qf ℝ F]
namespace cxA
theorem adq2 (B : cxA E F) :
    interior B.cdP = B.inside := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have hxs := B.b2K hx
    have hpre : B.chart.source ∩ B.chart ⁻¹' interior B.cdP ⊆
        closedBall (0 : E) 1 := by
      rintro z ⟨hzs, hz⟩
      obtain ⟨w, hw, heq⟩ := interior_subset hz
      have hwz := B.chart.injOn (B.b2K hw) hzs heq
      exact hwz ▸ hw
    have hxi : x ∈ interior (closedBall (0 : E) 1) :=
      mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset
          ((B.chart.isOpen_inter_preimage isOpen_interior).mem_nhds ⟨hxs, hy⟩) hpre)
    rw [interior_closedBall (0 : E) one_ne_zero] at hxi
    exact ⟨x, hxi, rfl⟩
  · exact B.cl3.subset_interior_iff.mpr (image_mono ball_subset_closedBall)
theorem adq3 (B : cxA E F) :
    closure B.cdPᶜ = B.insideᶜ := by
  rw [closure_compl, B.adq2]
theorem adqL [ProperSpace E] (B : cxA E F) :
    B.boundary ⊆ closure B.inside ∩ closure B.cdPᶜ := by
  intro y hy
  rw [B.dgE, B.adq3]
  refine ⟨image_mono sphere_subset_closedBall hy, ?_⟩
  exact fun hin => Set.disjoint_left.mp B.nsZ hin hy
end cxA
end PoincareMT.M25.abJ
end
section
open scoped NNReal
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qd E] [Qf ℝ E] [CompleteSpace E]
def bHm (V : ℝ × E → E) (p : ℝ × E) : ℝ × E := (1, V p)
variable (V : ℝ × E → E) {K L : ℝ≥0}
variable (hK : Jg K (bHm V)) (hL : ∀ p, ‖bHm V p‖ ≤ L)
theorem adro (p : ℝ × E) (t : ℝ) :
    (bxa (bHm V) hK hL p t).1 = p.1 + t := by
  have hd (u : ℝ) : Ql
      (fun r => (bxa (bHm V) hK hL p r).1) 1 u := by
    simpa only [Function.comp_def, bHm, ContinuousLinearMap.coe_fst'] using
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt u
        (ggS (bHm V) hK hL p u)
  have hz (u : ℝ) : Ql
      (fun r => (bxa (bHm V) hK hL p r).1 - r) 0 u := by
    convert! (hd u).sub (hasDerivAt_id u) using 1
    simp only [sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt)
    (fun u => (hz u).deriv) t 0
  simp only [fzU, sub_zero] at hconst
  linarith
noncomputable def cjL (s t : ℝ) (x : E) : E :=
  (bxa (bHm V) hK hL (s, x) (t - s)).2
theorem rV4 (s t : ℝ) (x : E) :
    bxa (bHm V) hK hL (s, x) (t - s) =
      (t, cjL V hK hL s t x) := by
  apply Prod.ext
  · rw [adro]
    change s + (t - s) = t
    ring
  · rfl
@[simp] theorem nsW (s : ℝ) (x : E) :
    cjL V hK hL s s x = x := by
  simp only [cjL, sub_self, fzU]
theorem adqi (s t : ℝ) (x : E) :
    Ql (fun r => cjL V hK hL s r x)
      (V (t, cjL V hK hL s t x)) t := by
  have hd := (ggS (bHm V) hK hL (s, x) (t - s)).scomp t
    ((hasDerivAt_id t).sub_const s)
  have r8 := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hd
  have dlr : Ql (fun r => cjL V hK hL s r x)
      (V (bxa (bHm V) hK hL (s, x) (t - s))) t := by
    simpa only [Function.comp_def, id_eq, one_smul, bHm, cjL,
      ContinuousLinearMap.coe_snd'] using r8
  rw [rV4] at dlr
  exact dlr
theorem adrp (s t u : ℝ) (x : E) :
    cjL V hK hL t u (cjL V hK hL s t x) =
      cjL V hK hL s u x := by
  change (bxa (bHm V) hK hL
    (t, cjL V hK hL s t x) (u - t)).2 = _
  rw [← rV4, ← ns2]
  have htime : t - s + (u - t) = u - s := by ring
  rw [htime]
  rfl
@[simp] theorem rV5 (s t : ℝ) (x : E) :
    cjL V hK hL t s (cjL V hK hL s t x) = x := by
  rw [adrp, nsW]
noncomputable def adqb (s t : ℝ) : E ≃ E where
  toFun := cjL V hK hL s t
  invFun := cjL V hK hL t s
  left_inv := rV5 V hK hL s t
  right_inv := rV5 V hK hL t s
end PoincareMT.M25.abJ
end
section
open scoped NNReal
namespace PoincareMT.M25.abJ
variable {E F : Type*} [Qd E] [Qf ℝ E] [CompleteSpace E]
variable [Qd F] [Qf ℝ F]
theorem adqI (f : E → E) {K L : ℝ≥0}
    (hK : Jg K f) (hL : ∀ x, ‖f x‖ ≤ L)
    (A : E →L[ℝ] F) (hA : ∀ x, A (f x) = 0) (x : E) (t : ℝ) :
    A (bxa f hK hL x t) = A x := by
  have hd (u : ℝ) : Ql (fun s => A (bxa f hK hL x s)) 0 u := by
    simpa only [Function.comp_def, hA] using
      A.hasFDerivAt.comp_hasDerivAt u (ggS f hK hL x u)
  simpa only [fzU] using
    is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) t 0
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace PoincareMT.M25.abJ
variable {E F G : Type*} [Qd E] [Ja ℝ E]
variable [Qd F] [Qf ℝ F]
variable [Qd G] [Ja ℝ G]
theorem cxA.adrg (B : cxA G F)
    {y : F} (hy : y ∈ B.boundary) : ‖B.chart.symm y‖ = 1 := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [B.chart.left_inv (B.b2K (sphere_subset_closedBall hx))]
  exact mem_sphere_zero_iff_norm.mp hx
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qd E] [Ja ℝ E]
noncomputable def dKU (f : E → E) (p : ℝ × E) : ℝ × E :=
  (p.1, p.2 + Real.smoothTransition p.1 • (f p.2 - p.2))
theorem ns1 (f : E → E) (t : ℝ) {x : E} (hx : f x = x) :
    dKU f (t, x) = (t, x) := by
  simp only [dKU, hx, sub_self, smul_zero, add_zero]
theorem adq7 (f : E → E) (x : E) :
    dKU f (0, x) = (0, x) := by
  simp only [dKU, Real.smoothTransition.zero_of_nonpos le_rfl,
    zero_smul, add_zero]
theorem adq8 (f : E → E) (x : E) :
    dKU f (1, x) = (1, f x) := by
  simp only [dKU, Real.smoothTransition.one_of_one_le le_rfl,
    one_smul, add_sub_cancel]
theorem adq9 (f : E → E) {U : Set E}
    (hf : Qv ℝ ∞ f U) :
    Qv ℝ ∞ (dKU f) (univ ×ˢ U) := by
  exact contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.smul
      ((hf.comp contDiff_snd.contDiffOn (fun _ hp => hp.2)).sub
        contDiff_snd.contDiffOn)))
theorem adra (f : E → E) (t : ℝ) {x : E}
    (hf : Qs ℝ f x) (hx : f x = x) :
    Qr (dKU f)
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((1 - Real.smoothTransition t) • ContinuousLinearMap.id ℝ E +
          Real.smoothTransition t • fderiv ℝ f x)) (t, x) := by
  have hs : Qr (@Prod.snd ℝ E) (ContinuousLinearMap.snd ℝ ℝ E) (t, x) :=
    hasFDerivAt_snd
  have ht : Qr (@Prod.fst ℝ E) (ContinuousLinearMap.fst ℝ ℝ E) (t, x) :=
    hasFDerivAt_fst
  have ha := (((Real.smoothTransition.contDiff : Qh ℝ ∞ Real.smoothTransition).differentiable
    (by simp)) t).hasFDerivAt
  have hd := ht.prodMk (hs.fun_add ((ha.comp (t, x) ht).fun_smul
    ((hf.hasFDerivAt.comp (t, x) hs).fun_sub hs)))
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · rfl
  · change p.2 + (Real.smoothTransition t • (fderiv ℝ f x p.2 - p.2) +
        (fderiv ℝ Real.smoothTransition t p.1) • (f x - x)) =
      (1 - Real.smoothTransition t) • p.2 + Real.smoothTransition t • fderiv ℝ f x p.2
    rw [hx, sub_self, smul_zero, add_zero]
    module
theorem adrb [FiniteDimensional ℝ E]
    (f : E → E) (t : ℝ) {x : E} (hx : ‖x‖ = 1)
    (hf : Qs ℝ f x)
    (nT : ∀ᶠ y in 𝓝 x, ‖y‖ = 1 → f y = y)
    (hn : 0 < ⟪x, fderiv ℝ f x x⟫_ℝ) :
    ∃ A : (ℝ × E) ≃L[ℝ] (ℝ × E),
      Qr (dKU f) (A : (ℝ × E) →L[ℝ] (ℝ × E)) (t, x) := by
  have aks := fun v hv => rVY f x v hx hf nT hv
  obtain ⟨B, hB⟩ := adqF (fderiv ℝ f x) x hx aks hn
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let A := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.ofUnit B)
  refine ⟨A, ?_⟩
  change Qr (dKU f)
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (B : E →L[ℝ] E)) (t, x)
  rw [hB]
  exact adra f t hf (nT.self_of_nhds hx)
theorem adrc [FiniteDimensional ℝ E]
    (f : E → E) {U : Set E} (hU : IsOpen U) (hSU : sphere (0 : E) 1 ⊆ U)
    (hf : Qv ℝ ∞ f U) (nT : ∀ x ∈ sphere (0 : E) 1, f x = x)
    (hn : ∀ x ∈ sphere (0 : E) 1, 0 < ⟪x, fderiv ℝ f x x⟫_ℝ)
    (a b : ℝ) :
    ∃ e : Qe (ℝ × E) (ℝ × E),
      (e : (ℝ × E) → (ℝ × E)) = dKU f ∧
      Icc a b ×ˢ sphere (0 : E) 1 ⊆ e.source ∧ e.source ⊆ univ ×ˢ U ∧
      Qv ℝ ∞ e e.source ∧ Qv ℝ ∞ e.symm e.target := by
  apply adrd (dKU f)
    (isCompact_Icc.prod (isCompact_sphere _ _)) (isOpen_univ.prod hU)
    (fun _ hp => ⟨mem_univ _, hSU hp.2⟩) (adq9 f hf)
  · intro p hp q hq hpq
    rw [ns1 f p.1 (nT p.2 hp.2),
      ns1 f q.1 (nT q.2 hq.2)] at hpq
    exact hpq
  · intro p hp
    apply adrb f p.1
      (mem_sphere_zero_iff_norm.mp hp.2)
      ((hf.contDiffAt (hU.mem_nhds (hSU hp.2))).differentiableAt (by simp))
      (Filter.Eventually.of_forall fun y hy => nT y (mem_sphere_zero_iff_norm.mpr hy))
      (hn p.2 hp.2)
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped Topology InnerProductSpace
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qd E] [Ja ℝ E]
theorem adqu (A : E →L[ℝ] E) (x : E) (hx : ‖x‖ = 1)
    (hA : ∀ v, ⟪x, v⟫_ℝ = 0 → A v = v) (hi : Function.Injective A) :
    ⟪x, A x⟫_ℝ ≠ 0 := by
  intro hz
  have hAx : A x = x := hi (hA (A x) hz)
  rw [hAx, real_inner_self_eq_norm_sq, hx, one_pow] at hz
  exact one_ne_zero hz
theorem adqd (f : E → E) {x : E} (hx : ‖x‖ = 1)
    (hf : Qs ℝ f x)
    (nT : ∀ᶠ y in 𝓝 x, ‖y‖ = 1 → f y = y)
    (hi : Function.Injective (fderiv ℝ f x))
    (hout : ∀ᶠ y in 𝓝 x, 1 ≤ ‖y‖ → 1 ≤ ‖f y‖) :
    0 < ⟪x, fderiv ℝ f x x⟫_ℝ := by
  have hfx : f x = x := nT.self_of_nhds hx
  have hne := adqu (fderiv ℝ f x) x hx
    (fun v hv => rVY f x v hx hf nT hv) hi
  let γ : ℝ → E := fun t => (1 + t) • x
  have hγ0 : γ 0 = x := by simp only [γ, add_zero, one_smul]
  have hγ : Ql γ x 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const x
  have hF : Qr f (fderiv ℝ f x) (γ 0) := by
    rw [hγ0]
    exact hf.hasFDerivAt
  have hg : Ql (fun t => ‖f (γ t)‖ ^ 2)
      (2 * ⟪x, fderiv ℝ f x x⟫_ℝ) 0 := by
    simpa only [Function.comp_def, hγ0, hfx] using (hF.comp_hasDerivAt 0 hγ).norm_sq
  have hcont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa only [hγ0] using hγ.continuousAt.tendsto
  have hnonneg : 0 ≤ 2 * ⟪x, fderiv ℝ f x x⟫_ℝ := by
    apply ge_of_tendsto hg.tendsto_slope_zero_right
    filter_upwards [(hcont.eventually hout).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht htpos
    have ht0 : 0 < t := htpos
    have adqv : 1 ≤ ‖γ t‖ := by
      simp only [γ, norm_smul, Real.norm_eq_abs, hx, mul_one,
        abs_of_pos (by linarith : 0 < 1 + t)]
      linarith
    have hn := ht adqv
    have hs : 0 ≤ ‖f (γ t)‖ ^ 2 - 1 := by nlinarith [norm_nonneg (f (γ t))]
    simpa only [zero_add, hγ0, hfx, hx, one_pow, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr ht0.le) hs
  exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
end PoincareMT.M25.abJ
end
section
noncomputable section
open Set Filter
open scoped Topology
universe u v
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
def pO6
    {X : Type u} {Y : Type v} [Qb X] [Qb Y]
    [Nonempty X] (f : X → Y) (hf : _root_.Topology.IsOpenEmbedding f)
    (A : cMY Y) : cMY X := by
  let E := Qa Real (Fin 3)
  let j := hf.toOpenPartialHomeomorph f
  let I := {e : Qe Y E // e ∈ A.charts.atlas}
  let c (e : I) := j.trans e.1
  have hj : ∀ x : X, x ∈ j.source := fun _ => by simp [j]
  have hjf : ∀ x : X, j x = f x := fun _ => rfl
  let chosen (x : X) : I :=
    ⟨A.charts.chartAt (f x), A.charts.chart_mem_atlas (f x)⟩
  refine ⟨{
    atlas := range c
    chartAt := fun x => c (chosen x)
    mem_chart_source := ?_
    chart_mem_atlas := fun x => ⟨chosen x, rfl⟩ }, ?_⟩
  · intro x
    exact ⟨hj x, A.charts.mem_chart_source (f x)⟩
  · intro a b ha hb x hx
    obtain ⟨e, rfl⟩ := ha
    obtain ⟨e', rfl⟩ := hb
    have hxe : f x ∈ e.1.source := hx.1.2
    have hxe' : f x ∈ e'.1.source := hx.2.2
    have htarget : e.1.symm (e.1 (f x)) ∈ j.target := by
      rw [e.1.left_inv hxe]
      exact j.map_source (hj x)
    have hnhds : ∀ᶠ z in 𝓝 (e.1 (f x)), e.1.symm z ∈ j.target :=
      (e.1.symm.continuousAt (e.1.map_source hxe))
        (j.open_target.mem_nhds htarget)
    have heq : (fun z : E => c e' ((c e).symm z)) =ᶠ[𝓝 (e.1 (f x))]
        (fun z : E => e'.1 (e.1.symm z)) := by
      filter_upwards [hnhds] with z hz
      change e'.1 (j (j.symm (e.1.symm z))) = e'.1 (e.1.symm z)
      rw [j.right_inv hz]
    change 0 < (fderiv Real (fun z : E => c e' ((c e).symm z))
      (e.1 (f x))).toLinearMap.det
    rw [heq.fderiv_eq]
    exact A.m8Z e.1 e'.1 e.2 e'.2 (f x) ⟨hxe, hxe'⟩
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [Qg (Qa ℝ (Fin 3)) M]
structure dsW where
  connected : IsConnected (Set.univ : Set M)
  nonempty : (Set.univ : Set M).Nonempty
structure gQx (P : dsW (M := M)) where
  model : Type u
  az6 : Qb model
  aEV : Qg (Qa ℝ (Fin 3)) model
  aKT : Qj (𝓡 3) ∞ model
  mCF : T2Space model
  mCG : SecondCountableTopology model
  bSX : CompactSpace model
  ctt : IsConnected (Set.univ : Set model)
  iLT : @Homeomorph M model inferInstance az6
end PoincareMT
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
namespace Poincare.Manifold.kG.Rounding
private abbrev E3 := Qa Real (Fin 3)
variable {v : E3}
private theorem eeI : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
def a17 (hv : ‖v‖ = 1) :
    Qq 𝓘(Real, Hemisphere.Plane v × Real) (𝓡 3)
      (Hemisphere.Plane v × Real) E3 ∞ := by
  let a := Real.sqrt 2
  have ha : a ≠ 0 := eeI.ne'
  let D : Qq 𝓘(Real, Hemisphere.Plane v × Real)
      𝓘(Real, Real × Hemisphere.Plane v)
      (Hemisphere.Plane v × Real) (Real × Hemisphere.Plane v) ∞ := {
    toFun := fun p => ((p.2 + 1) / a, a⁻¹ • p.1)
    invFun := fun p => (a • p.2, a * p.1 - 1)
    left_inv := by
      intro p
      apply Prod.ext
      · simp only [smul_smul, mul_inv_cancel₀ ha, one_smul]
      · change a * ((p.2 + 1) / a) - 1 = p.2
        field_simp
        <;> ring
    right_inv := by
      intro p
      apply Prod.ext
      · change (a * p.1 - 1 + 1) / a = p.1
        field_simp
        <;> ring
      · simp only [smul_smul, inv_mul_cancel₀ ha, one_smul]
    contMDiff_toFun := by
      change Qo 𝓘(Real, Hemisphere.Plane v × Real)
        𝓘(Real, Real × Hemisphere.Plane v) ∞
        (fun p : Hemisphere.Plane v × Real => ((p.2 + 1) / a, a⁻¹ • p.1))
      apply ContDiff.contMDiff
      fun_prop
    contMDiff_invFun := by
      change Qo 𝓘(Real, Real × Hemisphere.Plane v)
        𝓘(Real, Hemisphere.Plane v × Real) ∞
        (fun p : Real × Hemisphere.Plane v => (a • p.2, a * p.1 - 1))
      apply ContDiff.contMDiff
      fun_prop }
  exact D.trans (Poincare.Geometry.Euclidean.aDg hv).toDiffeomorph
@[simp] theorem mqo (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p =
      ((p.2 + 1) / Real.sqrt 2) • v + (Real.sqrt 2)⁻¹ • (p.1 : E3) := rfl
theorem f21 (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    ⟪v, a17 hv p⟫ = (p.2 + 1) / Real.sqrt 2 := by
  exact Poincare.Geometry.Euclidean.cF8 hv _
theorem f22 (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    ‖a17 hv p‖ ^ 2 = (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) / 2 := by
  have hp := Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.property
  have hs := Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)
  rw [mqo, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
    inner_smul_left, inner_smul_right, hp, mul_zero, add_zero, Submodule.norm_coe]
  field_simp [eeI.ne']
  nlinarith
theorem iHl (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p ∈ closedBall (0 : E3) 1 ↔
      ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 ≤ 2 := by
  rw [mem_closedBall, dist_zero_right]
  have h := f22 hv p
  constructor <;> intro hp <;> nlinarith [norm_nonneg (a17 hv p)]
theorem mqp (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p ∈ ball (0 : E3) 1 ↔
      ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 < 2 := by
  rw [mem_ball, dist_zero_right]
  have h := f22 hv p
  constructor <;> intro hp <;> nlinarith [norm_nonneg (a17 hv p)]
theorem f23 (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p ∈ sphere (0 : E3) 1 ↔
      ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 = 2 := by
  rw [mem_sphere, dist_zero_right]
  have h := f22 hv p
  constructor <;> intro hp <;> nlinarith [norm_nonneg (a17 hv p)]
def ccD (hv : ‖v‖ = 1) : TopologicalSpace.Opens E3 :=
  ⟨(a17 hv).symm ⁻¹' dr7,
    j5W.preimage (a17 hv).symm.continuous⟩
def bGG (hv : ‖v‖ = 1) :
    Qq 𝓘(Real, Hemisphere.Plane v × Real) (𝓡 3)
      (Hemisphere.Plane v × Real) (ccD hv) ∞ :=
  (cDf 1).trans
    ((a17 hv).f24 ezF (ccD hv)
      (fun p => by
        change (a17 hv).symm (a17 hv p) ∈ dr7 ↔ _
        rw [Diffeomorph.symm_apply_apply]
        rfl))
def eeJ (hv : ‖v‖ = 1) :
    Qq (𝓡 3) 𝓘(Real, Hemisphere.Plane v × Real)
      (ccD hv) (Hemisphere.Plane v × Real) ∞ :=
  (bGG hv).symm
@[simp] theorem eYq (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) :
    (bGG hv p : E3) =
      a17 hv (cDf 1 p) := rfl
theorem iHm (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) :
    (bGG hv p : E3) ∈ closedBall 0 1 ↔ p.2 ∈ Icc (0 : Real) 1 := by
  rw [eYq, iHl]
  simpa only [one_pow, one_add_one_eq_two] using qpR 1 p
theorem iHn (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) :
    (bGG hv p : E3) ∈ ball 0 1 ↔ p.2 ∈ Ioo (0 : Real) 1 := by
  rw [eYq, mqp]
  simpa only [one_pow, one_add_one_eq_two] using
    qpS 1 p
theorem mqq (hv : ‖v‖ = 1) :
    closedBall (0 : E3) 1 ∩ ccD hv =
      (fun p : Hemisphere.Plane v × Real => (bGG hv p : E3)) ''
        {p | p.2 ∈ Icc (0 : Real) 1} := by
  ext y
  constructor
  · rintro ⟨hy, hyC⟩
    let z : ccD hv := ⟨y, hyC⟩
    refine ⟨eeJ hv z, ?_, ?_⟩
    · apply (iHm hv _).mp
      simpa only [eeJ, Diffeomorph.apply_symm_apply] using hy
    · exact congrArg Subtype.val ((bGG hv).apply_symm_apply z)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(iHm hv p).mpr hp,
      (bGG hv p).property⟩
theorem mqr (hv : ‖v‖ = 1) :
    ball (0 : E3) 1 ∩ ccD hv =
      (fun p : Hemisphere.Plane v × Real => (bGG hv p : E3)) ''
        {p | p.2 ∈ Ioo (0 : Real) 1} := by
  ext y
  constructor
  · rintro ⟨hy, hyC⟩
    let z : ccD hv := ⟨y, hyC⟩
    refine ⟨eeJ hv z, ?_, ?_⟩
    · apply (iHn hv _).mp
      simpa only [eeJ, Diffeomorph.apply_symm_apply] using hy
    · exact congrArg Subtype.val ((bGG hv).apply_symm_apply z)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(iHn hv p).mpr hp,
      (bGG hv p).property⟩
private theorem iHo (hv : ‖v‖ = 1) :
    (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E3)) '' ball 0 1 =
      {y | y ∈ sphere (0 : E3) 1 ∧ (Real.sqrt 2)⁻¹ < ⟪v, y⟫} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(Hemisphere.toSphere hv x).property, ?_⟩
    have := (Hemisphere.gNS hv
      (show (0 : Real) ≤ 1 by norm_num) x).mpr (mem_ball_zero_iff.mp hx)
    simpa [Hemisphere.bcR, one_add_one_eq_two] using this
  · rintro ⟨hy, hh⟩
    let p : sphere (0 : E3) 1 := ⟨y, hy⟩
    have hp : p ∈ Hemisphere.toSphere hv '' ball (0 : Hemisphere.Plane v) 1 := by
      rw [Hemisphere.mqs hv (show (0 : Real) ≤ 1 by norm_num)]
      simpa [Hemisphere.bcR, p, one_add_one_eq_two] using hh
    obtain ⟨x, hx, heq⟩ := hp
    exact ⟨x, hx, congrArg Subtype.val heq⟩
private theorem iHp (hv : ‖v‖ = 1) :
    (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E3)) '' closedBall 0 1 =
      {y | y ∈ sphere (0 : E3) 1 ∧ (Real.sqrt 2)⁻¹ ≤ ⟪v, y⟫} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(Hemisphere.toSphere hv x).property, ?_⟩
    have := (Hemisphere.j5X hv
      (show (0 : Real) ≤ 1 by norm_num) x).mpr (by simpa using hx)
    simpa [Hemisphere.bcR, one_add_one_eq_two] using this
  · rintro ⟨hy, hh⟩
    let p : sphere (0 : E3) 1 := ⟨y, hy⟩
    have hp : p ∈ Hemisphere.toSphere hv '' closedBall (0 : Hemisphere.Plane v) 1 := by
      rw [Hemisphere.qpT hv (show (0 : Real) ≤ 1 by norm_num)]
      simpa [Hemisphere.bcR, p, one_add_one_eq_two] using hh
    obtain ⟨x, hx, heq⟩ := hp
    exact ⟨x, hx, congrArg Subtype.val heq⟩
private theorem mqt (hv : ‖v‖ = 1) :
    (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E3)) '' sphere 0 1 =
      {y | y ∈ sphere (0 : E3) 1 ∧ ⟪v, y⟫ = (Real.sqrt 2)⁻¹} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(Hemisphere.toSphere hv x).property, ?_⟩
    have hxnorm : ‖x‖ = 1 := by simpa using hx
    have hn := Hemisphere.j5Y hv x
    rw [hxnorm] at hn
    have heq : ‖(x : E3) + v‖ = Real.sqrt 2 := by
      nlinarith [norm_nonneg ((x : E3) + v), eeI,
        Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)]
    rw [Hemisphere.gNC, heq]
  · rintro ⟨hy, hh⟩
    have fXr : y ∈ (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E3)) ''
        closedBall 0 1 := by rw [iHp hv]; exact ⟨hy, hh.ge⟩
    obtain ⟨x, hx, rfl⟩ := fXr
    refine ⟨x, ?_, rfl⟩
    have hle : ‖x‖ ≤ 1 := by simpa using hx
    have hnot : ¬ ‖x‖ < 1 := by
      intro hlt
      have hi := (Hemisphere.gNS hv
        (show (0 : Real) ≤ 1 by norm_num) x).mpr hlt
      have hi' : (Real.sqrt 2)⁻¹ < ⟪v, (Hemisphere.toSphere hv x : E3)⟫ := by
        simpa [Hemisphere.bcR, one_add_one_eq_two] using hi
      linarith
    simpa using le_antisymm hle (le_of_not_gt hnot)
private theorem iHq (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p ∈
        (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E3)) '' ball 0 1 ↔
      ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 = 2 ∧ 0 < p.2 := by
  rw [iHo hv]
  change (a17 hv p ∈ sphere (0 : E3) 1 ∧
    (Real.sqrt 2)⁻¹ < ⟪v, a17 hv p⟫) ↔ _
  rw [f23, f21]
  have hh : (Real.sqrt 2)⁻¹ < (p.2 + 1) / Real.sqrt 2 ↔ 0 < p.2 := by
    rw [inv_eq_one_div, div_lt_div_iff_of_pos_right eeI]
    constructor <;> intro h <;> linarith
  rw [hh]
theorem iHr (hv : ‖v‖ = 1) :
    (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E3)) '' ball 0 1 =
      (fun p : Hemisphere.Plane v × Real => (bGG hv p : E3)) ''
        {p | p.2 = 0} := by
  have hs := qpU (E := Hemisphere.Plane v) 1
  ext y
  constructor
  · intro hy
    let p := (a17 hv).symm y
    have hp : ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 = 2 ∧ 0 < p.2 := by
      apply (iHq hv p).mp
      simpa [p] using hy
    have hpmem : p ∈ (fun x : Hemisphere.Plane v =>
        (cDf 1 (x, 0) : Hemisphere.Plane v × Real)) '' univ := by
      rw [hs]
      simpa only [one_pow, one_add_one_eq_two, mem_ofPred_eq] using hp
    obtain ⟨x, _, hx⟩ := hpmem
    change (cDf 1 (x, 0) : Hemisphere.Plane v × Real) = p at hx
    refine ⟨(x, 0), rfl, ?_⟩
    change (bGG hv (x, 0) : E3) = y
    rw [eYq, hx]
    exact (a17 hv).apply_symm_apply y
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    change t = 0 at ht
    subst t
    change (bGG hv (x, 0) : E3) ∈ _
    rw [eYq, iHq]
    have h := hs.subset ⟨x, mem_univ _, rfl⟩
    simpa only [one_pow, one_add_one_eq_two, mem_ofPred_eq] using h
private theorem iHt (hv : ‖v‖ = 1) {y : E3}
    (hy : y ∈ sphere (0 : E3) 1) :
    y ∈ ccD hv ↔ ⟪v, y⟫ ≠ (Real.sqrt 2)⁻¹ := by
  let p := (a17 hv).symm y
  have he : a17 hv p = y := (a17 hv).apply_symm_apply y
  have hn := (f23 hv p).mp (he ▸ hy)
  have hh : ⟪v, y⟫ = (p.2 + 1) / Real.sqrt 2 := by rw [← he, f21]
  have hz : p.2 = 0 ↔ ⟪v, y⟫ = (Real.sqrt 2)⁻¹ := by
    rw [hh, inv_eq_one_div, div_left_inj' eeI.ne']
    constructor <;> intro h <;> linarith
  change (p.2 ≠ 0 ∨ ‖p.1‖ < 1) ↔ _
  constructor
  · rintro (hp | hp)
    · exact fun h => hp (hz.mpr h)
    · intro hh
      have hw := hz.mpr hh
      rw [hw] at hn
      nlinarith [norm_nonneg p.1]
  · intro hh
    exact Or.inl (fun h => hh (hz.mp h))
theorem mqu (hv : ‖v‖ = 1) :
    ((fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E3)) '' closedBall 0 1) ∩
        ccD hv =
      (fun p : Hemisphere.Plane v × Real => (bGG hv p : E3)) ''
        {p | p.2 = 0} := by
  rw [← iHr hv, iHp hv, iHo hv]
  ext y
  constructor
  · rintro ⟨⟨hy, hle⟩, hC⟩
    have hne := (iHt hv hy).mp hC
    exact ⟨hy, lt_of_le_of_ne hle (Ne.symm hne)⟩
  · rintro ⟨hy, hlt⟩
    exact ⟨⟨hy, hlt.le⟩, (iHt hv hy).mpr hlt.ne'⟩
theorem mqv (hv : ‖v‖ = 1) :
    closedBall (0 : E3) 1 \ ccD hv ⊆
      (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E3)) '' sphere 0 1 := by
  intro y hy
  let p := (a17 hv).symm y
  have he : a17 hv p = y := (a17 hv).apply_symm_apply y
  have hn := (iHl hv p).mp (he ▸ hy.1)
  have hnot : ¬ (p.2 ≠ 0 ∨ ‖p.1‖ < 1) := hy.2
  have hw : p.2 = 0 := not_ne_iff.mp (fun h => hnot (Or.inl h))
  have hr : 1 ≤ ‖p.1‖ := le_of_not_gt (fun h => hnot (Or.inr h))
  have hr' : ‖p.1‖ = 1 := by rw [hw] at hn; nlinarith [norm_nonneg p.1]
  rw [mqt hv]
  refine ⟨?_, ?_⟩
  · rw [← he, f23, hw, hr']
    norm_num
  · rw [← he, f21, hw]
    simp [one_div]
end Poincare.Manifold.kG.Rounding
end
end
section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.auB
end Poincare.Manifold.auB
namespace OpenPartialHomeomorph
variable {E M : Type*} [Qd E] [Qf Real E]
  [Qb M]
  (e : Qe E M) {K : Set M}
  (hs : closedBall (0 : E) 1 ⊆ e.source)
  (himage : e '' closedBall (0 : E) 1 = K)
include hs himage
omit [Qf Real E] in
private theorem iGJₚ : e.IsImage (closedBall (0 : E) 1) K := by
  have ht : K ⊆ e.target := by
    rw [← himage]
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  apply IsImage.of_image_eq
  rw [inter_eq_right.mpr hs, inter_eq_right.mpr ht, himage]
theorem cbD : e '' ball (0 : E) 1 = interior K := by
  have ht : K ⊆ e.target := by
    rw [← himage]
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  have h := (e.iGJₚ hs himage).interior.image_eq
  rw [interior_closedBall (0 : E) (by norm_num : (1 : Real) ≠ 0),
    inter_eq_right.mpr (ball_subset_closedBall.trans hs),
    inter_eq_right.mpr (interior_subset.trans ht)] at h
  exact h
theorem bF5 [T2Space M] [ProperSpace E] :
    e '' sphere (0 : E) 1 = frontier K := by
  have hclosed : IsClosed K := by
    rw [← himage]
    exact ((isCompact_closedBall 0 1).image_of_continuousOn
      (e.continuousOn.mono hs)).isClosed
  have ht : K ⊆ e.target := by
    rw [← himage]
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hs hx)
  have h := (e.iGJₚ hs himage).frontier.image_eq
  rw [frontier_closedBall (0 : E) (by norm_num : (1 : Real) ≠ 0),
    inter_eq_right.mpr (sphere_subset_closedBall.trans hs),
    inter_eq_right.mpr (hclosed.frontier_subset.trans ht)] at h
  exact h
end OpenPartialHomeomorph
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev P2 := Real × E2
private theorem zX1
    {E : Type*} [Qd E] [Qf Real E]
    [FiniteDimensional Real E] {F : E → E} (hF : Qh Real ∞ F)
    {a : E} (ha : Function.Bijective (fderiv Real F a)) :
    IsLocalDiffeomorphAt 𝓘(Real, E) 𝓘(Real, E) ∞ F a := by
  let U : Set E := {x | IsUnit (fderiv Real F x)}
  have hU : IsOpen U := Units.isOpen.preimage (hF.fderiv_right (m := ∞) (by simp)).continuous
  let A := ContinuousLinearEquiv.ofBijective (fderiv Real F a)
    (LinearMap.ker_eq_bot.mpr ha.1) (LinearMap.range_eq_top.mpr ha.2)
  have hd : Qr F A.toContinuousLinearMap a :=
    (hF.differentiable (by simp) a).hasFDerivAt
  let Q := hF.contDiffAt.toOpenPartialHomeomorph F hd (by simp)
  let H := Q.restr U
  have b6E : H.source ⊆ U := fun z hz => interior_subset hz.2
  have heq : (H : E → E) = F := rfl
  have hHa : a ∈ H.source := by
    change a ∈ (Q.restr U).source
    rw [Q.restr_source' U hU]
    exact ⟨hF.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
      ContinuousLinearMap.isUnit_iff_bijective.mpr ha⟩
  have hHi : Qi 𝓘(Real, E) 𝓘(Real, E) ∞ H.symm H.target := by
    intro y hy
    have hz := H.map_target hy
    have j8O := ContinuousLinearMap.isUnit_iff_bijective.mp (b6E hz)
    let B := ContinuousLinearEquiv.ofBijective (fderiv Real F (H.symm y))
      (LinearMap.ker_eq_bot.mpr j8O.1) (LinearMap.range_eq_top.mpr j8O.2)
    have hdB : Qr H B.toContinuousLinearMap (H.symm y) := by
      rw [heq]
      exact (hF.differentiable (by simp) _).hasFDerivAt
    exact (H.contDiffAt_symm hy hdB hF.contDiffAt).contMDiffWithinAt.mono (subset_univ _)
  let Φ : PartialDiffeomorph 𝓘(Real, E) 𝓘(Real, E) E E ∞ := {
    toPartialEquiv := H.toPartialEquiv
    open_source := H.open_source
    open_target := H.open_target
    contMDiffOn_toFun := hF.contMDiff.contMDiffOn.congr (fun _ _ => rfl)
    contMDiffOn_invFun := hHi }
  exact ⟨Φ, hHa, fun _ _ => rfl⟩
theorem msN
    {T : Set Real} (hT : Qz T) (G : P2 → E2)
    (hG : Qh Real ∞ G)
    (hf : ∀ t ∈ T, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
      (fun p : S1 => G (t, p))) :
    ∃ e : Qe P2 P2,
      T ×ˢ sphere 0 1 ⊆ e.source ∧
      (fun z : P2 => (z.1, G z)) '' (T ×ˢ sphere 0 1) ⊆ e.target ∧
      Qi 𝓘(Real, P2) 𝓘(Real, P2) ∞ e e.source ∧
      Qi 𝓘(Real, P2) 𝓘(Real, P2) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, (e z).1 = z.1) ∧
      ∀ t ∈ T, ∀ p : S1, e (t, p) = (t, G (t, p)) := by
  let A : P2 → E2 →L[Real] E2 := fun z =>
    (fderiv Real G z).comp (ContinuousLinearMap.inr Real Real E2)
  have hA : Qh Real ∞ A :=
    (hG.fderiv_right (by simp)).clm_comp contDiff_const
  have sO (t : Real) : Qh Real ∞ (fun x : E2 => G (t, x)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  have qAL (t : Real) (x : E2) : A (t, x) = fderiv Real (fun y => G (t, y)) x := by
    exact ((hG.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv.symm
  let N : P2 → E2 := fun z => eAN (A z) z.2
  have hN : Qh Real ∞ N :=
    cit.toContinuousLinearEquiv.contDiff.comp
      (hA.clm_apply (cit.toContinuousLinearEquiv.contDiff.comp contDiff_snd))
  let C : P2 → E2 := fun z =>
    G z + ((‖z.2‖ ^ 2 - 1) / 2) • (N z - A z z.2)
  have hC : Qh Real ∞ C :=
    hG.add (((((contDiff_snd (𝕜 := Real)).norm_sq (𝕜 := Real)).sub contDiff_const).div_const 2).smul
      (hN.sub (hA.clm_apply contDiff_snd)))
  have zX2 (t : Real) : (fun x => C (t, x)) =
      fqF (fun x => G (t, x)) (fun x => N (t, x)) := by
    funext x
    simp only [C, fqF, qAL]
  have arT (t : Real) (p : S1) : C (t, p) = G (t, p) := by
    simp [C]
  have zX3 (t : Real) (ht : t ∈ T) (p : S1) :
      Function.Bijective (fderiv Real (fun x => C (t, x)) p) := by
    have hNt : Qh Real ∞ (fun x => N (t, x)) :=
      hN.comp (contDiff_const.prodMk contDiff_id)
    have hinj := zXZ
      (fderiv Real (fun x => G (t, x)) p) p (by simp)
      (zX0 (hf t ht) (sO t) (fun _ => rfl) p)
    have heq : (fderiv Real (fun x => C (t, x)) p : E2 → E2) =
        fun v => fderiv Real (fun x => G (t, x)) p
          (v - inner Real (p : E2) v • (p : E2)) + inner Real (p : E2) v • N (t, p) := by
      rw [zX2]
      exact funext (qnG (sO t) hNt (by simp))
    have hi : Function.Injective (fderiv Real (fun x => C (t, x)) p) := by
      rw [heq]
      simpa only [N, qAL] using hinj
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let F : P2 → P2 := fun z => (z.1, C z)
  have hF : Qh Real ∞ F := contDiff_fst.prodMk hC
  have bnS (t : Real) (ht : t ∈ T) (p : S1) :
      Function.Bijective (fderiv Real F (t, p)) := by
    have hder : fderiv Real F (t, (p : E2)) =
        (ContinuousLinearMap.fst Real Real E2).prod (fderiv Real C (t, (p : E2))) := by
      change fderiv Real (fun z : P2 => (z.1, C z)) (t, (p : E2)) = _
      have hh := ((contDiff_fst (𝕜 := Real) (n := ∞)).differentiable (by simp)
        (t, (p : E2))).fderiv_prodMk (hC.differentiable (by simp) (t, (p : E2)))
      rw [fderiv_fst] at hh
      exact hh
    have aJ1 (v : E2) :
        (fderiv Real F (t, (p : E2)) (0, v)).2 = fderiv Real (fun x => C (t, x)) p v := by
      have h := ((hC.differentiable (by simp) (t, (p : E2))).hasFDerivAt.comp (p : E2)
        (hasFDerivAt_prodMk_right t (p : E2))).fderiv
      rw [hder]
      have hv := congrArg (fun L : E2 →L[Real] E2 => L v) h.symm
      change fderiv Real C (t, p) (0, v) = fderiv Real (fun x => C (t, x)) p v at hv
      simpa using hv
    have hi : Function.Injective (fderiv Real F (t, p)) := by
      intro u v huv
      have htime : u.1 = v.1 := by
        have h := congrArg Prod.fst huv
        have hu' : (fderiv Real F (t, p) u).1 = u.1 := by
          have hh := congrArg Prod.fst (congrArg (fun L : P2 →L[Real] P2 => L u) hder)
          change (fderiv Real F (t, (p : E2)) u).1 = u.1 at hh
          exact hh
        have hv' : (fderiv Real F (t, p) v).1 = v.1 := by
          have hh := congrArg Prod.fst (congrArg (fun L : P2 →L[Real] P2 => L v) hder)
          change (fderiv Real F (t, (p : E2)) v).1 = v.1 at hh
          exact hh
        exact hu'.symm.trans (h.trans hv')
      have hd : fderiv Real F (t, p) (0, u.2 - v.2) = 0 := by
        have he : (0, u.2 - v.2) = u - v := by ext <;> simp [htime]
        rw [he, map_sub]
        exact sub_eq_zero.mpr huv
      have hx : u.2 - v.2 = 0 := (zX3 t ht p).1 (by
        simpa only [aJ1, Prod.snd_zero, map_zero] using congrArg Prod.snd hd)
      exact Prod.ext htime (sub_eq_zero.mp hx)
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  have hinj : InjOn F (T ×ˢ sphere 0 1) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨s, y⟩ ⟨hs, hy⟩ he
    have hts : t = s := congrArg Prod.fst he
    subst s
    have hxy : G (t, x) = G (t, y) := by
      simpa only [F, arT t ⟨x, hx⟩, arT t ⟨y, hy⟩] using congrArg Prod.snd he
    exact Prod.ext rfl (congrArg Subtype.val ((hf t ht).isEmbedding.injective
      (show G (t, (⟨x, hx⟩ : S1)) = G (t, (⟨y, hy⟩ : S1)) from hxy)))
  obtain ⟨e, he, ht, heq, hes, hei⟩ :=
    Poincare.c0q
      (hT.prod (isCompact_sphere 0 1)) hinj (by
        rintro ⟨t, x⟩ ⟨ht, hx⟩
        exact zX1 hF (bnS t ht ⟨x, hx⟩))
  refine ⟨e, he, ?_, hes, hei, ?_, ?_⟩
  · rintro y ⟨⟨t, x⟩, ⟨htt, hx⟩, rfl⟩
    apply ht
    exact ⟨(t, x), ⟨htt, hx⟩, Prod.ext rfl (arT t ⟨x, hx⟩)⟩
  · intro z hz
    rw [heq hz]
  · intro t htt p
    have hp : (t, (p : E2)) ∈ T ×ˢ sphere 0 1 := ⟨htt, p.property⟩
    rw [heq (he hp)]
    exact Prod.ext rfl (arT t p)
end Poincare.Manifold.kG
end
end
section
set_option maxHeartbeats 800000
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E F : Type*} [Qd E] [Ja Real E]
  [FiniteDimensional Real E] [Qd F] [Qf Real F]
  {n : Nat} [Fact (Module.finrank Real E = n + 1)]
theorem msM
    {T : Set Real} (hT : Qz T)
    (f : Real × sphere (0 : E) 1 -> F)
    (hf : Qo (𝓘(Real, Real).prod (𝓡 n)) 𝓘(Real, F) ∞ f) :
    ∃ G : Real × E -> F, Qh Real ∞ G ∧
      ∀ t ∈ T, ∀ p : sphere (0 : E) 1, G (t, p) = f (t, p) := by
  classical
  let U : TopologicalSpace.Opens (Real × E) :=
    ⟨{q | q.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩
  let radial : U -> sphere (0 : E) 1 := fun q =>
    ⟨‖q.val.2‖⁻¹ • q.val.2, by simp [norm_smul, norm_ne_zero_iff.mpr q.property]⟩
  have hsp : Qo ((𝓘(Real, Real)).prod (𝓘(Real, E))) 𝓘(Real, E) ∞
      (fun q : U => q.val.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hn : Qo ((𝓘(Real, Real)).prod (𝓘(Real, E))) 𝓘(Real, Real) ∞
      (fun q : U => ‖q.val.2‖) := by
    intro q
    exact (contDiffAt_norm Real q.property).contMDiffAt.comp q (hsp q)
  have hr : Qo ((𝓘(Real, Real)).prod (𝓘(Real, E))) (𝓡 n) ∞ radial :=
    ((hn.inv₀ (fun q => norm_ne_zero_iff.mpr q.property)).smul hsp).codRestrict_sphere _
  let g : Real × E -> F := fun q =>
    if hq : q.2 = 0 then 0 else f (q.1, radial ⟨q, hq⟩)
  have hg : Qv Real ∞ g U := by
    intro q hq
    have hs : Qo ((𝓘(Real, Real)).prod (𝓘(Real, E))) 𝓘(Real, F) ∞
        (fun y : U => g y.val) := by
      convert hf.comp ((contMDiff_fst.comp contMDiff_subtype_val).prodMk hr) using 1
      funext y
      exact dif_neg y.property
    have hs' := contMDiffAt_subtype_iff.mp (hs ⟨q, hq⟩)
    rw [← modelWithCornersSelf_prod] at hs'
    rw [chartedSpaceSelf_prod] at hs'
    exact hs'.contDiffAt.contDiffWithinAt
  have hTU : T ×ˢ sphere (0 : E) 1 ⊆ U := fun q hq =>
    ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩
  obtain ⟨G, V, hG, _, hTV, _, heq⟩ :=
    Poincare.Analysis.do3
      (hT.prod (isCompact_sphere 0 1)) U.isOpen hTU g hg
  refine ⟨G, hG, ?_⟩
  intro t ht p
  rw [heq (hTV ⟨ht, p.property⟩)]
  have hp : p.val ≠ 0 := ne_zero_of_mem_unit_sphere p
  simp [g, hp, radial]
private abbrev E3 := Qa Real (Fin 3)
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
end Poincare.Manifold.kG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E A H M : Type*} [Qd E] [Qf Real E]
  [Qd A] [Qf Real A]
  [Qb H] [Qb M] [Qg H M] [T2Space M]
  {I : Qy Real A H}
theorem iIs
    (e : Qe E M)
    (he : Qi 𝓘(Real, E) I ∞ e e.source)
    (hei : Qi I 𝓘(Real, E) ∞ e.symm e.target)
    {L : Set E} (hL : Qz L) (hLs : L ⊆ e.source)
    (F : Real -> Qq 𝓘(Real, E) 𝓘(Real, E) E E ∞)
    (hF0 : ∀ x, F 0 x = x)
    (hFs : Qh Real ∞ (fun p : Real × E => F p.1 p.2))
    (arE : ∀ t x, x ∉ L -> F t x = x) :
    Qz (e '' L) ∧ e '' L ⊆ e.target ∧
      ∃ dQ : Real -> Qq I I M M ∞,
      (∀ x, dQ 0 x = x) ∧
      Qo (𝓘(Real, Real).prod I) I ∞ (fun p : Real × M => dQ p.1 p.2) ∧
      (∀ t x, x ∉ e '' L -> dQ t x = x) ∧
      ∀ t x, x ∈ e.source -> dQ t (e x) = e (F t x) := by
  classical
  have zGx (t : Real) (x : E) (hx : x ∉ L) :
      (F t).symm x = x := by
    apply (F t).injective
    change F t ((F t).symm x) = F t x
    rw [(F t).apply_symm_apply, arE t x hx]
  have hmaps (D : Qq 𝓘(Real, E) 𝓘(Real, E) E E ∞)
      (hD : ∀ x ∉ L, D x = x) : MapsTo D e.source e.source := by
    intro x hx
    by_contra hout
    have hnot : D x ∉ L := fun h => hout (hLs h)
    have heq : D x = x := D.injective (hD (D x) hnot)
    exact hout (heq.symm ▸ hx)
  have hFt (t : Real) := hmaps (F t) (arE t)
  have msQ (t : Real) := hmaps (F t).symm (zGx t)
  let U : Opens M := ⟨e.target, e.open_target⟩
  let K : Set M := e '' L
  have hK : Qz K := hL.image_of_continuousOn (he.continuousOn.mono hLs)
  have hKU : K ⊆ e.target := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_source (hLs hy)
  let g (t : Real) (y : U) : U :=
    ⟨e (F t (e.symm y)), e.map_source (hFt t (e.map_target y.property))⟩
  let gi (t : Real) (y : U) : U :=
    ⟨e ((F t).symm (e.symm y)), e.map_source (msQ t (e.map_target y.property))⟩
  have hg (t : Real) : Qo I I ∞ (g t) := by
    intro y
    apply (ContMDiffAt.subtypeVal_comp_iff U (g t) y).mp
    change Qp I I ∞ (fun z : U => e (F t (e.symm z))) y
    exact (he.contMDiffAt (e.open_source.mem_nhds
      (hFt t (e.map_target y.property)))).comp y
      ((F t).contMDiff.contMDiffAt.comp y
        ((hei.contMDiffAt (e.open_target.mem_nhds y.property)).comp y
          contMDiff_subtype_val.contMDiffAt))
  have hgi (t : Real) : Qo I I ∞ (gi t) := by
    intro y
    apply (ContMDiffAt.subtypeVal_comp_iff U (gi t) y).mp
    change Qp I I ∞ (fun z : U => e ((F t).symm (e.symm z))) y
    exact (he.contMDiffAt (e.open_source.mem_nhds
      (msQ t (e.map_target y.property)))).comp y
      ((F t).symm.contMDiff.contMDiffAt.comp y
        ((hei.contMDiffAt (e.open_target.mem_nhds y.property)).comp y
          contMDiff_subtype_val.contMDiffAt))
  let G (t : Real) : Qq I I U U ∞ := {
    toEquiv := {
      toFun := g t
      invFun := gi t
      left_inv := by
        intro y
        apply Subtype.ext
        change e ((F t).symm (e.symm (e (F t (e.symm y))))) = y
        rw [e.left_inv (hFt t (e.map_target y.property)), (F t).symm_apply_apply,
          e.right_inv y.property]
      right_inv := by
        intro y
        apply Subtype.ext
        change e (F t (e.symm (e ((F t).symm (e.symm y))))) = y
        rw [e.left_inv (msQ t (e.map_target y.property)), (F t).apply_symm_apply,
          e.right_inv y.property] }
    contMDiff_toFun := hg t
    contMDiff_invFun := hgi t }
  have atp (t : Real) (y : U) (hy : (y : M) ∉ K) : G t y = y := by
    have hx : e.symm y ∉ L := by
      intro hx
      exact hy ⟨e.symm y, hx, e.right_inv y.property⟩
    apply Subtype.ext
    change e (F t (e.symm y)) = y
    rw [arE t _ hx, e.right_inv y.property]
  have hex (t : Real) := Diffeomorph.fZg U (G t) hK hKU (atp t)
  choose dQ aaV b7n using hex
  have jU (t : Real) (y : M) (hy : y ∈ e.target) :
      dQ t y = e (F t (e.symm y)) := aaV t ⟨y, hy⟩
  have bi2 (y : M) : dQ 0 y = y := by
    by_cases hy : y ∈ e.target
    · rw [jU 0 y hy, hF0, e.right_inv hy]
    · exact b7n 0 y (fun h => hy (hKU h))
  have hsmooth : Qo (𝓘(Real, Real).prod I) I ∞
      (fun p : Real × M => dQ p.1 p.2) := by
    have hFm : Qo (𝓘(Real, Real).prod 𝓘(Real, E)) 𝓘(Real, E) ∞
        (fun p : Real × E => F p.1 p.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hFs.contMDiff
    intro p
    by_cases hp : p.2 ∈ e.target
    · have harg : Qp (𝓘(Real, Real).prod I)
          (𝓘(Real, Real).prod 𝓘(Real, E)) ∞
          (fun q : Real × M => (q.1, e.symm q.2)) p :=
        contMDiffAt_fst.prodMk
          ((hei.contMDiffAt (e.open_target.mem_nhds hp)).comp p contMDiffAt_snd)
      have hinner := hFm.contMDiffAt.comp p harg
      have oL := (he.contMDiffAt (e.open_source.mem_nhds
        (hFt p.1 (e.map_target hp)))).comp p hinner
      apply oL.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds hp)] with q hq
      exact jU q.1 q.2 hq
    · have hpK : p.2 ∉ K := fun h => hp (hKU h)
      apply contMDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hpK)] with q hq
      exact b7n q.1 q.2 hq
  refine ⟨hK, hKU, dQ, bi2, hsmooth, b7n, ?_⟩
  intro t x hx
  rw [jU t (e x) (e.map_source hx), e.left_inv hx]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E : Type*} [Qd E] [Qf Real E]
  [FiniteDimensional Real E]
theorem gOp
    {f : E -> E} (hf : Qh Real ∞ f) {a : E}
    (ha : Function.Bijective (fderiv Real f a)) :
    IsLocalDiffeomorphAt 𝓘(Real, E) 𝓘(Real, E) ∞ f a := by
  let U : Set E := {x | IsUnit (fderiv Real f x)}
  have hU : IsOpen U := Units.isOpen.preimage (hf.fderiv_right (m := ∞) (by simp)).continuous
  let A := ContinuousLinearEquiv.ofBijective (fderiv Real f a)
    (LinearMap.ker_eq_bot.mpr ha.1) (LinearMap.range_eq_top.mpr ha.2)
  have hd : Qr f A.toContinuousLinearMap a :=
    (hf.differentiable (by simp) a).hasFDerivAt
  let Q := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  let H := Q.restr U
  have hHa : a ∈ H.source := by
    rw [Q.restr_source' U hU]
    exact ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
      ContinuousLinearMap.isUnit_iff_bijective.mpr ha⟩
  have hHi : Qi 𝓘(Real, E) 𝓘(Real, E) ∞ H.symm H.target := by
    intro y hy
    have hz := H.map_target hy
    have hu' : H.symm y ∈ U := interior_subset hz.2
    have hu : IsUnit (fderiv Real f (H.symm y)) := hu'
    have hb := ContinuousLinearMap.isUnit_iff_bijective.mp hu
    let B := ContinuousLinearEquiv.ofBijective (fderiv Real f (H.symm y))
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
    have hdB : Qr H B.toContinuousLinearMap (H.symm y) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    exact (H.contDiffAt_symm hy hdB hf.contDiffAt).contMDiffWithinAt.mono (subset_univ _)
  let d : PartialDiffeomorph 𝓘(Real, E) 𝓘(Real, E) E E ∞ := {
    toPartialEquiv := H.toPartialEquiv
    open_source := H.open_source
    open_target := H.open_target
    contMDiffOn_toFun := hf.contMDiff.contMDiffOn
    contMDiffOn_invFun := hHi }
  exact ⟨d, hHa, fun _ _ => rfl⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
theorem msL
    {n : Nat}
    (dQ : Real -> Qq (𝓡 n) (𝓡 n)
      (Qa Real (Fin n)) (Qa Real (Fin n)) ∞)
    (aaV : Qh Real ∞
      (fun z : Real × Qa Real (Fin n) => dQ z.1 z.2))
    (hzero : ∀ x, dQ 0 x = x)
    {K : Set (Qa Real (Fin n))}
    (hK : Qz K)
    (hfix : ∀ t x, x ∉ K -> dQ t x = x)
    {r R : Real} (hr : 0 < r) (hrR : r < R) :
    ∃ F : Qq
        𝓘(Real, Real × Qa Real (Fin n))
        𝓘(Real, Real × Qa Real (Fin n))
        (Real × Qa Real (Fin n)) (Real × Qa Real (Fin n)) ∞,
      (∀ z, (F z).1 = z.1) ∧
      (∀ t ∈ closedBall (0 : Real) r, ∀ x, F (t, x) = (t, dQ t x)) ∧
      Qz (closedBall (0 : Real) R ×ˢ K) ∧
      ∀ z ∉ closedBall (0 : Real) R ×ˢ K, F z = z := by
  let χ : ContDiffBump (0 : Real) := ⟨r, R, hr, hrR⟩
  let a : Real -> Real := fun t => χ t * t
  have ha : Qh Real ∞ a := χ.contDiff.mul contDiff_id
  have hPm : Qo (𝓘(Real, Real).prod (𝓡 n)) (𝓡 n) ∞
      (fun z : Real × Qa Real (Fin n) => dQ z.1 z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact aaV.contMDiff
  have hPi := Poincare.Manifold.eYp dQ hPm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hPi
  let F : Qq
      𝓘(Real, Real × Qa Real (Fin n))
      𝓘(Real, Real × Qa Real (Fin n))
      (Real × Qa Real (Fin n)) (Real × Qa Real (Fin n)) ∞ := {
    toEquiv := {
      toFun := fun z => (z.1, dQ (a z.1) z.2)
      invFun := fun z => (z.1, (dQ (a z.1)).symm z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
    contMDiff_toFun := (contDiff_fst.prodMk
      (aaV.comp ((ha.comp contDiff_fst).prodMk contDiff_snd))).contMDiff
    contMDiff_invFun := (contDiff_fst.prodMk
      (hPi.contDiff.comp ((ha.comp contDiff_fst).prodMk contDiff_snd))).contMDiff }
  refine ⟨F, fun _ => rfl, ?_, (isCompact_closedBall 0 R).prod hK, ?_⟩
  · intro t ht x
    change (t, dQ (χ t * t) x) = _
    rw [χ.one_of_mem_closedBall ht, one_mul]
  · rintro ⟨t, x⟩ hz
    change (t, dQ (χ t * t) x) = (t, x)
    by_cases ht : t ∈ closedBall (0 : Real) R
    · rw [hfix _ x (fun hx => hz ⟨ht, hx⟩)]
    · rw [χ.zero_of_le_dist (le_of_lt (not_le.mp ht)), zero_mul, hzero]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
def dsq (a b s t : Real) : Real :=
  s * t + a + (b - a) * Real.smoothTransition (2 * t + 1 / 2)
theorem mvZ (a b s : Real) :
    Qh Real ∞ (dsq a b s) := by
  exact ((contDiff_const.mul contDiff_id).add contDiff_const).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)))
theorem qyo (a b s t : Real) (ht : t ≤ -(1 / 4)) :
    dsq a b s t = a + s * t := by
  rw [dsq, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring
theorem qyp (a b s t : Real) (ht : 1 / 4 ≤ t) :
    dsq a b s t = b + s * t := by
  rw [dsq, Real.smoothTransition.one_of_one_le (by linarith)]
  ring
theorem qyq {a b s : Real} (hab : a ≤ b) (hs : 0 < s)
    (t : Real) : 0 < deriv (dsq a b s) t := by
  let k : Real → Real := fun t => Real.smoothTransition (2 * t + 1 / 2)
  have hk : Qh Real ∞ k := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hkm : Monotone k := fun x y hxy => Real.smoothTransition.monotone (by linarith)
  have hd := (((hasDerivAt_id t).const_mul s).add_const a).add
    (((hk.differentiable (by simp)) t).hasDerivAt.const_mul (b - a))
  have hd' : Ql (dsq a b s) (s + (b - a) * deriv k t) t := by
    convert! hd using 1
    simp
  rw [hd'.deriv]
  exact add_pos_of_pos_of_nonneg hs (mul_nonneg (sub_nonneg.mpr hab) hkm.deriv_nonneg)
theorem zQ1 {a b s : Real} (hab : a ≤ b) (hs : 0 < s) :
    StrictMono (dsq a b s) :=
  strictMono_of_deriv_pos (qyq hab hs)
theorem zQ2 {a b s : Real} (hs : 0 < s) :
    Surjective (dsq a b s) := by
  intro y
  let l := min (-(1 / 4) : Real) ((y - a) / s)
  let u := max (1 / 4 : Real) ((y - b) / s)
  have hl : dsq a b s l ≤ y := by
    rw [qyo a b s l (min_le_left _ _)]
    have h := (le_div_iff₀ hs).mp (min_le_right (-(1 / 4) : Real) ((y - a) / s))
    dsimp only [l]
    nlinarith
  have hu : y ≤ dsq a b s u := by
    rw [qyp a b s u (le_max_left _ _)]
    have h := (div_le_iff₀ hs).mp (le_max_right (1 / 4 : Real) ((y - b) / s))
    dsimp only [u]
    nlinarith
  exact intermediate_value_univ l u (mvZ a b s).continuous ⟨hl, hu⟩
def qyr {a b s : Real} (hab : a ≤ b) (hs : 0 < s) :
    Real ≃ₘ[Real] Real := by
  let H := dsq a b s
  let D := Plane.ez5
    ((mvZ a b s).comp (contDiff_snd :
      Qh Real ∞ (Prod.snd : Real × Real → Real)))
    (fun _ t => qyq hab hs t)
    (fun _ => zQ2 hs)
  let K : Real → Real := fun y => (D.symm (0, y)).2
  have hright (y : Real) : H (K y) = y := by
    have h := congrArg Prod.snd (D.apply_symm_apply (0, y))
    exact h
  have hleft (x : Real) : K (H x) = x :=
    congrArg Prod.snd (D.symm_apply_apply (0, x))
  exact {
    toFun := H
    invFun := K
    left_inv := hleft
    right_inv := hright
    contMDiff_toFun := (mvZ a b s).contMDiff
    contMDiff_invFun := (D.symm.contDiff.snd.comp
      (f := fun y : Real => (0, y)) (contDiff_const.prodMk contDiff_id)).contMDiff }
@[simp] theorem afvL {a b s : Real}
    (hab : a ≤ b) (hs : 0 < s) (t : Real) :
    qyr hab hs t = dsq a b s t := rfl
end Poincare.Manifold.kG
end
end
section
open scoped BigOperators
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
noncomputable def dsh (p : Polygon E n) (X H : E →ₗ[ℝ] ℝ) (q : E) : ZMod 2 :=
  ∑ i, cvU X H (p i) (p (finRotate n i)) q
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qd E] [Qf ℝ E]
  {p : Polygon E 3}
theorem amq.qsI (hp : amq p) :
    AffineIndependent ℝ p := by
  apply (affineIndependent_iff_not_collinear_of_ne (p := p)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)).2
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have heq := (hp.aVV 1 2).mp (by
      simpa [aRu] using h.symm.mem_segment)
    exact (by decide : ¬((1 : Fin 3) = 2 ∨ 1 = finRotate 3 2)) heq
  · have heq := (hp.aVV 2 0).mp (by
      simpa [aRu] using h.symm.mem_segment)
    exact (by decide : ¬((2 : Fin 3) = 0 ∨ 2 = finRotate 3 0)) heq
  · have heq := (hp.aVV 0 1).mp (by
      simpa [aRu] using h.symm.mem_segment)
    exact (by decide : ¬((0 : Fin 3) = 1 ∨ 0 = finRotate 3 1)) heq
variable [FiniteDimensional ℝ E]
def amq.msE (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) : AffineBasis (Fin 3) ℝ E where
  toFun := p
  ind' := hp.qsI
  tot' := hp.qsI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [hdim])
theorem amq.zFE (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) :
    p.boundary ℝ = frontier (convexHull ℝ (range p)) :=
  zFF (hp.msE hdim)
end Poincare.Manifold.kG.Plane
end
