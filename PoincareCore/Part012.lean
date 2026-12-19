/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Order.RelSeries
import Mathlib.Order.Fin.Basic
import PoincareCore.Part009
import PoincareCore.Part002
import PoincareCore.Part001
import PoincareCore.Part003
import PoincareCore.Part007
import PoincareCore.Part006
import PoincareCore.Part005
import PoincareCore.Part004
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => HasDerivAt
local notation:max "Qd" => ContDiffOn
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => AddCircle
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => Continuous
local notation:max "Qk" => ContDiff
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => IntervalIntegrable
local notation:max "Qn" => ContMDiffAt
local notation:max "Qo" => IsManifold
local notation:max "Qp" => OpenPartialHomeomorph
local notation:max "Qq" => CompleteSpace
local notation:max "Qr" => ContDiffAt
local notation:max "Qs" => ContMDiff
local notation:max "Qt" => InnerProductSpace
local notation:max "Qu" => TangentSpace
local notation:max "Qv" => DifferentiableAt
local notation:max "Qw" => MDifferentiableAt
local notation:max "Qx" => HasDerivWithinAt
local notation:max "Qy" => ModelWithCorners
local notation:max "Qz" => MetricSpace
local notation:max "Ja" => HasFDerivAt
local notation:max "Jb" => IsCompact
local notation:max "Jc" => TangentBundle
local notation:max "Jd" => UniqueDiffOn
local notation:max "Je" => TendstoUniformlyOn
local notation:max "Jf" => Diffeomorph
local notation:max "Jg" => NontriviallyNormedField
local notation:max "Jh" => HasCompactSupport
local notation:max "Ji" => PseudoMetricSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
namespace PoincareMT
open Matrix
open PoincareMT.Surface.Combinatorial.Incidence
noncomputable def btf {I : Type*} (i : I) : I → ZMod 2 := by
  classical
  exact fun j => if j = i then 1 else 0
@[simp]
theorem ae1u {I : Type*} (i : I) :
    btf i i = 1 := by
  simp [btf]
@[simp]
theorem le7 {I : Type*} {i j : I} (h : j ≠ i) :
    btf i j = 0 := by
  simp [btf, h]
def bPe {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ e, e ≠ e0 ∧ x e ≠ 0 ∧
    (((ends e).1 = a ∧ (ends e).2 = b) ∨
      ((ends e).1 = b ∧ (ends e).2 = a))
  symm := ⟨by
    rintro a b ⟨hab, e, he0, hxe, rP⟩
    exact ⟨hab.symm, e, he0, hxe, rP.elim Or.inr Or.inl⟩⟩
  loopless := ⟨by
    intro a
    rintro ⟨haa, -⟩
    exact haa rfl⟩
theorem uJV
    {V E : Type*} [Finite V] [Fintype E]
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (bap : (a4f ends).transpose.mulVecLin x = 0)
    (hx0 : x e0 ≠ 0)
    (bOB : (ends e0).1 ≠ (ends e0).2) :
    (bPe ends x e0).Reachable
      (ends e0).1 (ends e0).2 := by
  classical
  let _ := Fintype.ofFinite V
  let G := bPe ends x e0
  let u := (ends e0).1
  let v := (ends e0).2
  have huv : u ≠ v := by
    simpa [u, v] using bOB
  by_contra hreachable
  have hv : ¬ G.Reachable u v := by
    simpa [G, u, v] using hreachable
  let component : V → ZMod 2 := fun w => if G.Reachable u w then 1 else 0
  have uJW (e : E) (he0 : e ≠ e0) (hxe : x e ≠ 0) :
      G.Reachable u (ends e).1 ↔ G.Reachable u (ends e).2 := by
    by_cases aM0 : (ends e).1 = (ends e).2
    · simp [aM0]
    · have hadj : G.Adj (ends e).1 (ends e).2 := by
        exact ⟨aM0, e, he0, hxe, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨fun h => h.trans hadj.reachable,
        fun h => h.trans hadj.symm.reachable⟩
  have hterm (e : E) (he0 : e ≠ e0) :
      x e * (component (ends e).1 + component (ends e).2) = 0 := by
    by_cases hxe : x e = 0
    · simp [hxe]
    · have aap := uJW e he0 hxe
      by_cases fO : G.Reachable u (ends e).1
      · have kJ : G.Reachable u (ends e).2 := aap.mp fO
        simp [component, fO, kJ, CharTwo.add_self_eq_zero]
      · have kJ : ¬ G.Reachable u (ends e).2 := by
          exact fun h => fO (aap.mpr h)
        simp [component, fO, kJ]
  have uJX : (a4f ends).transpose.mulVec x = 0 := by
    change (a4f ends).transpose.mulVec x = 0 at bap
    exact bap
  have aFr : x ⬝ᵥ (a4f ends).mulVec component = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec
      (a4f ends) component x]
    rw [uJX]
    simp
  have hsum :
      (∑ e, x e * (component (ends e).1 + component (ends e).2)) = 0 := by
    simpa [dotProduct, iah] using aFr
  have hsum_single :
      (∑ e, x e * (component (ends e).1 + component (ends e).2)) = x e0 := by
    rw [Finset.sum_eq_single e0]
    · simp [component, u, v, hv]
    · intro e _ he0
      exact hterm e he0
    · simp
  exact hx0 (hsum_single.symm.trans hsum)
noncomputable def bWJ {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (d : (bPe ends x e0).Dart) : E :=
  Classical.choose d.adj.2
theorem jxH {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (d : (bPe ends x e0).Dart) :
    bWJ ends x e0 d ≠ e0 ∧
      x (bWJ ends x e0 d) ≠ 0 ∧
      ((((ends (bWJ ends x e0 d)).1 = d.fst ∧
          (ends (bWJ ends x e0 d)).2 = d.snd)) ∨
        ((ends (bWJ ends x e0 d)).1 = d.snd ∧
          (ends (bWJ ends x e0 d)).2 = d.fst)) := by
  exact Classical.choose_spec d.adj.2
theorem uJY {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (d : (bPe ends x e0).Dart) :
    bWJ ends x e0 d ≠ e0 :=
  (jxH ends x e0 d).1
theorem oGg {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (d : (bPe ends x e0).Dart) :
    x (bWJ ends x e0 d) ≠ 0 :=
  (jxH ends x e0 d).2.1
theorem uJZ {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (d : (bPe ends x e0).Dart) :
    (((ends (bWJ ends x e0 d)).1 = d.fst ∧
        (ends (bWJ ends x e0 d)).2 = d.snd) ∨
      ((ends (bWJ ends x e0 d)).1 = d.snd ∧
        (ends (bWJ ends x e0 d)).2 = d.fst)) :=
  (jxH ends x e0 d).2.2
noncomputable def d7f {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    {a b : V}
    (p : (bPe ends x e0).Walk a b) : E → ZMod 2 := by
  classical
  exact (p.darts.map fun d =>
    btf (bWJ ends x e0 d)).sum
@[simp]
theorem uJ0 {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E) (a : V) :
    d7f ends x e0
      (SimpleGraph.Walk.nil :
        (bPe ends x e0).Walk a a) = 0 := by
  simp [d7f]
@[simp]
theorem jxI {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    {a b c : V}
    (h : (bPe ends x e0).Adj a b)
    (p : (bPe ends x e0).Walk b c) :
    d7f ends x e0 (SimpleGraph.Walk.cons h p) =
      btf (bWJ ends x e0 ⟨(a, b), h⟩) +
        d7f ends x e0 p := by
  simp [d7f]
private theorem oGh
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (e : E) :
    (a4f ends).transpose.mulVec (btf e) =
      btf (ends e).1 + btf (ends e).2 := by
  classical
  have af9 : btf e = Pi.single e 1 := by
    ext j
    simp [btf, Pi.single_apply, eq_comm]
  rw [af9]
  rw [Matrix.mulVec_single_one]
  ext w
  simp [a4f, btf, eq_comm]
theorem uJ1
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (d : (bPe ends x e0).Dart) :
    (a4f ends).transpose.mulVec
        (btf (bWJ ends x e0 d)) =
      btf d.fst + btf d.snd := by
  rw [oGh]
  rcases uJZ ends x e0 d with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2, add_comm]
theorem uJ2
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    {a b : V}
    (p : (bPe ends x e0).Walk a b) :
    (a4f ends).transpose.mulVec
        (d7f ends x e0 p) =
      btf a + btf b := by
  classical
  induction p with
  | nil =>
      rw [uJ0, Matrix.mulVec_zero]
      ext w
      simp [CharTwo.add_self_eq_zero]
  | @cons a b c h p ih =>
      rw [jxI, Matrix.mulVec_add,
        uJ1, ih]
      ext w
      simp only [Pi.add_apply]
      calc
        (btf a w + btf b w) +
            (btf b w + btf c w) =
            btf a w +
              (btf b w + btf b w) +
                btf c w := by ring
        _ = btf a w + btf c w := by
          rw [CharTwo.add_self_eq_zero]
          simp
theorem uJ3
    {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    {a b : V}
    (p : (bPe ends x e0).Walk a b)
    {e : E} (he : x e = 0) :
    d7f ends x e0 p e = 0 := by
  classical
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
      rw [jxI]
      simp only [Pi.add_apply]
      have aOl : bWJ ends x e0 ⟨(a, b), h⟩ ≠ e := by
        intro hce
        have hn := oGg ends x e0 ⟨(a, b), h⟩
        rw [hce, he] at hn
        exact hn rfl
      rw [le7 aOl.symm, ih]
      simp
theorem uJ4
    {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    {a b : V}
    (p : (bPe ends x e0).Walk a b) :
    d7f ends x e0 p e0 = 0 := by
  classical
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
      rw [jxI]
      have aOl := uJY ends x e0 ⟨(a, b), h⟩
      rw [Pi.add_apply, le7 (Ne.symm aOl), ih]
      simp
theorem uJ5
    {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    {a b : V}
    (p : (bPe ends x e0).Walk a b) :
    Function.support (d7f ends x e0 p) ⊆
      {e | ∃ d ∈ p.darts, bWJ ends x e0 d = e} := by
  classical
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
      intro e he
      by_cases hhead : bWJ ends x e0 ⟨(a, b), h⟩ = e
      · exact ⟨⟨(a, b), h⟩, by simp, hhead⟩
      · have htail : d7f ends x e0 p e ≠ 0 := by
          intro htail
          apply he
          rw [jxI, Pi.add_apply,
            le7 (Ne.symm hhead), htail]
          simp
        obtain ⟨d, hd, hde⟩ := ih htail
        exact ⟨d, by simp [hd], hde⟩
noncomputable def dAQ {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (p : (bPe ends x e0).Walk
      (ends e0).1 (ends e0).2) : E → ZMod 2 := by
  classical
  exact d7f ends x e0 p + btf e0
theorem uJ6
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (p : (bPe ends x e0).Walk
      (ends e0).1 (ends e0).2) :
    (a4f ends).transpose.mulVecLin
      (dAQ ends x e0 p) = 0 := by
  classical
  change (a4f ends).transpose.mulVec
    (dAQ ends x e0 p) = 0
  rw [dAQ, Matrix.mulVec_add,
    uJ2, oGh]
  ext w
  simp only [Pi.add_apply, Pi.zero_apply]
  calc
    (btf (ends e0).1 w + btf (ends e0).2 w) +
        (btf (ends e0).1 w + btf (ends e0).2 w) =
        (btf (ends e0).1 w + btf (ends e0).1 w) +
          (btf (ends e0).2 w + btf (ends e0).2 w) := by
            ring
    _ = 0 := by simp [CharTwo.add_self_eq_zero]
theorem uJ7
    {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (p : (bPe ends x e0).Walk
      (ends e0).1 (ends e0).2) :
    dAQ ends x e0 p ≠ 0 := by
  classical
  intro hzero
  have he0 := congrFun hzero e0
  simp only [dAQ, Pi.add_apply, Pi.zero_apply] at he0
  rw [uJ4] at he0
  simp at he0
theorem oGi
    {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (hx0 : x e0 ≠ 0)
    (p : (bPe ends x e0).Walk
      (ends e0).1 (ends e0).2) :
    Function.support (dAQ ends x e0 p) ⊆
      Function.support x := by
  classical
  intro e le8
  by_contra hxe
  have oGj : x e = 0 := not_ne_iff.mp hxe
  have he0 : e ≠ e0 := by
    intro heq
    subst e
    exact hx0 oGj
  apply le8
  simp [dAQ,
    uJ3 ends x e0 p oGj,
    he0]
theorem uJ8
    {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (p : (bPe ends x e0).Walk
      (ends e0).1 (ends e0).2) :
    Function.support (dAQ ends x e0 p) ⊆
      ({e0} ∪
        {e | ∃ d ∈ p.darts, bWJ ends x e0 d = e}) := by
  classical
  intro e le8
  by_cases he0 : e = e0
  · exact Set.mem_union_left _ (Set.mem_singleton_iff.mpr he0)
  · apply Set.mem_union_right
    apply uJ5 ends x e0 p
    intro hchain
    apply le8
    simp [dAQ, hchain, he0]
theorem uJ9
    {V E : Type*}
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (hx0 : x e0 ≠ 0)
    (p : (bPe ends x e0).Walk
      (ends e0).1 (ends e0).2) :
    ({e0} ∪
        {e | ∃ d ∈ p.darts, bWJ ends x e0 d = e}) ⊆
      Function.support x := by
  intro e he
  rcases he with he | ⟨d, -, hde⟩
  · have heq : e = e0 := Set.mem_singleton_iff.mp he
    change x e ≠ 0
    simpa only [heq] using hx0
  · rw [← hde]
    exact oGg ends x e0 d
theorem uKa
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (hx0 : x e0 ≠ 0)
    (p : (bPe ends x e0).Walk
      (ends e0).1 (ends e0).2)
    (aFM : ∀ y : E → ZMod 2,
      (a4f ends).transpose.mulVecLin y = 0 → y ≠ 0 →
      Function.support y ⊆ Function.support x →
      Function.support x ⊆ Function.support y) :
    Function.support (dAQ ends x e0 p) =
      Function.support x := by
  apply Set.Subset.antisymm
  · exact oGi ends x e0 hx0 p
  · exact aFM _ (uJ6 ends x e0 p)
      (uJ7 ends x e0 p)
      (oGi ends x e0 hx0 p)
theorem uKb
    {V E : Type*} [Fintype E]
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (hx0 : x e0 ≠ 0)
    (p : (bPe ends x e0).Walk
      (ends e0).1 (ends e0).2)
    (aFM : ∀ y : E → ZMod 2,
      (a4f ends).transpose.mulVecLin y = 0 → y ≠ 0 →
      Function.support y ⊆ Function.support x →
      Function.support x ⊆ Function.support y) :
    Function.support (dAQ ends x e0 p) =
        ({e0} ∪
          {e | ∃ d ∈ p.darts, bWJ ends x e0 d = e}) ∧
      ({e0} ∪
          {e | ∃ d ∈ p.darts, bWJ ends x e0 d = e}) =
        Function.support x := by
  let gvY : Set E := {e0} ∪
    {e | ∃ d ∈ p.darts, bWJ ends x e0 d = e}
  have oGk := uKa
    ends x e0 hx0 p aFM
  have le9 :
      Function.support (dAQ ends x e0 p) ⊆ gvY := by
    simpa only [gvY] using
      uJ8 ends x e0 p
  have iam : gvY ⊆ Function.support x := by
    simpa only [gvY] using
      uJ9 ends x e0 hx0 p
  have uKc : Function.support x ⊆ gvY := by
    rw [← oGk]
    exact le9
  have oGl : gvY = Function.support x :=
    Set.Subset.antisymm iam uKc
  exact ⟨oGk.trans oGl.symm, oGl⟩
theorem uKd
    {V E : Type*} [Finite V] [Fintype E]
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (bap : (a4f ends).transpose.mulVecLin x = 0)
    (hx0 : x e0 ≠ 0)
    (bOB : (ends e0).1 ≠ (ends e0).2)
    (aFM : ∀ y : E → ZMod 2,
      (a4f ends).transpose.mulVecLin y = 0 → y ≠ 0 →
      Function.support y ⊆ Function.support x →
      Function.support x ⊆ Function.support y) :
    ∃ p : (bPe ends x e0).Walk
        (ends e0).1 (ends e0).2,
      p.IsPath ∧ ¬ p.Nil ∧
        Function.support (dAQ ends x e0 p) =
          ({e0} ∪
            {e | ∃ d ∈ p.darts, bWJ ends x e0 d = e}) ∧
        ({e0} ∪
            {e | ∃ d ∈ p.darts, bWJ ends x e0 d = e}) =
          Function.support x := by
  have hreachable := uJV
    ends x e0 bap hx0 bOB
  obtain ⟨p, hp⟩ := hreachable.exists_isPath
  obtain ⟨le9, iam⟩ :=
    uKb
      ends x e0 hx0 p aFM
  exact ⟨p, hp, SimpleGraph.Walk.not_nil_of_ne bOB,
    le9, iam⟩
theorem uJx
    {V E : Type*} [Finite V] [Fintype E]
    (ends : E → V × V) (x : E → ZMod 2) (e0 : E)
    (bap : (a4f ends).transpose.mulVecLin x = 0)
    (hx0 : x e0 ≠ 0)
    (bOB : (ends e0).1 ≠ (ends e0).2)
    (aFM : ∀ y : E → ZMod 2,
      (a4f ends).transpose.mulVecLin y = 0 → y ≠ 0 →
      Function.support y ⊆ Function.support x →
      Function.support x ⊆ Function.support y) :
    ∃ p : (bPe ends x e0).Walk
        (ends e0).1 (ends e0).2,
      p.IsPath ∧
        ∃ chosen : (bPe ends x e0).Dart → E,
          (∀ d, chosen d ≠ e0 ∧ x (chosen d) ≠ 0 ∧
            (((ends (chosen d)).1 = d.fst ∧ (ends (chosen d)).2 = d.snd) ∨
              ((ends (chosen d)).1 = d.snd ∧ (ends (chosen d)).2 = d.fst))) ∧
          ∀ e, x e ≠ 0 ↔
            e = e0 ∨ ∃ d ∈ p.darts, chosen d = e := by
  obtain ⟨p, hp, -, -, iam⟩ :=
    uKd
      ends x e0 bap hx0 bOB aFM
  refine ⟨p, hp, bWJ ends x e0, ?_, ?_⟩
  · intro d
    exact jxH ends x e0 d
  · intro e
    change e ∈ Function.support x ↔ _
    rw [← iam]
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
end PoincareMT
end
section
namespace PoincareMT.M65
theorem t7B {a b C delta ell d K : ℝ}
    (hab : a < b) (hdelta : 0 < delta) (hell : 0 < ell) (hd : 0 < d) (hK : 0 ≤ K) :
    ∃ B : ℝ, 1 < B ∧ ∃ T : ℝ, T ∈ Set.Ioo a b ∧ Real.exp (K * (b - T)) < 4 / 3 ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ≤ ell * Real.exp (-K * (b - a)) ∧
        r * B ≤ d ^ 2 ∧ T + d * r ^ 2 < b ∧
        ∃ n : ℕ, ∃ step : ℝ, 0 < step ∧ a + ((n : ℝ) + 2) * step = T ∧
          4 * step ≤ d * r ^ 2 ∧ C / B + 2 * step + (b - T) < delta := by
  let gtE := Real.log (4 / 3 : ℝ)
  have hlog : 0 < gtE := Real.log_pos (by norm_num)
  have htime : 0 < b - a := sub_pos.mpr hab
  have ae0H : 0 < 2 / (b - a) := div_pos (by norm_num) htime
  have ae0I : 0 < 4 * (|C| + 1) / delta := by positivity
  have ae0J : 0 ≤ 2 * K / gtE := by positivity
  let B := 2 + 2 / (b - a) + 4 * (|C| + 1) / delta + 2 * K / gtE
  have hB1 : 1 < B := by dsimp [B]; linarith
  have hB : 0 < B := by linarith
  have ep0 : 2 / (b - a) < B := by dsimp [B]; linarith
  have t7C : 4 * (|C| + 1) / delta < B := by dsimp [B]; linarith
  have t7D : 2 * K / gtE < B := by dsimp [B]; linarith
  have tO : 1 / B < b - a := by
    apply (div_lt_iff₀ hB).mpr
    have h := (div_lt_iff₀ htime).mp ep0
    linarith
  have hKB : K / B < gtE := by
    apply (div_lt_iff₀ hB).mpr
    have h := (div_lt_iff₀ hlog).mp t7D
    nlinarith
  have o8 : (C + 1) / B < delta / 4 := by
    apply (div_lt_iff₀ hB).mpr
    have h := (div_lt_iff₀ hdelta).mp t7C
    nlinarith [le_abs_self C]
  let T := b - 1 / B
  have hT : T ∈ Set.Ioo a b :=
    ⟨by dsimp [T]; linarith, by dsimp [T]; linarith [one_div_pos.mpr hB]⟩
  have hgrowth : Real.exp (K * (b - T)) < 4 / 3 := by
    have heq : K * (b - T) = K / B := by dsimp [T]; ring
    rw [heq]
    calc
      _ < Real.exp gtE := Real.exp_lt_exp.mpr hKB
      _ = 4 / 3 := Real.exp_log (by norm_num)
  let q := ell * Real.exp (-K * (b - a))
  have hq : 0 < q := mul_pos hell (Real.exp_pos _)
  let root := Real.sqrt (1 / (2 * B * d))
  have hroot : 0 < root := Real.sqrt_pos.mpr (by positivity)
  let r := min (1 / 2 : ℝ) (min (q / 2) (min (d ^ 2 / (2 * B)) root))
  have hr : 0 < r := by dsimp [r]; positivity
  have a9N : r ≤ 1 / 2 := min_le_left _ _
  have hrq : r ≤ q / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have orR : r ≤ min (d ^ 2 / (2 * B)) root :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hrB : r * B ≤ d ^ 2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num) hB)).mp
      (orR.trans (min_le_left _ _))
    nlinarith [sq_nonneg d]
  have bOk : r ^ 2 ≤ 1 / (2 * B * d) := by
    have hsq := pow_le_pow_left₀ hr.le (orR.trans (min_le_right _ _)) 2
    rwa [show root ^ 2 = 1 / (2 * B * d) from Real.sq_sqrt (by positivity)] at hsq
  have oT : d * r ^ 2 ≤ 1 / (2 * B) := by
    calc
      _ ≤ d * (1 / (2 * B * d)) := mul_le_mul_of_nonneg_left bOk hd.le
      _ = _ := by field_simp
  have kF : 1 / (2 * B) < 1 / B := by
    rw [one_div, one_div]
    exact (inv_lt_inv₀ (mul_pos (by norm_num) hB) hB).mpr (by linarith)
  have ko : T + d * r ^ 2 < b := by dsimp [T]; linarith
  have cQ : 0 < min (d * r ^ 2 / 4) (delta / 8) := by positivity
  obtain ⟨n, step, hstep, orS, j6⟩ := t56 hT.1 cQ
  have ae0K := orS.trans_le (min_le_left _ _)
  have ae0L := orS.trans_le (min_le_right _ _)
  refine ⟨B, hB1, T, hT, hgrowth, r, hr, by linarith, by change r ≤ q; linarith,
    hrB, ko, n, step, hstep, j6, by linarith, ?_⟩
  have hsum : C / B + (b - T) = (C + 1) / B := by dsimp [T]; ring
  calc
    C / B + 2 * step + (b - T) = (C + 1) / B + 2 * step := by rw [← hsum]; ring
    _ < delta := by linarith
end PoincareMT.M65
end
section
noncomputable section
open MeasureTheory FourierTransform Filter
open scoped Topology ENNReal NNReal ComplexConjugate
namespace Complex
private def h6m (a : ℂ → ℂ) (ha : AEStronglyMeasurable a volume)
    (C : ℝ) (hC : ∀ᵐ z ∂volume, ‖a z‖ ≤ C) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
  Lp.bs1 (fun z => ContinuousLinearMap.mul ℝ ℂ (a z))
    ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp_aestronglyMeasurable ha)
    C (hC.mono fun z hz => (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (a z)).trans hz)
private theorem ory (a : ℂ → ℂ) (ha : AEStronglyMeasurable a volume)
    (C : ℝ) (hC : ∀ᵐ z ∂volume, ‖a z‖ ≤ C)
    (u : Lp ℂ 2 (volume : Measure ℂ)) :
    h6m a ha C hC u =ᵐ[volume] fun z => a z * u z :=
  Lp.c9F _ _ _ _ u
private theorem t65 (a : ℂ → ℂ)
    (ha : AEStronglyMeasurable a volume) (C : ℝ)
    (hC : ∀ᵐ z ∂volume, ‖a z‖ ≤ C) (u : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖h6m a ha C hC u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ory a ha C hC u, hC] with z hz hbound
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
private theorem jtV :
    Measurable (fun z : ℂ => conj z / z) := by fun_prop
private theorem jtW (z : ℂ) : ‖conj z / z‖ ≤ 1 := by
  rw [norm_div, norm_conj]
  by_cases hz : z = 0
  · simp [hz]
  · simp [norm_ne_zero_iff.mpr hz]
def bkn : Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
  let F := (Lp.fourierTransformₗᵢ ℂ ℂ).toContinuousLinearEquiv
  (F.symm.toContinuousLinearMap.restrictScalars ℝ).comp
    ((h6m (fun z => conj z / z) jtV.aestronglyMeasurable
      1 (Eventually.of_forall jtW)).comp
        (F.toContinuousLinearMap.restrictScalars ℝ))
theorem t66 (u : Lp ℂ 2 (volume : Measure ℂ)) :
    (𝓕 (bkn u) : Lp ℂ 2 (volume : Measure ℂ)) =ᵐ[volume]
      fun z => (conj z / z) * (𝓕 u : Lp ℂ 2 (volume : Measure ℂ)) z := by
  change (Lp.fourierTransformₗᵢ ℂ ℂ)
    ((Lp.fourierTransformₗᵢ ℂ ℂ).symm (h6m (fun z => conj z / z)
      jtV.aestronglyMeasurable 1
      (Eventually.of_forall jtW) (𝓕 u))) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact ory _ _ _ _ _
theorem orf (u : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖bkn u‖ ≤ ‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℂ ℂ).symm (h6m (fun z => conj z / z)
    jtV.aestronglyMeasurable 1
    (Eventually.of_forall jtW) (𝓕 u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  simpa using t65 (fun z => conj z / z)
    jtV.aestronglyMeasurable 1
    (Eventually.of_forall jtW) (𝓕 u)
end Complex
end
end
section
open Filter
open scoped Topology
namespace MeasureTheory
variable {X E : Type*} [MeasurableSpace X] {mu : Measure X}
  [Qa E] [Qt ℝ E]
theorem MemLp.jta {u : X → E} (hu : MemLp u 2 mu)
    {theta : X → ℝ} (lX : AEStronglyMeasurable theta mu)
    (hbound : ∀ᵐ x ∂mu, |theta x| ≤ 1) : MemLp (fun x => theta x • u x) 2 mu := by
  refine hu.of_le (lX.smul hu.1) ?_
  filter_upwards [hbound] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hx
theorem Lp.t1r [IsFiniteMeasure mu] (u : Lp E 2 mu)
    {theta : X → ℝ} (lX : AEStronglyMeasurable theta mu)
    (hbound : ∀ᵐ x ∂mu, |theta x| ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ᵐ x ∂mu, ‖u x‖ ≤ C) :
    ‖u - ((Lp.memLp u).jta lX hbound).toLp (fun x => theta x • u x)‖ ^ 2 ≤
      C ^ 2 * ∫ x, (1 - theta x) ^ 2 ∂mu := by
  let cut : Lp E 2 mu :=
    ((Lp.memLp u).jta lX hbound).toLp (fun x => theta x • u x)
  have hscalar : MemLp (fun x => 1 - theta x) 2 mu := by
    apply MemLp.of_bound (aestronglyMeasurable_const.sub lX) 2
    filter_upwards [hbound] with x hx
    calc
      ‖1 - theta x‖ ≤ ‖(1 : ℝ)‖ + ‖theta x‖ := norm_sub_le _ _
      _ ≤ 2 := by
        simp only [Real.norm_eq_abs, abs_one]
        linarith
  have j8 : cut =ᵐ[mu] fun x => theta x • u x := MemLp.coeFn_toLp _
  have yJ := (Lp.memLp (u - cut)).norm.integrable_sq
  have fIy := hscalar.integrable_sq.const_mul (C ^ 2)
  have hpoint : ∀ᵐ x ∂mu, ‖(u - cut) x‖ ^ 2 ≤ C ^ 2 * (1 - theta x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub u cut, j8, hu] with x hsub hc hux
    rw [hsub, Pi.sub_apply, hc]
    have heq : u x - theta x • u x = (1 - theta x) • u x := by
      rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hC).mpr hux) (sq_nonneg _)).trans_eq (mul_comm _ _)
  change ‖u - cut‖ ^ 2 ≤ _
  rw [Lp.dzQ, ← integral_const_mul]
  exact integral_mono_ae yJ fIy hpoint
end MeasureTheory
end
section
namespace Complex
theorem oq9 {z : ℂ} (hz : ‖z‖ = 1) :
    I * (1 + z) / (1 - z) = ((I * (1 + z) / (1 - z)).re : ℂ) := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := normSq_eq_norm_sq z
    rw [hz, one_pow, normSq_apply] at h
    nlinarith only [h]
  apply Complex.ext
  · rfl
  · rw [ofReal_im, div_im]
    simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, one_re, one_im,
      sub_re, sub_im, zero_mul, one_mul, zero_add, zero_sub, mul_neg, neg_mul, neg_neg]
    rw [← sub_div]
    have hzero : (1 + z.re) * (1 - z.re) - z.im * z.im = 0 := by nlinarith
    rw [hzero, zero_div]
theorem t6f {z w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1)
    (heq : I * (1 + z) / (1 - z) = I * (1 + w) / (1 - w)) : z = w := by
  have h := (div_eq_div_iff (sub_ne_zero.mpr hz.symm) (sub_ne_zero.mpr hw.symm)).mp heq
  have mD : (1 + z) * (1 - w) = (1 + w) * (1 - z) := by
    apply mul_left_cancel₀ I_ne_zero
    simpa only [mul_assoc] using h
  linear_combination (1 / 2 : ℂ) * mD
theorem k5z (b : ℝ) {c : ℝ} (hc : 0 < c)
    {z w value : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (t6g : I * (1 + z) / (1 - z) = w)
    (hvalue : w - b - I * c = value * (w - b + I * c)) :
    csD b c z = value := by
  have hH := (div_eq_iff (sub_ne_zero.mpr hz1.symm)).mp t6g
  have hsum : z + 1 = -I * w * (1 - z) := by
    calc
      z + 1 = -I * (I * (1 + z)) := by simp [← mul_assoc, add_comm]
      _ = -I * (w * (1 - z)) := by rw [hH]
      _ = _ := by ring
  apply (div_eq_iff (gtB b hc hz)).mpr
  dsimp only [c9Q, dmj]
  rw [hsum]
  calc
    _ = -I * (w - b - I * c) * (1 - z) := by
      ring_nf
      simp [I_sq]
      ring
    _ = -I * (value * (w - b + I * c)) * (1 - z) := by rw [hvalue]
    _ = _ := by
      ring_nf
      simp [I_sq]
      ring
theorem t6e {q r : ℂ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hq1 : q ≠ 1) (hr1 : r ≠ 1) (hqr : q ≠ r) :
    ∃ b c : ℝ, 0 < c ∧ csD b c 1 = 1 ∧
      csD b c q = -1 ∧
      (csD b c r = I ∨ csD b c r = -I) := by
  let x := (I * (1 + q) / (1 - q)).re
  let y := (I * (1 + r) / (1 - r)).re
  have hqx : I * (1 + q) / (1 - q) = (x : ℂ) := oq9 hq
  have hry : I * (1 + r) / (1 - r) = (y : ℂ) := oq9 hr
  have hxy : x ≠ y := by
    intro heq
    apply hqr
    exact t6f hq1 hr1 (hqx.trans ((congrArg ofReal heq).trans hry.symm))
  have hone (b c : ℝ) : csD b c 1 = 1 := by
    norm_num [csD, c9Q, dmj]
  have ora {c : ℝ} (hc : 0 < c) : csD x c q = -1 :=
    k5z x hc hq.le hq1 hqx (by ring)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨x, y - x, sub_pos.mpr hlt, hone _ _, ora (sub_pos.mpr hlt), Or.inr ?_⟩
    apply k5z x (sub_pos.mpr hlt) hr.le hr1 hry
    push_cast
    ring_nf
    simp [I_sq]
    ring
  · refine ⟨x, x - y, sub_pos.mpr hgt, hone _ _, ora (sub_pos.mpr hgt), Or.inl ?_⟩
    apply k5z x (sub_pos.mpr hgt) hr.le hr1 hry
    push_cast
    ring_nf
    simp [I_sq]
    ring
end Complex
end
section
noncomputable section
open Set MeasureTheory Metric
open scoped Topology Convolution ContDiff
namespace PoincareMT.amO
variable {E : Type*} [Qa E] [Qf ℂ E]
def av2 (h : ℂ → E) (z : ℂ) : E :=
  (Real.pi : ℂ)⁻¹ • ∫ w : ℂ, (z - w)⁻¹ • h w
theorem ona {h : ℂ → E}
    (hh : Qj h) (hs : Jh h) (z : ℂ) :
    Integrable (fun w : ℂ => (z - w)⁻¹ • h w) :=
  (dPi z).integrable_smul_right_of_hasCompactSupport hh hs
theorem k3a (h : ℂ → E) :
    av2 h = fun z => (Real.pi : ℂ)⁻¹ •
      ((fun w : ℂ => w⁻¹) ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] h) z := by
  funext z
  rw [convolution_eq_swap]
  rfl
theorem k28 {h : ℂ → E} {n : ℕ∞}
    (hh : Qk ℝ n h) (hs : Jh h) :
    Qk ℝ n (av2 h) := by
  rw [k3a]
  exact (hs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ)
    fdJ hh).const_smul _
theorem om8 {h : ℂ → E}
    (hh : Qk ℝ 1 h) (hs : Jh h) (z v : ℂ) :
    fderiv ℝ (av2 h) z v =
      av2 (fun w => fderiv ℝ h w v) z := by
  rw [k3a]
  have hd := (hs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ)
    fdJ hh z).const_smul (Real.pi : ℂ)⁻¹
  change Ja (fun x : ℂ => (Real.pi : ℂ)⁻¹ •
    ((fun w : ℂ => w⁻¹) ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] h) x) _ z at hd
  rw [hd.fderiv, smul_apply, convolution_precompR_apply
    (ContinuousLinearMap.lsmul ℝ ℂ) fdJ (hs.fderiv ℝ)
      (hh.continuous_fderiv one_ne_zero)]
  rw [k3a]
end PoincareMT.amO
end
end
section
noncomputable section
open Set Complex Metric
open scoped Topology
namespace PoincareMT.amO
def bxY (δ : ℝ) (z : ℂ) : ℂ :=
  star z / ((max (‖z‖ ^ 2) (δ ^ 2) : ℝ) : ℂ)
theorem omT {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖bxY δ z‖ = ‖z‖ / max (‖z‖ ^ 2) (δ ^ 2) := by
  have hm : 0 < max (‖z‖ ^ 2) (δ ^ 2) := (sq_pos_of_pos hδ).trans_le (le_max_right _ _)
  simp only [bxY, norm_div, norm_star, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hm]
theorem gsV {δ : ℝ} (hδ : 0 < δ) :
    Qj (bxY δ) := by
  apply continuous_star.div
    (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).max continuous_const))
  intro z
  apply Complex.ofReal_ne_zero.mpr
  exact ne_of_gt ((sq_pos_of_pos hδ).trans_le (le_max_right _ _))
theorem h4X {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖bxY δ z‖ ≤ δ⁻¹ := by
  rw [omT hδ]
  have hm : 0 < max (‖z‖ ^ 2) (δ ^ 2) := (sq_pos_of_pos hδ).trans_le (le_max_right _ _)
  apply (div_le_iff₀ hm).mpr
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hδ).mpr
  rcases le_total ‖z‖ δ with h | h
  · exact (mul_le_mul_of_nonneg_right h hδ.le).trans (by
      nlinarith [le_max_right (‖z‖ ^ 2) (δ ^ 2)])
  · exact (mul_le_mul_of_nonneg_left h (norm_nonneg z)).trans (by
      nlinarith [le_max_left (‖z‖ ^ 2) (δ ^ 2)])
theorem tUQ {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖bxY δ z‖ ≤ ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, bxY]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [omT hδ]
  calc
    _ ≤ ‖z‖ / ‖z‖ ^ 2 := div_le_div_of_nonneg_left (norm_nonneg z)
      (sq_pos_of_pos hr) (le_max_left _ _)
    _ = ‖z‖⁻¹ := by field_simp
theorem omU {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : δ ≤ ‖z‖) : bxY δ z = z⁻¹ := by
  have hsq : δ ^ 2 ≤ ‖z‖ ^ 2 := (sq_le_sq₀ hδ.le (norm_nonneg z)).mpr hz
  rw [bxY, max_eq_left hsq, Complex.inv_def z,
    Complex.normSq_eq_norm_sq, Complex.ofReal_inv]
  rfl
theorem omQ {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖z⁻¹ - bxY δ z‖ ≤
      (ball (0 : ℂ) δ).indicator (fun w => 2 * ‖w‖⁻¹) z := by
  by_cases hz : z ∈ ball (0 : ℂ) δ
  · rw [indicator_of_mem hz]
    calc
      _ ≤ ‖z⁻¹‖ + ‖bxY δ z‖ := norm_sub_le _ _
      _ ≤ ‖z‖⁻¹ + ‖z‖⁻¹ := add_le_add (le_of_eq (norm_inv _))
        (tUQ hδ z)
      _ = _ := by ring
  · have hr : δ ≤ ‖z‖ := le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))
    rw [omU hδ hr, sub_self, norm_zero, indicator_of_notMem hz]
end PoincareMT.amO
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.aKP
variable {E P : Type*} [Qa E] [Qf ℝ E]
  [Qa P] [Qf ℝ P]
def h6x (A : ((E × P) × E) →L[ℝ] E) :
    ((E × P) × E) →L[ℝ] E × (P × E) :=
  A.prod (((ContinuousLinearMap.snd ℝ E P).comp
    (ContinuousLinearMap.fst ℝ (E × P) E)).prod (ContinuousLinearMap.snd ℝ (E × P) E))
theorem t9y (A : ((E × P) × E) →L[ℝ] E)
    (hA : Function.Bijective (fun u : E => A ((u, 0), 0))) :
    Function.Bijective (h6x A) := by
  have hsplit (u : E) (v : P) (z : E) :
      A ((u, v), z) = A ((u, 0), 0) + A ((0, v), z) := by
    rw [← map_add]
    congr 1
    simp
  constructor
  · rintro ⟨⟨u, v⟩, z⟩ ⟨⟨u', v'⟩, z'⟩ h
    have hv : v = v' := congrArg (fun w : E × (P × E) => w.2.1) h
    have hz : z = z' := congrArg (fun w : E × (P × E) => w.2.2) h
    subst v'
    subst z'
    have fO : A ((u, v), z) = A ((u', v), z) := congrArg Prod.fst h
    rw [hsplit u v z, hsplit u' v z] at fO
    have hu : u = u' := hA.1 (add_right_cancel fO)
    subst u'
    rfl
  · rintro ⟨q, v, z⟩
    obtain ⟨u, hu⟩ := hA.2 (q - A ((0, v), z))
    change A ((u, 0), 0) = q - A ((0, v), z) at hu
    refine ⟨((u, v), z), ?_⟩
    change (A ((u, v), z), v, z) = (q, v, z)
    rw [hsplit, hu, sub_add_cancel]
variable [Qq E] [Qq P]
theorem ost (Q : ((E × P) × E) → E) (w : (E × P) × E)
    (hQ : Qr ℝ 1 Q w)
    (aPN : Function.Bijective (fun u : E => fderiv ℝ Q w ((u, 0), 0))) :
    ∃ e : Qp ((E × P) × E) (E × (P × E)),
      w ∈ e.source ∧
      (∀ v, e v = (Q v, v.1.2, v.2)) ∧
      Qr ℝ 1 (e.symm : (E × (P × E)) → ((E × P) × E)) (e w) := by
  let f : ((E × P) × E) → E × (P × E) := fun v => (Q v, v.1.2, v.2)
  have hf : Qr ℝ 1 f w := hQ.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  have hid := hasFDerivAt_id (𝕜 := ℝ) w
  have htail := hid.fst.snd.prodMk hid.snd
  have z8 := hQ.differentiableAt_one.hasFDerivAt.prodMk htail
  have hD : Ja f (h6x (fderiv ℝ Q w)) w := by
    simpa +instances only [f, h6x, ContinuousLinearMap.comp_id, id_eq] using! z8
  have hbij := t9y (fderiv ℝ Q w) aPN
  let A : ((E × P) × E) ≃L[ℝ] E × (P × E) :=
    ContinuousLinearEquiv.ofBijective (h6x (fderiv ℝ Q w))
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hA : Ja f (A : ((E × P) × E) →L[ℝ] E × (P × E)) w := by
    rw [show (A : ((E × P) × E) →L[ℝ] E × (P × E)) =
      h6x (fderiv ℝ Q w) from ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hD
  refine ⟨hf.toOpenPartialHomeomorph f hA one_ne_zero,
    hf.mem_toOpenPartialHomeomorph_source hA one_ne_zero, fun _ => rfl, ?_⟩
  exact hf.to_localInverse hA one_ne_zero
end PoincareMT.aKP
end
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
universe u
theorem tHU
    {E : Type u} [Qa E] [Qf ℝ E] [Qq E]
    {Omega : Set (ℝ × ℝ)} (aoV : IsOpen Omega) {q R : ℝ × ℝ → E}
    (hq : Qd ℝ 1 q Omega) (hR : Qd ℝ 1 R Omega)
    (htime : ∀ z ∈ Omega, Qc (fun s => q (z.1, s)) (R z) z.2)
    {x t : ℝ} (hxt : (x, t) ∈ Omega) :
    Qc (fun s => deriv (fun y => q (y, s)) x)
      (fderiv ℝ R (x, t) (1, 0)) t := by
  obtain ⟨eps, oQ, hball⟩ := Metric.mem_nhds_iff.mp (aoV.mem_nhds hxt)
  let l := x - eps / 2
  let r := x + eps / 2
  let alpha := t - eps / 2
  let beta := t + eps / 2
  have hxl : l < x := by dsimp [l]; linarith
  have hxr : x < r := by dsimp [r]; linarith
  have hat : alpha < t := by dsimp [alpha]; linarith
  have htb : t < beta := by dsimp [beta]; linarith
  have hab : alpha ≤ beta := hat.le.trans htb.le
  have hx : x ∈ Icc l r := ⟨hxl.le, hxr.le⟩
  have afm : Icc l r ×ˢ Icc alpha beta ⊆ Omega := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff,
      abs_lt, abs_lt]
    dsimp [l, r, alpha, beta] at hz
    constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  let Rx : ℝ × ℝ → E := fun z => fderiv ℝ R z (1, 0)
  have hRx : Qh Rx Omega :=
    ((hR.fderiv_of_isOpen aoV (m := 0) (by norm_num)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousOn
  have hqd (y s : ℝ) (hy : y ∈ Icc l r) (hs : s ∈ Icc alpha beta) :
      Qv ℝ (fun z => q (z, s)) y :=
    ((hq.contDiffAt (aoV.mem_nhds (afm ⟨hy, hs⟩))).differentiableAt
      (by norm_num)).comp y (differentiableAt_id.prodMk (differentiableAt_const s))
  have hRd (y s : ℝ) (hy : y ∈ Icc l r) (hs : s ∈ Icc alpha beta) :
      Qc (fun z => R (z, s)) (Rx (y, s)) y :=
    ((hR.contDiffAt (aoV.mem_nhds (afm ⟨hy, hs⟩))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_id y).prodMk (hasDerivAt_const y s))
  have hZG (y : ℝ) (hy : y ∈ Icc l r) :
      Qh (fun s => R (y, s)) (Icc alpha beta) :=
    hR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => afm ⟨hy, hs⟩)
  have oi0 (y : ℝ) (hy : y ∈ Icc l r) :
      Qh (fun s => Rx (y, s)) (Icc alpha beta) :=
    hRx.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => afm ⟨hy, hs⟩)
  have k0i (y s : ℝ) (hy : y ∈ Icc l r) (hs : s ∈ Icc alpha beta) :
      Qm (fun v => R (y, v)) volume alpha s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1
      ((hZG y hy).mono (Icc_subset_Icc_right hs.2))
  have oi1 (y s : ℝ) (hy : y ∈ Icc l r) (hs : s ∈ Icc alpha beta) :
      Qm (fun v => Rx (y, v)) volume alpha s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1
      ((oi0 y hy).mono (Icc_subset_Icc_right hs.2))
  have hprim (y s : ℝ) (hy : y ∈ Icc l r) (hs : s ∈ Icc alpha beta) :
      q (y, s) = q (y, alpha) + ∫ v in alpha..s, R (y, v) := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hq.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => afm ⟨hy, hv.1, hv.2.trans hs.2⟩))
      (fun v hv => htime (y, v) (afm ⟨hy, hv.1.le, hv.2.le.trans hs.2⟩))
      (k0i y s hy hs)
    rw [heq]
    dsimp only [Function.comp_def, id_eq]
    abel
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hRx.mono afm)
  have hprime (s : ℝ) (hs : s ∈ Icc alpha beta) :
      deriv (fun y => q (y, s)) x = deriv (fun y => q (y, alpha)) x +
        ∫ v in alpha..s, Rx (x, v) := by
    have b9S := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y v => R (y, v)) (F' := fun y v => Rx (y, v))
      (x₀ := x) (s := Ioo l r) (bound := fun _ => C) (a := alpha) (b := s)
      (Ioo_mem_nhds hxl hxr)
      (by
        filter_upwards [Ioo_mem_nhds hxl hxr] with y hy
        exact (k0i y s (Ioo_subset_Icc_self hy) hs).def'.aestronglyMeasurable)
      (k0i x s hx hs) (oi1 x s hx hs).def'.aestronglyMeasurable
      (Eventually.of_forall fun v hv y hy => by
        rw [uIoc_of_le hs.1] at hv
        exact hC (y, v) ⟨Ioo_subset_Icc_self hy, hv.1.le, hv.2.trans hs.2⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun v hv y hy => by
        rw [uIoc_of_le hs.1] at hv
        exact hRd y v (Ioo_subset_Icc_self hy) ⟨hv.1.le, hv.2.trans hs.2⟩)
    have heq : (fun y => q (y, s)) =ᶠ[𝓝 x]
        (fun y => q (y, alpha) + ∫ v in alpha..s, R (y, v)) := by
      filter_upwards [Ioo_mem_nhds hxl hxr] with y hy
      exact hprim y s (Ioo_subset_Icc_self hy) hs
    exact (((hqd x alpha hx ⟨le_rfl, hab⟩).hasDerivAt.add b9S.2).congr_of_eventuallyEq
      heq).deriv
  exact jpq hab (oi1 x beta hx ⟨hab, le_rfl⟩)
    (oi0 x hx) EventuallyEq.rfl hprime ⟨hat, htb⟩
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.u9
variable {E F M : Type*}
  [Qa E] [Qt ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qt ℝ F] [Qq F]
  [Qb M] [Qi E M] [Qo (𝓘(ℝ, E)) ∞ M]
  [CompactSpace M] [Nonempty M]
theorem czj [T2Space M] (e : M → F)
    (he : Topology.IsClosedEmbedding e)
    (hs : Qs (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ e)
    (hi : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) e p)) :
    ∃ U : Set F, ∃ ρ : F → M,
      IsOpen U ∧ range e ⊆ U ∧ Ql (𝓘(ℝ, F)) (𝓘(ℝ, E)) ∞ ρ U ∧
      (∀ p, ρ (e p) = p) ∧
      (∀ z p, ‖z - e (ρ z)‖ ≤ ‖z - e p‖) ∧
      ∀ z ∈ U, ∀ q, (∀ p, ‖z - e q‖ ≤ ‖z - e p‖) → q = ρ z := by
  classical
  have hmin : ∀ z : F, ∃ q : M, ∀ p : M, ‖z - e q‖ ≤ ‖z - e p‖ := by
    intro z
    obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set M).Nonempty)
      ((continuous_const.sub he.continuous).norm.continuousOn (s := univ))
    exact ⟨q, fun p => hq (mem_univ p)⟩
  choose ρ hρ using hmin
  have hρe (p : M) : ρ (e p) = p := by
    apply he.injective
    have hzero : ‖e p - e (ρ (e p))‖ = 0 :=
      le_antisymm (by simpa only [sub_self, norm_zero] using hρ (e p) p) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  have hlocal : ∀ p : M, ∃ W : Set F, IsOpen W ∧ e p ∈ W ∧
      Ql (𝓘(ℝ, F)) (𝓘(ℝ, E)) ∞ ρ W ∧
      ∀ z ∈ W, ∀ q, (∀ r, ‖z - e q‖ ≤ ‖z - e r‖) → q = ρ z := by
    intro p
    let c := chartAt E p
    let f : E → F := e ∘ c.symm
    have hp : p ∈ c.source := mem_chart_source E p
    have hcp : c p ∈ c.target := c.map_source hp
    have hf : Qd ℝ ∞ f c.target :=
      (hs.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := p))).contDiffOn
    have hc : c.MDifferentiable (𝓘(ℝ, E)) (𝓘(ℝ, E)) := mdifferentiable_chart p
    have hderiv (u : E) (hu : u ∈ c.target) :
        fderiv ℝ f u = (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) e (c.symm u)).comp
          (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) c.symm u) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp u (hs.mdifferentiable (by simp)).mdifferentiableAt
        (hc.symm.mdifferentiableAt hu)
    have hfi : Function.Injective (fderiv ℝ f (c p)) := by
      rw [hderiv _ hcp]
      exact (hi _).comp (hc.symm.mfderiv_injective hcp)
    obtain ⟨W, V, g, hW, tLN, hV, tLO, hVs, _, hgV, hgs, _, huniq⟩ :=
      tLx c.open_target hcp hf hfi
    have hfc : f (c p) = e p := congrArg e (c.left_inv hp)
    have k0k : e p ∈ W := hfc ▸ tLN
    let O := c.source ∩ c ⁻¹' V
    have hO : IsOpen O := c.isOpen_inter_preimage hV
    have hpO : p ∈ O := ⟨hp, tLO⟩
    obtain ⟨B, hB, hBO⟩ := he.isEmbedding.isInducing.isOpen_iff.mp hO
    have tLP : e p ∈ B := by
      change p ∈ e ⁻¹' B
      rw [hBO]
      exact hpO
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds tLP)
    let Wp := W ∩ Metric.ball (e p) (η / 3)
    have hWp : IsOpen Wp := hW.inter Metric.isOpen_ball
    have tLQ : e p ∈ Wp := ⟨k0k, Metric.mem_ball_self (by positivity)⟩
    have oA (z : F) (hz : z ∈ Wp) (q : M)
        (hq : ∀ r, ‖z - e q‖ ≤ ‖z - e r‖) : q = c.symm (g z) := by
      have e9B : e q ∈ B := by
        apply hball
        apply Metric.mem_ball.mpr
        have cy5 : ‖z - e p‖ < η / 3 := by
          simpa only [dist_eq_norm] using Metric.mem_ball.mp hz.2
        calc
          dist (e q) (e p) ≤ dist (e q) z + dist z (e p) := dist_triangle _ _ _
          _ = ‖z - e q‖ + ‖z - e p‖ := by rw [dist_comm (e q) z, dist_eq_norm, dist_eq_norm]
          _ ≤ 2 * ‖z - e p‖ := by linarith [hq p]
          _ < η := by linarith
      have hqO : q ∈ O := by
        rw [← hBO]
        exact e9B
      have hqV : c q ∈ V := hqO.2
      have cfz : c q ∈ c.target := hVs hqV
      have hfq : f (c q) = e q := congrArg e (c.left_inv hqO.1)
      have tLR : IsLocalMin (fun u : E => ‖z - f u‖ ^ 2) (c q) := by
        apply Filter.Eventually.of_forall
        intro u
        change ‖z - f (c q)‖ ^ 2 ≤ ‖z - f u‖ ^ 2
        rw [hfq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hq (c.symm u)) 2
      have hfd : Ja f (fderiv ℝ f (c q)) (c q) :=
        ((hf.contDiffAt (c.open_target.mem_nhds cfz)).differentiableAt
          (by simp)).hasFDerivAt
      have hzero := tLR.hasFDerivAt_eq_zero (hfd.const_sub z).norm_sq
      have aFj : (fderiv ℝ f (c q)).adjoint (z - f (c q)) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        rw [ContinuousLinearMap.adjoint_inner_left]
        have hv := DFunLike.congr_fun hzero
          ((fderiv ℝ f (c q)).adjoint (z - f (c q)))
        simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply, neg_apply,
          innerSL_apply_apply, inner_neg_right, zero_apply] at hv
        linarith
      have jU := huniq z hz.1 (c q) hqV aFj
      rw [← jU, c.left_inv hqO.1]
    have oi3 (z : F) (hz : z ∈ Wp) : ρ z = c.symm (g z) :=
      oA z hz (ρ z) (hρ z)
    have hsmooth : Ql (𝓘(ℝ, F)) (𝓘(ℝ, E)) ∞ (c.symm ∘ g) Wp :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := p)).comp
        (hgs.mono inter_subset_left).contMDiffOn (fun z hz => hVs (hgV hz.1))
    refine ⟨Wp, hWp, tLQ, hsmooth.congr oi3, ?_⟩
    intro z hz q hq
    exact (oA z hz q hq).trans (oi3 z hz).symm
  choose W hW k0k hsW huW using hlocal
  let U := ⋃ p, W p
  have hU : IsOpen U := isOpen_iUnion hW
  refine ⟨U, ρ, hU, ?_, ?_, hρe, hρ, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact mem_iUnion.mpr ⟨p, k0k p⟩
  · intro z hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp hz
    exact ((hsW p).contMDiffAt ((hW p).mem_nhds hp)).contMDiffWithinAt
  · intro z hz q hq
    obtain ⟨p, hp⟩ := mem_iUnion.mp hz
    exact huW p z hp q hq
end PoincareMT.u9
end
section
open Set
namespace Poincare.acI
theorem tLS
    {A : Type*} [Qb A] [CompactSpace A]
    {F V : A → ℝ → ℝ} {K a b : ℝ} (hab : a < b)
    (hF : Qh (Function.uncurry F) (univ ×ˢ Icc a b))
    (hderiv : ∀ q t, t ∈ Ioo a b → Qc (F q) (V q t) t)
    (hmax : ∀ q t, t ∈ Ioo a b → 0 < F q t →
      (∀ p, F p t ≤ F q t) → V q t ≤ K * F q t)
    (oC : ∀ q, F q a ≤ 0) :
    ∀ q t, t ∈ Icc a b → F q t ≤ 0 := by
  have aeP : ∀ q t, t ∈ Ico a b → F q t ≤ 0 := by
    intro q t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
    have h := dyL
      (hF.mono (Set.prod_mono Subset.rfl hsub))
      (fun p s hs => (hderiv p s ⟨hs.1, hs.2.trans_lt ht.2⟩).hasDerivWithinAt)
      (fun p s hs => hmax p s ⟨hs.1, hs.2.trans_lt ht.2⟩) oC
    exact h q t ⟨ht.1, le_rfl⟩
  intro q t ht
  have hq : Qh (F q) (Icc a b) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨mem_univ q, hs⟩)
  have hclosure : t ∈ closure (Ico a b) := by
    rw [closure_Ico hab.ne]
    exact ht
  exact ContinuousWithinAt.closure_le hclosure
    ((hq t ht).mono Ico_subset_Icc_self) continuousWithinAt_const (aeP q)
end Poincare.acI
end
section
open Set MeasureTheory
open scoped Topology ContDiff
universe u
namespace PoincareMT.u9
theorem tHj
    {Z : Type u} [Qb Z] {L0 : ℝ} [Fact (0 < L0)]
    (V V1 : Z → C(Qg L0, ℝ))
    (hV : Qj V) (hV1 : Qj V1)
    (hder : ∀ (z : Z) (x : ℝ),
      Qc (fun y : ℝ => V z (y : Qg L0))
        (V1 z (x : Qg L0)) x)
    (hpos : ∀ (z : Z) (x : ℝ), 0 < V z (x : Qg L0)) :
    let v := fun (z : Z) (x : ℝ) => V z (x : Qg L0)
    let v1 := fun (z : Z) (x : ℝ) => V1 z (x : Qg L0)
    let m := fun z => (∫ x in (0 : ℝ)..L0, v z x) / L0
    (∀ z, 0 < m z) ∧ Qj m ∧
      ∃ phi : Z → (ℝ ≃o ℝ),
        (∀ z,
          (∀ x, phi z x = (m z)⁻¹ * ∫ y in (0 : ℝ)..x, v z y) ∧
          Qk ℝ 2 (phi z : ℝ → ℝ) ∧
          Qk ℝ 2 ((phi z).symm : ℝ → ℝ) ∧
          phi z 0 = 0 ∧
          (∀ x, phi z (x + L0) = phi z x + L0) ∧
          (∀ x, (phi z).symm (x + L0) = (phi z).symm x + L0) ∧
          (∀ x, Qc (phi z) (v z x / m z) x) ∧
          (∀ x, Qc (deriv (phi z : ℝ → ℝ)) (v1 z x / m z) x) ∧
          (∀ x, Qc (phi z).symm (m z / v z ((phi z).symm x)) x) ∧
          (∀ x, Qc (deriv ((phi z).symm : ℝ → ℝ))
            (-(m z ^ 2 * v1 z ((phi z).symm x)) /
              v z ((phi z).symm x) ^ 3) x) ∧
          ∀ x, 0 < deriv (phi z : ℝ → ℝ) x ∧
            0 < deriv ((phi z).symm : ℝ → ℝ) x) ∧
        Qj (fun p : Z × ℝ => phi p.1 p.2) ∧
        Qj (fun p : Z × ℝ => deriv (phi p.1 : ℝ → ℝ) p.2) ∧
        Qj (fun p : Z × ℝ => deriv (deriv (phi p.1 : ℝ → ℝ)) p.2) ∧
        Qj (fun p : Z × ℝ => (phi p.1).symm p.2) ∧
        Qj (fun p : Z × ℝ => deriv ((phi p.1).symm : ℝ → ℝ) p.2) ∧
        Qj (fun p : Z × ℝ =>
          deriv (deriv ((phi p.1).symm : ℝ → ℝ)) p.2) := by
  classical
  dsimp only
  let v := fun (z : Z) (x : ℝ) => V z (x : Qg L0)
  let v1 := fun (z : Z) (x : ℝ) => V1 z (x : Qg L0)
  let m := fun z => (∫ x in (0 : ℝ)..L0, v z x) / L0
  have hL : 0 < L0 := Fact.out
  have hvc : Qj (Function.uncurry v) :=
    continuous_eval.comp ((hV.comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L0).comp continuous_snd))
  have grH : Qj (Function.uncurry v1) :=
    continuous_eval.comp ((hV1.comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L0).comp continuous_snd))
  have hv (z : Z) : Qk ℝ 1 (v z) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hder z x).differentiableAt, ?_⟩
    have heq : deriv (v z) = v1 z := funext fun x => (hder z x).deriv
    rw [heq]
    exact grH.comp (continuous_const.prodMk continuous_id)
  have p8 (z : Z) : Function.Periodic (v z) L0 := by
    intro x
    simp only [v, AddCircle.coe_add_period]
  have k0g (z : Z) :=
    kZd hL (hv z) (p8 z) (hpos z)
  have a2D (z : Z) : 0 < m z := div_pos (k0g z).1 hL
  choose H oA tLD tLE hzero hshift dy8 hd hid using
    fun z => (k0g z).2
  have hmono (z : Z) : StrictMono (H z) :=
    strictMono_of_hasDerivAt_pos (fun x => (hd z x).1)
      (fun x => mul_pos (div_pos hL (k0g z).1) (hpos z x))
  let phi : Z → (ℝ ≃o ℝ) := fun z =>
    StrictMono.orderIsoOfSurjective (H z) (hmono z) (H z).surjective
  have jw (z : Z) : (phi z : ℝ → ℝ) = H z := rfl
  have aad (z : Z) : ((phi z).symm : ℝ → ℝ) = (H z).symm := by
    funext x
    apply (H z).injective
    rw [(H z).apply_symm_apply]
    exact (phi z).apply_symm_apply x
  have zF (z : Z) (x : ℝ) :
      phi z x = (m z)⁻¹ * ∫ y in (0 : ℝ)..x, v z y := by
    rw [show phi z x = H z x from rfl, oA]
    simp only [m, inv_div]
  have hd' (z : Z) (x : ℝ) : Qc (phi z) (v z x / m z) x := by
    rw [jw]
    convert (hd z x).1 using 1
    dsimp only [m]
    field_simp
  have hid' (z : Z) (x : ℝ) :
      Qc (phi z).symm (m z / v z ((phi z).symm x)) x := by
    rw [aad]
    convert (hid z x).1 using 1
    dsimp only [m]
    field_simp
  have hderiv (z : Z) : deriv (phi z : ℝ → ℝ) = fun x => v z x / m z :=
    funext fun x => (hd' z x).deriv
  have k0h (z : Z) : deriv ((phi z).symm : ℝ → ℝ) =
      fun x => m z / v z ((phi z).symm x) := funext fun x => (hid' z x).deriv
  have hdd (z : Z) (x : ℝ) :
      Qc (deriv (phi z : ℝ → ℝ)) (v1 z x / m z) x := by
    rw [hderiv]
    exact (hder z x).div_const (m z)
  have h1o (z : Z) (x : ℝ) : Qc (deriv ((phi z).symm : ℝ → ℝ))
      (-(m z ^ 2 * v1 z ((phi z).symm x)) / v z ((phi z).symm x) ^ 3) x := by
    rw [k0h]
    have hc := (hder z ((phi z).symm x)).comp x (hid' z x)
    convert (hasDerivAt_const x (m z)).div hc (hpos z _).ne' using 1 <;>
      first | rfl | (simp only [Function.comp_apply]; field_simp; ring)
  have anz : Qj (fun p : Z × ℝ => ∫ y in (0 : ℝ)..p.2, v p.1 y) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hvc
  have hmc : Qj m :=
    (anz.comp (continuous_id.prodMk continuous_const)).div_const L0
  have h1w : Qj (fun p : Z × ℝ => m p.1) := hmc.comp continuous_fst
  have bKZ : Qj (fun p : Z × ℝ => phi p.1 p.2) := by
    have tLF : Qj (fun p : Z × ℝ => (m p.1)⁻¹) :=
      h1w.inv₀ (fun p => (a2D p.1).ne')
    have hc : Qj (fun p : Z × ℝ =>
        (m p.1)⁻¹ * ∫ y in (0 : ℝ)..p.2, v p.1 y) := tLF.mul anz
    exact hc.congr (fun p => (zF p.1 p.2).symm)
  have nT (x : ℝ) : Qj (fun z : Z => phi z x) :=
    bKZ.comp (f := fun z : Z => (z, x)) (continuous_id.prodMk continuous_const)
  have cOZ := oiW (Z := Z) phi nT
  have hdc : Qj (fun p : Z × ℝ => deriv (phi p.1 : ℝ → ℝ) p.2) := by
    have hc : Qj (fun p : Z × ℝ => v p.1 p.2 / m p.1) :=
      hvc.div h1w (fun p => (a2D p.1).ne')
    exact hc.congr (fun p => (hd' p.1 p.2).deriv.symm)
  have tLG : Qj
      (fun p : Z × ℝ => deriv (deriv (phi p.1 : ℝ → ℝ)) p.2) := by
    have hc : Qj (fun p : Z × ℝ => v1 p.1 p.2 / m p.1) :=
      grH.div h1w (fun p => (a2D p.1).ne')
    exact hc.congr (fun p => (hdd p.1 p.2).deriv.symm)
  have h1y : Qj (fun p : Z × ℝ => v p.1 ((phi p.1).symm p.2)) :=
    hvc.comp (continuous_fst.prodMk cOZ)
  have tLH : Qj (fun p : Z × ℝ => v1 p.1 ((phi p.1).symm p.2)) :=
    grH.comp (continuous_fst.prodMk cOZ)
  have tLI : Qj
      (fun p : Z × ℝ => deriv ((phi p.1).symm : ℝ → ℝ) p.2) := by
    have hc : Qj (fun p : Z × ℝ => m p.1 / v p.1 ((phi p.1).symm p.2)) :=
      h1w.div h1y (fun p => (hpos p.1 _).ne')
    exact hc.congr (fun p => (hid' p.1 p.2).deriv.symm)
  have tLJ : Qj
      (fun p : Z × ℝ => deriv (deriv ((phi p.1).symm : ℝ → ℝ)) p.2) := by
    have hc : Qj (fun p : Z × ℝ =>
        -(m p.1 ^ 2 * v1 p.1 ((phi p.1).symm p.2)) /
          v p.1 ((phi p.1).symm p.2) ^ 3) :=
      ((h1w.pow 2).mul tLH).neg.div
        (h1y.pow 3) (fun p => pow_ne_zero 3 (hpos p.1 _).ne')
    exact hc.congr (fun p => (h1o p.1 p.2).deriv.symm)
  refine ⟨a2D, hmc, phi, ?_, bKZ, hdc, tLG, cOZ, tLI, tLJ⟩
  intro z
  refine ⟨zF z, ?_, ?_, ?_, ?_, ?_, hd' z, hdd z, hid' z, h1o z, ?_⟩
  · rw [jw]
    exact tLD z
  · rw [aad]
    exact tLE z
  · exact hzero z
  · exact hshift z
  · simpa only [aad] using dy8 z
  · intro x
    exact ⟨(hd' z x).deriv.symm ▸ div_pos (hpos z x) (a2D z),
      (hid' z x).deriv.symm ▸ div_pos (a2D z) (hpos z _)⟩
end PoincareMT.u9
end
section
open Set MeasureTheory
open scoped Topology intervalIntegral
universe u v
theorem tJS
    {Z : Type u} [Qb Z]
    {E : Type v} [Qa E] [Qf ℝ E] [Qq E]
    {S D : Set Z} {q v : ℝ × Z → E}
    (hDS : D ⊆ S) (hSD : S ⊆ closure D)
    (hq : Qh q (univ ×ˢ S)) (hv : Qh v (univ ×ˢ S))
    (hd : ∀ z ∈ D, ∀ x : ℝ, Qc (fun y => q (y, z)) (v (x, z)) x) :
    ∀ z ∈ S, ∀ x : ℝ, Qc (fun y => q (y, z)) (v (x, z)) x := by
  have gr8 (z : Z) (hz : z ∈ S) : Qj (fun x : ℝ => v (x, z)) :=
    hv.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, hz⟩)
  have d5l (y : ℝ) : Qh (fun z => q (y, z)) S :=
    hq.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨mem_univ _, hz⟩)
  have anz (y : ℝ) : EqOn (fun z => ∫ r in (0 : ℝ)..y, v (r, z))
      (fun z => q (y, z) - q (0, z)) S := by
    have hD : EqOn (fun z => ∫ r in (0 : ℝ)..y, v (r, z))
        (fun z => q (y, z) - q (0, z)) D := by
      intro z hz
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd z hz r)
        ((gr8 z (hDS hz)).intervalIntegrable 0 y)
    exact hD.of_subset_closure (hv.epT 0 y)
      ((d5l y).sub (d5l 0)) hDS hSD
  intro z hz x
  have heq : (fun y => q (y, z)) =
      fun y => q (0, z) + ∫ r in (0 : ℝ)..y, v (r, z) := by
    funext y
    have hi : (∫ r in (0 : ℝ)..y, v (r, z)) = q (y, z) - q (0, z) :=
      anz y hz
    rw [hi]
    abel
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right
    ((gr8 z hz).intervalIntegrable 0 x)
    ((gr8 z hz).stronglyMeasurableAtFilter _ _)
    (gr8 z hz).continuousAt).const_add (q (0, z))
end
section
open Filter Set
open scoped ContDiff Manifold Topology
theorem tK3
    {E : Type*} [Qa E] [Qf ℝ E]
    {H : Type*} [Qb H] (I : Qy ℝ E H)
    {M : Type*} [Qb M] [Qi H M] [Qo I ∞ M]
    {f g : ℝ → M} {phi : ℝ → ℝ} {c x : ℝ}
    (hf : Qn 𝓘(ℝ, ℝ) I ∞ f c)
    (hg : Qn 𝓘(ℝ, ℝ) I ∞ g c) (hfg : f c = g c)
    (jw : Qr ℝ ∞ phi x) (fc6 : phi x = c)
    (hflat : ∀ i : ℕ, 0 < i → iteratedDeriv i phi x = 0) :
    Qn 𝓘(ℝ, ℝ) I ∞ ((Iic x).piecewise (f ∘ phi) (g ∘ phi)) x := by
  let h : ℝ → M := (Iic x).piecewise (f ∘ phi) (g ∘ phi)
  let e := extChartAt I (f c)
  have hf0 : Qn 𝓘(ℝ, ℝ) I ∞ f (phi x) := by
    simpa only [fc6] using hf
  have hg0 : Qn 𝓘(ℝ, ℝ) I ∞ g (phi x) := by
    simpa only [fc6] using hg
  have hvalue : h x = f c := by simp [h, fc6]
  have hcont : ContinuousAt h x := by
    change Tendsto h (𝓝 x) (𝓝 (h x))
    rw [hvalue]
    have hft : Tendsto (f ∘ phi) (𝓝 x) (𝓝 (f c)) := by
      simpa only [ContinuousAt, Function.comp_apply, fc6] using
        hf0.continuousAt.comp jw.continuousAt
    have hgt : Tendsto (g ∘ phi) (𝓝 x) (𝓝 (f c)) := by
      simpa only [ContinuousAt, Function.comp_apply, fc6, hfg] using
        hg0.continuousAt.comp jw.continuousAt
    exact hft.if' hgt
  have hgc : g c ∈ (chartAt H (f c)).source := by
    rw [← hfg]
    exact mem_chart_source H (f c)
  have hfe : Qr ℝ ∞ (e ∘ f) c :=
    ((contMDiffAt_iff_target_of_mem_source (mem_chart_source H (f c))).mp hf).2.contDiffAt
  have hge : Qr ℝ ∞ (e ∘ g) c :=
    ((contMDiffAt_iff_target_of_mem_source hgc).mp hg).2.contDiffAt
  have oiK : ContDiffAt ℝ ∞ (e ∘ f) (phi x) := by simpa only [fc6] using hfe
  have oiL : ContDiffAt ℝ ∞ (e ∘ g) (phi x) := by simpa only [fc6] using hge
  have qO (i : ℕ) :
      iteratedDeriv i ((e ∘ f) ∘ phi) x = iteratedDeriv i ((e ∘ g) ∘ phi) x := by
    by_cases hi : i = 0
    · subst i
      simp only [iteratedDeriv_zero, Function.comp_apply, fc6, hfg]
    · rw [oiM oiK jw hflat (Nat.pos_of_ne_zero hi),
        oiM oiL jw hflat (Nat.pos_of_ne_zero hi)]
  have heq : e ∘ h = (Iic x).piecewise ((e ∘ f) ∘ phi) ((e ∘ g) ∘ phi) := by
    funext y
    by_cases hy : y ≤ x <;> simp [h, hy, Function.comp_def]
  have jU : Qr ℝ ∞ (e ∘ h) x := by
    rw [heq]
    exact tK4
      (oiK.comp x jw) (oiL.comp x jw) qO
  have hsource : h x ∈ (chartAt H (f c)).source := by
    rw [hvalue]
    exact mem_chart_source H (f c)
  exact (contMDiffAt_iff_target_of_mem_source hsource).mpr ⟨hcont, jU.contMDiffAt⟩
end
section
open Set MeasureTheory
open scoped ContDiff
namespace PoincareMT.u9
theorem tJO {L : ℝ}
    (hL : 0 < L) {v : ℝ → ℝ} (hv : Qk ℝ ∞ v)
    (p8 : Function.Periodic v L) (hpos : ∀ x, 0 < v x)
    {δ : ℝ} (hδ : 0 ≤ δ) (aqE : δ ≤ 1 / 2)
    (dlt : ∀ x, |v x - 1| ≤ δ) (jnA : ∀ x, |deriv v x| ≤ δ) :
    let ell := ∫ x in (0 : ℝ)..L, v x
    let m := ell / L
    0 < ell ∧ |m - 1| ≤ δ ∧ ∃ phi : ℝ ≃ₜ ℝ,
      (∀ x, phi x = (L / ell) * ∫ y in (0 : ℝ)..x, v y) ∧
      Qk ℝ ∞ (phi : ℝ → ℝ) ∧ Qk ℝ ∞ (phi.symm : ℝ → ℝ) ∧
      phi 0 = 0 ∧ (∀ x, phi (x + L) = phi x + L) ∧
      (∀ x, phi.symm (x + L) = phi.symm x + L) ∧
      (∀ x, Qc phi (v x / m) x) ∧
      (∀ x, Qc (deriv phi) (deriv v x / m) x) ∧
      (∀ x, Qc phi.symm (m / v (phi.symm x)) x) ∧
      (∀ x, Qc (deriv phi.symm)
        (-(m ^ 2 * deriv v (phi.symm x)) / v (phi.symm x) ^ 3) x) ∧
      (∀ x, 0 < deriv phi x ∧ 0 < deriv phi.symm x) ∧
      (∀ x, |phi x - x| ≤ 4 * L * δ) ∧
      (∀ x, |deriv phi x - 1| ≤ 4 * δ) ∧
      (∀ x, |deriv (deriv phi) x| ≤ 2 * δ) ∧
      (∀ x, |phi.symm x - x| ≤ 4 * L * δ) ∧
      (∀ x, |deriv phi.symm x - 1| ≤ 4 * δ) ∧
      ∀ x, |deriv (deriv phi.symm) x| ≤ 18 * δ := by
  let ell := ∫ x in (0 : ℝ)..L, v x
  let m := ell / L
  obtain ⟨hell, phi, oA, jw, _hpsi, hzero, hshift, dy8, hd, hid⟩ :=
    kZd hL (hv.of_le (by simp)) p8 hpos
  have a2D : 0 < m := div_pos hell hL
  have tMr : |ell - L| ≤ δ * L := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := L) (fun x _ => show ‖v x - 1‖ ≤ δ from dlt x)
    rw [intervalIntegral.integral_sub (hv.continuous.intervalIntegrable 0 L)
      (continuous_const.intervalIntegrable 0 L)] at hi
    simpa [ell, intervalIntegral.integral_const, abs_of_pos hL, Real.norm_eq_abs] using hi
  have dzo : |m - 1| ≤ δ := by
    have heq : m - 1 = (ell - L) / L := by dsimp [m]; field_simp
    rw [heq, abs_div, abs_of_pos hL]
    exact (div_le_iff₀ hL).2 tMr
  have eoF : (1 : ℝ) / 2 ≤ m := by
    have := (abs_le.mp dzo).1
    linarith
  have fbp : m ≤ (3 : ℝ) / 2 := by
    have := (abs_le.mp dzo).2
    linarith
  have d5F (x : ℝ) : (1 : ℝ) / 2 ≤ v x := by
    have := (abs_le.mp (dlt x)).1
    linarith
  have hvm (x : ℝ) : |v x - m| ≤ 2 * δ := by
    calc
      |v x - m| ≤ |v x - 1| + |1 - m| := abs_sub_le _ _ _
      _ ≤ δ + δ := add_le_add (dlt x) (by simpa [abs_sub_comm] using dzo)
      _ = 2 * δ := by ring
  have hd' (x : ℝ) : Qc phi (v x / m) x := by
    convert (hd x).1 using 1
    dsimp [m, ell]
    field_simp
  have hid' (x : ℝ) : Qc phi.symm (m / v (phi.symm x)) x := by
    convert (hid x).1 using 1
    dsimp [m, ell]
    field_simp
  have hderiv : deriv phi = fun x => v x / m := funext fun x => (hd' x).deriv
  have k0h : deriv phi.symm = fun x => m / v (phi.symm x) :=
    funext fun x => (hid' x).deriv
  have hsmooth : Qk ℝ ∞ (phi : ℝ → ℝ) :=
    contDiff_infty_iff_deriv.mpr
      ⟨jw.differentiable (by norm_num), hderiv ▸ hv.div_const m⟩
  have cGy : Qk ℝ ∞ (phi.symm : ℝ → ℝ) :=
    phi.contDiff_symm_deriv (fun x => (div_pos (hpos x) a2D).ne') hd' hsmooth
  have hdd (x : ℝ) : Qc (deriv phi) (deriv v x / m) x := by
    rw [hderiv]
    exact ((hv.differentiable (by simp) x).hasDerivAt).div_const m
  have h1o (x : ℝ) : Qc (deriv phi.symm)
      (-(m ^ 2 * deriv v (phi.symm x)) / v (phi.symm x) ^ 3) x := by
    rw [k0h]
    have hc := ((hv.differentiable (by simp) (phi.symm x)).hasDerivAt).comp x (hid' x)
    convert (hasDerivAt_const x m).div hc (hpos _).ne' using 1 <;>
      first | rfl | (simp only [Function.comp_apply]; field_simp; ring)
  have fO (x : ℝ) : |deriv phi x - 1| ≤ 4 * δ := by
    rw [(hd' x).deriv, div_sub_one a2D.ne', abs_div, abs_of_pos a2D]
    apply (div_le_iff₀ a2D).2
    have h := mul_le_mul_of_nonneg_left eoF (show 0 ≤ 4 * δ by positivity)
    nlinarith [hvm x]
  have kJ (x : ℝ) : |deriv (deriv phi) x| ≤ 2 * δ := by
    rw [(hdd x).deriv, abs_div, abs_of_pos a2D]
    apply (div_le_iff₀ a2D).2
    have h := mul_le_mul_of_nonneg_left eoF (show 0 ≤ 2 * δ by positivity)
    nlinarith [jnA x]
  have tMs (x : ℝ) : |deriv phi.symm x - 1| ≤ 4 * δ := by
    rw [(hid' x).deriv, div_sub_one (hpos _).ne', abs_div, abs_of_pos (hpos _)]
    apply (div_le_iff₀ (hpos _)).2
    have h := mul_le_mul_of_nonneg_left (d5F (phi.symm x))
      (show 0 ≤ 4 * δ by positivity)
    nlinarith [show |m - v (phi.symm x)| ≤ 2 * δ by
      simpa only [abs_sub_comm] using hvm (phi.symm x)]
  have tMt (x : ℝ) : |deriv (deriv phi.symm) x| ≤ 18 * δ := by
    rw [(h1o x).deriv, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg m),
      abs_of_pos (pow_pos (hpos _) 3)]
    apply (div_le_iff₀ (pow_pos (hpos _) 3)).2
    have hm2 : m ^ 2 ≤ (9 : ℝ) / 4 := by nlinarith
    have hv3 : (1 : ℝ) / 8 ≤ v (phi.symm x) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (d5F (phi.symm x)) 3
      norm_num at h ⊢
      exact h
    calc
      m ^ 2 * |deriv v (phi.symm x)| ≤ m ^ 2 * δ :=
        mul_le_mul_of_nonneg_left (jnA _) (sq_nonneg m)
      _ ≤ (9 / 4) * δ := mul_le_mul_of_nonneg_right hm2 hδ
      _ ≤ 18 * δ * v (phi.symm x) ^ 3 := by
        have h := mul_le_mul_of_nonneg_left hv3 (show 0 ≤ 18 * δ by positivity)
        nlinarith
  have anz (x : ℝ) : phi x - x =
      (1 / m) * ∫ y in (0 : ℝ)..x, v y - m := by
    rw [oA, intervalIntegral.integral_sub (hv.continuous.intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x), intervalIntegral.integral_const]
    dsimp [m, ell]
    simp only [sub_zero]
    field_simp
  have tMu (x : ℝ) (hx : x ∈ Icc 0 L) : |phi x - x| ≤ 4 * L * δ := by
    have hi : |∫ y in (0 : ℝ)..x, v y - m| ≤ 2 * δ * x := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := x) (fun y _ => show ‖v y - m‖ ≤ 2 * δ from hvm y)
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] using h
    have hinv : 1 / m ≤ 2 := (div_le_iff₀ a2D).2 (by linarith)
    rw [anz, abs_mul, abs_of_pos (div_pos one_pos a2D)]
    calc
      (1 / m) * |∫ y in (0 : ℝ)..x, v y - m| ≤ (1 / m) * (2 * δ * x) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ (1 / m) * (2 * δ * L) := by gcongr; exact hx.2
      _ ≤ 2 * (2 * δ * L) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = 4 * L * δ := by ring
  have tMv : Function.Periodic (fun x => phi x - x) L := by
    intro x
    change phi (x + L) - (x + L) = phi x - x
    rw [hshift]
    ring
  have ojg (x : ℝ) : |phi x - x| ≤ 4 * L * δ := by
    have heq : phi x - x = phi (toIcoMod hL 0 x) - toIcoMod hL 0 x := by
      calc
        phi x - x = (fun y => phi y - y)
            (toIcoMod hL 0 x + toIcoDiv hL 0 x • L) :=
          congrArg (fun y => phi y - y) (toIcoMod_add_toIcoDiv_zsmul hL 0 x).symm
        _ = _ := tMv.zsmul (toIcoDiv hL 0 x) (toIcoMod hL 0 x)
    rw [heq]
    exact tMu _ ⟨(toIcoMod_mem_Ico' hL x).1, (toIcoMod_mem_Ico' hL x).2.le⟩
  have tMw (x : ℝ) : |phi.symm x - x| ≤ 4 * L * δ := by
    have heq : phi.symm x - x = -(phi (phi.symm x) - phi.symm x) := by
      rw [phi.apply_symm_apply]
      ring
    rw [heq, abs_neg]
    exact ojg _
  exact ⟨hell, dzo, phi, oA, hsmooth, cGy, hzero, hshift, dy8,
    hd', hdd, hid', h1o, fun x => ⟨(hd x).2, (hid x).2⟩, ojg, fO,
    kJ, tMw, tMs, tMt⟩
end PoincareMT.u9
end
section
open AddCircle
open scoped ENNReal
namespace PoincareMT.u9
theorem tJC {L : ℝ} [Fact (0 < L)] (f : C(Qg L, ℂ))
    (hf : Qk ℝ 2 (fun x : ℝ => f (x : Qg L))) :
    Memℓp (fun n : ℤ => ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
      fourierCoeff f n) 2 := by
  have p8 : Function.Periodic (fun x : ℝ => f (x : Qg L)) L := by
    intro x
    dsimp only
    rw [coe_add_period]
  have hc (n : ℤ) :
      fourierCoeffOn (Fact.out : 0 < L) (fun x : ℝ => f (x : Qg L)) n =
        fourierCoeff f n := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral f n 0]
    simp only [fourier_coe_apply, sub_zero, zero_add]
  simpa only [hc] using
    tL8 (Fact.out : 0 < L) hf p8
end PoincareMT.u9
end
section
open Filter
open scoped Topology NNReal
universe u v
namespace PoincareMT.u9
theorem og0
    {E : Type u} [Qa E] [Qf Real E] [Qq E]
    {A : Type v} (l : Filter A) [l.IsCountablyGenerated] [l.NeBot]
    {P : Real} [Fact (0 < P)]
    (f df : A -> C(Qg P, E)) (f0 : C(Qg P, E))
    (hder : forall j (x : Real), Qc
      (fun y : Real => f j (y : Qg P)) (df j (x : Qg P)) x)
    {L : NNReal} (hlip : forall j, LipschitzWith L
      (fun x : Real => df j (x : Qg P)))
    (hlim : Tendsto f l (nhds f0)) :
    Exists fun g : C(Qg P, E) => And (Tendsto df l (nhds g))
      (forall x : Real, Qc (fun y : Real => f0 (y : Qg P))
        (g (x : Qg P)) x) := by
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto l
  obtain ⟨g, _hg, hgf⟩ := jpl
    (f ∘ u) (df ∘ u) f0 (fun j x => hder (u j) x)
      (fun j => hlip (u j)) (hlim.comp hu)
  refine ⟨g, ?_, hgf⟩
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro w hw
  obtain ⟨g', hg', hgf'⟩ := jpl
    (f ∘ w) (df ∘ w) f0 (fun j x => hder (w j) x)
      (fun j => hlip (w j)) (hlim.comp hw)
  have heq : g' = g := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (hgf' x).unique (hgf x)
  simpa only [heq] using hg'
end PoincareMT.u9
end
section
open Set MeasureTheory AddCircle
open scoped ENNReal
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
private noncomputable def fdc (n : ℤ) :
    ℂ →L[ℂ] ℂ →L[ℂ] C(Qg L, ℂ) :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (fourier n))
private theorem jqX (n : ℤ) :
    ‖fdc (L := L) n‖ ≤ (1 : NNReal) := by
  simp [fdc, ContinuousLinearMap.norm_smulRight_apply,
    ContinuousLinearMap.norm_id, fourier_norm]
noncomputable def b9U (w : lp (fun _ : ℤ => ℂ) 2) :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] C(Qg L, ℂ) :=
  lp.dualPairing 2 2 (fdc (L := L)) (jqX (L := L)) w
theorem tMA (w u : lp (fun _ : ℤ => ℂ) 2) :
    ‖b9U (L := L) w u‖ ≤ ‖w‖ * ‖u‖ := by
  have h := (lp.dualPairing 2 2 (fdc (L := L))
    (jqX (L := L))).le_of_opNorm₂_le_of_le
      (lp.norm_dualPairing (p := 2) (q := 2) (fdc (L := L))
        (jqX (L := L)))
      (le_refl ‖w‖) (le_refl ‖u‖)
  simpa only [b9U, NNReal.coe_one, one_mul] using h
theorem dlU (w u : lp (fun _ : ℤ => ℂ) 2) :
    HasSum (fun n : ℤ => (w n * u n) • (fourier n : C(Qg L, ℂ)))
      (b9U w u) := by
  have hm := (lp.memℓp w).holder 1 (lp.memℓp u)
    (fdc (L := L)) (jqX (L := L))
  have hn : Summable (fun n : ℤ => ‖fdc (L := L) n (w n) (u n)‖) := by
    simpa using hm.summable
  simpa only [b9U, lp.dualPairing_apply, fdc,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
    using hn.of_norm.hasSum
theorem oid (w u : lp (fun _ : ℤ => ℂ) 2)
    (f : C(Qg L, ℂ)) (hcoeff : ∀ n, w n * u n = fourierCoeff f n) :
    b9U w u = f := by
  have hm := (lp.memℓp w).holder 1 (lp.memℓp u)
    (fun _ : ℤ => ContinuousLinearMap.mul ℂ ℂ)
    (fun _ => ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have hn : Summable (fun n : ℤ => ‖w n * u n‖) := by simpa using hm.summable
  have hc : Summable (fourierCoeff f) := by simpa only [hcoeff] using hn.of_norm
  apply (dlU w u).unique
  simpa only [hcoeff] using (hasSum_fourier_series_of_summable hc)
omit [Fact (0 < L)] in
theorem csf (hL : 0 < L) :
    Memℓp (fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)) 2 := by
  have d5G : Summable (fun n : ℤ =>
      (L / (2 * Real.pi)) ^ 2 * (1 / (n : ℝ) ^ 2) + if n = 0 then 1 else 0) :=
    ((Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left
      ((L / (2 * Real.pi)) ^ 2)).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  have arJ (n : ℤ) : 1 / (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ≤
      (L / (2 * Real.pi)) ^ 2 * (1 / (n : ℝ) ^ 2) + if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst n
      norm_num
    · rw [if_neg hn, add_zero]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have a5f : 2 * Real.pi * (n : ℝ) / L ≠ 0 := by
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hnR) hL.ne'
      calc
        _ ≤ 1 / (2 * Real.pi * (n : ℝ) / L) ^ 2 := by
          exact one_div_le_one_div_of_le (sq_pos_of_ne_zero a5f) (by linarith)
        _ = _ := by field_simp
  have hs : Summable (fun n : ℤ => 1 / (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) arJ d5G
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  convert hs using 1
  ext n
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
end PoincareMT.u9
end
section
open AddCircle MeasureTheory
namespace PoincareMT.u9
theorem tFZ {L : ℝ} [Fact (0 < L)]
    {E : Type*} [Qa E] [Qf ℂ E] [Qq E]
    (f : Qg L → E) (s : ℝ) (n : ℤ) :
    fourierCoeff (fun x => f (x - (s : Qg L))) n =
      fourier n (-(s : Qg L)) • fourierCoeff f n := by
  unfold fourierCoeff
  rw [← integral_add_right_eq_self
    (fun x : AddCircle L => fourier (-n) x • f (x - (s : AddCircle L)))
      (s : AddCircle L)]
  have hchar (x : Qg L) : fourier (-n) (x + (s : Qg L)) =
      fourier n (-(s : Qg L)) * fourier (-n) x := by
    simp only [fourier_apply, zsmul_add, neg_zsmul, zsmul_neg,
      toCircle_add, Circle.coe_mul]
    exact mul_comm _ _
  simp_rw [add_sub_cancel_right, hchar, mul_smul]
  exact integral_smul _ _
end PoincareMT.u9
end
section
open MeasureTheory
open scoped intervalIntegral
namespace Function.Periodic
theorem oi9 {E : Type*} [Qa E]
    {f : ℝ → E} {P : ℝ} (hper : Function.Periodic f P) (hf : Qj f)
    (hP : 0 < P) {phi : ℝ → ℝ} (jw : Qk ℝ 1 phi)
    (hshift : ∀ x, phi (x + P) = phi x + P)
    {ell : ℝ} (hell : 0 < ell) (hderiv : ∀ x, ell ≤ deriv phi x) :
    (∫ x in (0 : ℝ)..P, ‖f (phi x)‖ ^ 2) ≤
      ell⁻¹ * ∫ x in (0 : ℝ)..P, ‖f x‖ ^ 2 := by
  have hg : Qj (fun x => ‖f x‖ ^ 2) := hf.norm.pow 2
  have hgp : Function.Periodic (fun x => ‖f x‖ ^ 2) P := by
    intro x
    change ‖f (x + P)‖ ^ 2 = ‖f x‖ ^ 2
    rw [hper x]
  have hcomp : Qj (fun x => ‖f (phi x)‖ ^ 2) := hg.comp jw.continuous
  have hsub := hgp.ojl hg jw hshift 0
  simp only [zero_add, smul_eq_mul] at hsub
  have hbound : ell * (∫ x in (0 : ℝ)..P, ‖f (phi x)‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..P, ‖f x‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← hsub]
    exact intervalIntegral.integral_mono_on hP.le
      ((hcomp.const_mul ell).intervalIntegrable 0 P)
      ((jw.continuous_deriv_one.mul hcomp).intervalIntegrable 0 P)
      (fun x _ => mul_le_mul_of_nonneg_right (hderiv x) (sq_nonneg _))
  calc
    _ = ell⁻¹ * (ell * (∫ x in (0 : ℝ)..P, ‖f (phi x)‖ ^ 2)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hell.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hell.le)
end Function.Periodic
end
section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology
variable {E : Type*} [Qa E] [Qf ℝ E]
theorem Function.Periodic.a2J
    {f : ℝ → E} {P : ℝ} (hp : Function.Periodic f P)
    (hf : Differentiable ℝ f) : Function.Periodic (deriv f) P := by
  intro x
  have hd : Qc (fun y => f (y + P)) (deriv f (x + P)) x := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hf (x + P)).hasDerivAt.scomp x ((hasDerivAt_id x).add_const P)
  rw [show (fun y => f (y + P)) = f from funext hp] at hd
  exact hd.unique (hf x).hasDerivAt
theorem ContDiffBump.ojp [Qq E]
    (φ : ContDiffBump (0 : ℝ)) {f g : ℝ → E}
    (hf : Qj f) (hg : Qj g) {C : ℝ}
    (hC : ∀ y, ‖g y‖ ≤ C) (hd : ∀ y, Qc f (g y) y) (x : ℝ) :
    Qc (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f)
      ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x) x := by
  have hi (u : ℝ → E) (hu : Qj u) (z : ℝ) :
      Integrable (fun s : ℝ => φ.normed volume s • u (z - s)) :=
    ((φ.hasCompactSupport_normed.convolutionExists_left
      (lsmul ℝ ℝ) φ.continuous_normed hu.locallyIntegrable) z).integrable
  have hF : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable
      (fun s : ℝ => φ.normed volume s • f (z - s)) volume :=
    Eventually.of_forall (fun z => (hi f hf z).aestronglyMeasurable)
  have hbound : ∀ᵐ s : ℝ, ∀ z ∈ (univ : Set ℝ),
      ‖φ.normed volume s • g (z - s)‖ ≤ φ.normed volume s * C := by
    filter_upwards [] with s z _
    rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed s)]
    exact mul_le_mul_of_nonneg_left (hC (z - s)) (φ.nonneg_normed s)
  have hdiff : ∀ᵐ s : ℝ, ∀ z ∈ (univ : Set ℝ),
      Qc (fun y => φ.normed volume s • f (y - s))
        (φ.normed volume s • g (z - s)) z := by
    filter_upwards [] with s z _
    have hshift : Qc (fun y => f (y - s)) (g (z - s)) z := by
      simpa only [Function.comp_def, one_smul, id_eq] using
        (hd (z - s)).scomp z ((hasDerivAt_id z).sub_const s)
    exact hshift.const_smul (φ.normed volume s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (F := fun z s : ℝ => φ.normed volume s • f (z - s))
    (F' := fun z s : ℝ => φ.normed volume s • g (z - s))
    (bound := fun s : ℝ => φ.normed volume s * C)
    univ_mem hF (hi f hf x) (hi g hg x).aestronglyMeasurable hbound
    (φ.integrable_normed.mul_const C) hdiff).2
namespace PoincareMT.u9
theorem oiB [Qq E]
    {P : ℝ} (hP : 0 < P) {c : ℝ → E}
    (hc : Qk ℝ 2 c) (hp : Function.Periodic c P)
    {eps : ℝ} (oQ : 0 < eps) :
    ∃ r : ℝ → E, Qk ℝ ∞ r ∧ Function.Periodic r P ∧
      ∀ x, ‖r x - c x‖ < eps ∧
        ‖deriv r x - deriv c x‖ < eps ∧
        ‖deriv (deriv r) x - deriv (deriv c) x‖ < eps := by
  let : Fact (0 < P) := ⟨hP⟩
  have hc₁ : Qk ℝ 1 (deriv c) := hc.deriv' (n := 1)
  have hd : Differentiable ℝ c := hc.differentiable (by norm_num)
  have hd₁ : Differentiable ℝ (deriv c) := hc₁.differentiable (by norm_num)
  have hp₁ := hp.a2J hd
  have hp₂ := hp₁.a2J hd₁
  let f₀ : C(Qg P, E) := ⟨hp.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples P)).continuous_iff.mpr
      hc.continuous⟩
  let f₁ : C(Qg P, E) := ⟨hp₁.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples P)).continuous_iff.mpr
      hc₁.continuous⟩
  let f₂ : C(Qg P, E) := ⟨hp₂.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples P)).continuous_iff.mpr
      hc₁.continuous_deriv_one⟩
  have hmod (f : C(Qg P, E)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → ∀ x : ℝ,
        ‖f ((x - s : ℝ) : Qg P) - f (x : Qg P)‖ < eps / 2 := by
    have hnorm : Qj (fun s : ℝ => ‖aAv s f - f‖) :=
      ((epR.comp
        (continuous_id.prodMk continuous_const)).sub continuous_const).norm
    have hzero : ‖aAv 0 f - f‖ < eps / 2 := by
      have aap : aAv 0 f = f := by
        ext x
        change f (x - (0 : Qg P)) = f x
        rw [sub_zero]
      simpa only [aap, sub_self, norm_zero] using half_pos oQ
    obtain ⟨δ, hδ, iJ⟩ := Metric.mem_nhds_iff.mp
      (hnorm.continuousAt.eventually (isOpen_Iio.mem_nhds hzero))
    refine ⟨δ, hδ, fun s hs x => ?_⟩
    have hn : ‖aAv s f - f‖ < eps / 2 :=
      iJ (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)
    have hv := (ContinuousMap.norm_coe_le_norm (aAv s f - f)
      (x : Qg P)).trans_lt hn
    change ‖f ((x : Qg P) - (s : Qg P)) - f (x : Qg P)‖ < eps / 2 at hv
    simpa only [AddCircle.coe_sub] using hv
  obtain ⟨δ₀, hδ₀, tMX⟩ := hmod f₀
  obtain ⟨δ₁, hδ₁, kTi⟩ := hmod f₁
  obtain ⟨δ₂, hδ₂, kTj⟩ := hmod f₂
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let r : ℝ → E := φ.normed volume ⋆[lsmul ℝ ℝ, volume] c
  have hr : Qk ℝ ∞ r :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      φ.contDiff_normed hc.continuous.locallyIntegrable
  have hr₁ : deriv r = φ.normed volume ⋆[lsmul ℝ ℝ, volume] deriv c := by
    funext x
    exact (φ.ojp hc.continuous hc₁.continuous
      (fun y => ContinuousMap.norm_coe_le_norm f₁ (y : AddCircle P))
      (fun y => (hd y).hasDerivAt) x).deriv
  have hr₂ : deriv (deriv r) =
      φ.normed volume ⋆[lsmul ℝ ℝ, volume] deriv (deriv c) := by
    rw [hr₁]
    funext x
    exact (φ.ojp hc₁.continuous hc₁.continuous_deriv_one
      (fun y => ContinuousMap.norm_coe_le_norm f₂ (y : AddCircle P))
      (fun y => (hd₁ y).hasDerivAt) x).deriv
  have b5d : Function.Periodic r P := by
    intro x
    apply integral_congr_ae
    filter_upwards [] with s
    change φ.normed volume s • c (x + P - s) = φ.normed volume s • c (x - s)
    rw [show x + P - s = (x - s) + P by ring, hp]
  have yJ (u : ℝ → E) (hu : Qj u)
      (huδ : ∀ s : ℝ, |s| < δ → ∀ x : ℝ, ‖u (x - s) - u x‖ < eps / 2)
      (x : ℝ) :
      ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x - u x‖ < eps := by
    apply lt_of_le_of_lt _ (half_lt_self oQ)
    rw [← dist_eq_norm]
    apply φ.dist_normed_convolution_le hu.aestronglyMeasurable
    intro y hy
    have hxy : |x - y| < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq, φ, abs_sub_comm] using hy
    simpa only [sub_sub_cancel, dist_eq_norm] using (huδ (x - y) hxy x).le
  refine ⟨r, hr, b5d, fun x => ⟨?_, ?_, ?_⟩⟩
  · exact yJ c hc.continuous (fun s hs y =>
      tMX s (hs.trans_le (min_le_left _ _)) y) x
  · rw [hr₁]
    exact yJ (deriv c) hc₁.continuous (fun s hs y =>
      kTi s (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))) y) x
  · rw [hr₂]
    exact yJ (deriv (deriv c)) hc₁.continuous_deriv_one (fun s hs y =>
      kTj s (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))) y) x
end PoincareMT.u9
end
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
  {E : Type*} [Qa E] [Qf ℝ E]
theorem ojm (f g : C(Qg L, E))
    (hf : ∀ x : ℝ, Qc (fun y : ℝ => f (y : Qg L))
      (g (x : Qg L)) x) (a : ℝ) :
    Qc (fun s : ℝ => aAv s f) (-(aAv a g)) a := by
  have hpoint (x : Qg L) (s : ℝ) :
      Qc (fun r : ℝ => aAv r f x) (-(aAv s g x)) s := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change Qc (fun r : ℝ => f ((y : Qg L) - (r : Qg L)))
      (-g ((y : Qg L) - (s : Qg L))) s
    simpa only [Function.comp_def, id_eq, neg_one_smul, AddCircle.coe_sub] using
      (hf (y - s)).scomp s ((hasDerivAt_id s).const_sub y)
  have hcont : Qj (fun s : ℝ => aAv s g) :=
    epR.comp (continuous_id.prodMk continuous_const)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro eps oQ
  obtain ⟨delta, hdelta, iJ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt eps oQ
  filter_upwards [Metric.ball_mem_nhds a hdelta] with s hs
  apply (ContinuousMap.norm_le _ (mul_nonneg oQ.le (norm_nonneg _))).mpr
  intro x
  let b : E := -(aAv a g x)
  let h : ℝ → E := fun r => aAv r f x - (r - a) • b
  have hd (r : ℝ) : Qc h (-(aAv r g x) - b) r := by
    exact ((hpoint x r).sub (((hasDerivAt_id r).sub_const a).smul_const b)).congr_deriv
      (by simp only [one_smul])
  have hb (r : ℝ) (hr : r ∈ Metric.ball a delta) :
      ‖-(aAv r g x) - b‖ ≤ eps := by
    have hnorm : ‖aAv r g - aAv a g‖ < eps := by
      simpa only [dist_eq_norm] using iJ hr
    have hx := ((aAv r g - aAv a g).norm_coe_le_norm x).trans
      hnorm.le
    simpa only [b, neg_sub_neg, norm_sub_rev, ContinuousMap.sub_apply] using hx
  have awd := (convex_ball a delta).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) hb (Metric.mem_ball_self hdelta) hs
  simp only [h, sub_self, zero_smul, sub_zero] at awd
  change ‖aAv s f x - aAv a f x - (s - a) • b‖ ≤ _
  have heq : aAv s f x - aAv a f x - (s - a) • b =
      (aAv s f x - (s - a) • b) - aAv a f x := by abel
  rw [heq]
  exact awd
theorem tMS (k : ℕ) (f : C(Qg L, E))
    (hf : Qk ℝ k (fun x : ℝ => f (x : Qg L))) :
    Qk ℝ k (fun a : ℝ => aAv a f) := by
  induction k generalizing f with
  | zero =>
    exact contDiff_zero.mpr
      (epR.comp (continuous_id.prodMk continuous_const))
  | succ k ih =>
    let u : ℝ → E := fun x => f (x : Qg L)
    have hu : Qk ℝ ((k : ℕ∞ω) + 1) u := by
      simpa only [Nat.cast_add, Nat.cast_one] using hf
    have hud : Differentiable ℝ u := hu.differentiable (by simp)
    have hu1 : Qk ℝ k (deriv u) := hu.deriv'
    have hp : Function.Periodic u L := by
      intro x
      simp only [u, AddCircle.coe_add_period]
    have hp1 : Function.Periodic (deriv u) L := by
      intro x
      have h : Qc (fun y => u (y + L)) (deriv u (x + L)) x := by
        simpa only [Function.comp_def, one_smul, id_eq] using
          (hud (x + L)).hasDerivAt.scomp x ((hasDerivAt_id x).add_const L)
      rw [show (fun y => u (y + L)) = u from funext hp] at h
      exact h.unique (hud x).hasDerivAt
    let g : C(Qg L, E) := ⟨hp1.lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
        hu1.continuous⟩
    have hg (x : ℝ) : Qc (fun y : ℝ => f (y : Qg L))
        (g (x : Qg L)) x := (hud x).hasDerivAt
    have hderiv := ojm f g hg
    have h1T : deriv (fun a : ℝ => aAv a f) =
        fun a => -(aAv a g) := funext (fun a => (hderiv a).deriv)
    have hgoal : Qk ℝ ((k : ℕ∞ω) + 1) (fun a : ℝ => aAv a f) := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun a => (hderiv a).differentiableAt, by simp, ?_⟩
      rw [h1T]
      exact (ih g hu1).neg
    simpa only [Nat.cast_add, Nat.cast_one] using hgoal
theorem ogl (f : C(Qg L, E))
    (hf : Qk ℝ ∞ (fun x : ℝ => f (x : Qg L))) :
    Qk ℝ ∞ (fun a : ℝ => aAv a f) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro k hk
  exact tMS k f (hf.of_le (by exact_mod_cast hk))
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff
universe u v w z
namespace PoincareMT.u9
variable {E : Type u} [Qa E] [Qf ℝ E]
  {V : Type v} [Qa V] [Qf ℝ V]
  {M : Type w} [Qb M] [Qi E M]
  [Qo 𝓘(ℝ, E) ∞ M] {Z : Type z} [Qb Z]
theorem d5g
    {e : M → V} (he : Qs 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    {U : Set V} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : V → M}
    (hρ : Ql 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {s : Set Z} (p : Z → M) (Y : ∀ z, Qu 𝓘(ℝ, E) (p z))
    (hp : Qh p s)
    (hY : Qh (fun z => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (p z) (Y z) : V)) s) :
    Qh (fun z => (⟨p z, Y z⟩ : Jc 𝓘(ℝ, E) M)) s := by
  let T : Z → Jc 𝓘(ℝ, V) V := fun z =>
    ⟨e (p z), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (p z) (Y z)⟩
  have hT : Qh T s :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp_continuousOn
      ((he.continuous.comp_continuousOn hp).prodMk hY)
  have hr := hρ.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn
  have hcomp := hr.comp hT (fun z _ => heU (mem_range_self (p z)))
  have hleft := (boq he hU heU hρ hρe).2.2
  apply hcomp.congr
  intro z _
  dsimp only [Function.comp_def, T, tangentMapWithin]
  rw [mfderivWithin_of_isOpen hU (heU (mem_range_self (p z)))]
  symm
  apply Bundle.TotalSpace.ext (hρe (p z))
  apply heq_of_eq
  exact hleft (p z) (Y z)
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
theorem oiO
    {E : Type*} [Qa E] [Qf ℝ E] [Qq E]
    {a b : ℝ} (hab : a ≤ b) {q R : ℝ → ℝ → E}
    (hq : ∀ t ∈ Icc a b, Qk ℝ ∞ (q t))
    (hR : ∀ t ∈ Icc a b, Qk ℝ ∞ (R t))
    (qO : ∀ k : ℕ, Qh
      (fun z : ℝ × ℝ => iteratedDeriv k (R z.1) z.2) (Icc a b ×ˢ univ))
    (anz : ∀ t ∈ Icc a b, ∀ x,
      q t x = q a x + ∫ r in a..t, R r x) :
    ∀ k : ℕ,
      (∀ t ∈ Icc a b, ∀ x, iteratedDeriv k (q t) x =
        iteratedDeriv k (q a) x + ∫ r in a..t, iteratedDeriv k (R r) x) ∧
      ∀ t ∈ Ioo a b, ∀ x, Qc (fun r => iteratedDeriv k (q r) x)
        (iteratedDeriv k (R t) x) t := by
  have hqd (k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      Qc (iteratedDeriv k (q t)) (iteratedDeriv (k + 1) (q t) x) x := by
    simpa only [iteratedDeriv_succ] using
      ((hq t ht).differentiable_iteratedDeriv k
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) x).hasDerivAt
  have hRd (k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      Qc (iteratedDeriv k (R t)) (iteratedDeriv (k + 1) (R t) x) x := by
    simpa only [iteratedDeriv_succ] using
      ((hR t ht).differentiable_iteratedDeriv k
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) x).hasDerivAt
  have hcont (k : ℕ) (x : ℝ) :
      Qh (fun r => iteratedDeriv k (R r) x) (Icc a b) :=
    (qO k).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, mem_univ _⟩)
  have hint (k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      Qm (fun r => iteratedDeriv k (R r) x) volume a t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
      ((hcont k x).mono (Icc_subset_Icc_right ht.2))
  have hprim : ∀ k : ℕ, ∀ t ∈ Icc a b, ∀ x, iteratedDeriv k (q t) x =
      iteratedDeriv k (q a) x + ∫ r in a..t, iteratedDeriv k (R r) x := by
    intro k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using anz
    | succ k ih =>
      intro t ht x
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod
        (isCompact_Icc : Jb (Icc (x - 1) (x + 1)))).exists_bound_of_continuousOn
          ((qO (k + 1)).mono (prod_mono_right (subset_univ _)))
      have b9S := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun y r => iteratedDeriv k (R r) y)
        (F' := fun y r => iteratedDeriv (k + 1) (R r) y)
        (x₀ := x) (s := Ioo (x - 1) (x + 1)) (bound := fun _ => C)
        (a := a) (b := t) (Ioo_mem_nhds (by linarith) (by linarith))
        (Eventually.of_forall fun y => (hint k t ht y).def'.aestronglyMeasurable)
        (hint k t ht x) (hint (k + 1) t ht x).def'.aestronglyMeasurable
        (Eventually.of_forall fun r hr y hy => by
          rw [uIoc_of_le ht.1] at hr
          exact hC (r, y) ⟨⟨hr.1.le, hr.2.trans ht.2⟩, hy.1.le, hy.2.le⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun r hr y _ => by
          rw [uIoc_of_le ht.1] at hr
          exact hRd k r ⟨hr.1.le, hr.2.trans ht.2⟩ y)
      have heq : iteratedDeriv k (q t) = fun y =>
          iteratedDeriv k (q a) y + ∫ r in a..t, iteratedDeriv k (R r) y :=
        funext (ih t ht)
      have hsum : Qc (iteratedDeriv k (q t))
          (iteratedDeriv (k + 1) (q a) x +
            ∫ r in a..t, iteratedDeriv (k + 1) (R r) x) x := by
        rw [heq]
        exact (hqd k a ⟨le_rfl, hab⟩ x).add b9S.2
      exact (hqd k t ht x).unique hsum
  intro k
  refine ⟨hprim k, ?_⟩
  intro t ht x
  exact jpq hab
    (hint k b ⟨hab, le_rfl⟩ x) (hcont k x) Filter.EventuallyEq.rfl
    (fun s hs => hprim k s hs x) ht
end
section
open Filter
open scoped Topology ContDiff
namespace PoincareMT.u9
theorem kXK {E F : Type*}
    [Qa E] [Qf ℝ E]
    [Qa F] [Qf ℝ F]
    (A : E →L[ℝ] F) {u : ℝ → E} {x : ℝ} (k : ℕ)
    (hu : Qr ℝ k u x) :
    iteratedDeriv k (A ∘ u) x = A (iteratedDeriv k u x) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,
    A.iteratedFDeriv_comp_left hu le_rfl, iteratedDeriv_eq_iteratedFDeriv]
  rfl
theorem tEd
    {L : ℝ} [Fact (0 < L)] {K E : Type*}
    [Qb K] [CompactSpace K]
    [Qa E] [Qf ℝ E]
    (f : C(K, C(Qg L, E))) (U : ℝ → C(K, C(Qg L, E)))
    (hU : Qr ℝ ∞ U 0)
    (amZ : ∀ (s : ℝ) (t : K) (x : Qg L), U s t x = f t (x - (s : Qg L))) :
    (∀ t : K, Qk ℝ ∞ (fun x : ℝ => f t (x : Qg L))) ∧
      ∀ k : ℕ, ∃ J : C(K, C(Qg L, E)), ∀ (t : K) (x : ℝ),
        iteratedDeriv k (fun y : ℝ => f t (y : Qg L)) x = J t (x : Qg L) := by
  constructor
  · intro t
    apply contDiff_iff_contDiffAt.mpr
    intro x
    let A : C(K, C(Qg L, E)) →L[ℝ] E :=
      (ContinuousMap.evalCLM ℝ (x : Qg L)).comp (ContinuousMap.evalCLM ℝ t)
    have tLl : ContDiffAt ℝ ∞ U (x - x) := by simpa only [sub_self] using hU
    have harg : Qr ℝ ∞ (fun y : ℝ => x - y) x :=
      contDiffAt_const.sub contDiffAt_id
    have hcomp := A.contDiff.contDiffAt.comp x (tLl.comp x harg)
    apply hcomp.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro y
    change f t (y : Qg L) = U (x - y) t (x : Qg L)
    rw [amZ]
    simp only [AddCircle.coe_sub, sub_sub_cancel]
  · intro k
    refine ⟨(-1 : ℝ) ^ k • iteratedDeriv k U 0, ?_⟩
    intro t x
    let A : C(K, C(Qg L, E)) →L[ℝ] E :=
      (ContinuousMap.evalCLM ℝ (x : Qg L)).comp (ContinuousMap.evalCLM ℝ t)
    have hUk : Qr ℝ k U 0 :=
      hU.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
    have aj7 := kXK A k hUk
    have heq : A ∘ U = fun s : ℝ => f t ((x - s : ℝ) : Qg L) := by
      funext s
      exact (amZ s t (x : AddCircle L)).trans (by rw [AddCircle.coe_sub])
    have bmt : iteratedDeriv k (A ∘ U) 0 =
        (-1 : ℝ) ^ k • iteratedDeriv k (fun y : ℝ => f t (y : Qg L)) x := by
      rw [heq]
      simpa only [sub_zero] using congrFun
        (iteratedDeriv_comp_const_sub k (fun y : ℝ => f t (y : Qg L)) x) (0 : ℝ)
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    change iteratedDeriv k (fun y : ℝ => f t (y : Qg L)) x =
      (-1 : ℝ) ^ k • A (iteratedDeriv k U 0)
    simpa only [smul_smul, hsign, one_smul] using
      (congrArg (fun z : E => (-1 : ℝ) ^ k • z) (aj7.symm.trans bmt)).symm
end PoincareMT.u9
end
section
open scoped BigOperators
namespace PoincareMT
noncomputable def cfB :
    Nat -> List (Int × aMr 4)
  | 0 => [(1, { order := 0, test := 2, jet := ![1, 0, 0, 0] })]
  | m + 1 =>
      b9T (cfB m) ++
        [(1, { order := 0, test := 2, jet := ![1, 0, 0, m + 1] })]
noncomputable def cfC :
    Nat -> List (Int × aMr 2)
  | 0 =>
      [(-2, { order := 1, test := 2, jet := ![0, 0, 0] }),
       (1, { order := 1, test := 0, jet := ![0, 0, 0] })]
  | m + 1 =>
      b9T (cfC m) ++
        [(-1, { order := 1, test := 2, jet := ![0, m + 1, 0] }),
         (-1, { order := 1, test := 2, jet := ![m + 1, 0, 0] }),
         (1, { order := 1, test := 0, jet := ![0, 0, m + 1] })]
def cZA : Nat -> Nat
  | 0 => 4
  | m + 1 => (m + 4) * cZA m + 4
theorem ojH (m : Nat) :
    (∀ q ∈ cfB m,
      q.2.weight = m + 1 ∧ q.2.order ≤ m) ∧
    (∀ q ∈ cfC m,
      q.2.weight = m + 1 ∧ q.2.order ≤ m + 1) ∧
    aLh (cfB m) +
      aLh (cfC m) ≤
        cZA m := by
  classical
  have hw {k : Nat} (A : aMr k) :
      A.weight + A.jet A.test = A.order + ∑ i, A.jet i := by
    dsimp only [aMr.weight]
    rw [Nat.add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ A.test)]
  have hR (m : Nat) :
      (⟨0, 2, ![1, 0, 0, m + 1]⟩ : aMr 4).weight = m + 2 := by
    have h := hw (⟨0, 2, ![1, 0, 0, m + 1]⟩ : aMr 4)
    simp [Fin.sum_univ_succ] at h
    omega
  have hA (m : Nat) :
      (⟨1, 2, ![0, m + 1, 0]⟩ : aMr 2).weight = m + 2 := by
    have h := hw (⟨1, 2, ![0, m + 1, 0]⟩ : aMr 2)
    simp [Fin.sum_univ_succ] at h
    omega
  have hB (m : Nat) :
      (⟨1, 2, ![m + 1, 0, 0]⟩ : aMr 2).weight = m + 2 := by
    have h := hw (⟨1, 2, ![m + 1, 0, 0]⟩ : aMr 2)
    simp [Fin.sum_univ_succ] at h
    omega
  have hC (m : Nat) :
      (⟨1, 0, ![0, 0, m + 1]⟩ : aMr 2).weight = m + 2 := by
    have h := hw (⟨1, 0, ![0, 0, m + 1]⟩ : aMr 2)
    simp [Fin.sum_univ_succ] at h
    omega
  induction m with
  | zero =>
    constructor
    · intro q hq
      simp only [cfB, List.mem_singleton] at hq
      subst q
      exact ⟨by decide, by decide⟩
    constructor
    · intro q hq
      simp only [cfC, List.mem_cons, List.mem_nil_iff,
        or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · norm_num [cfB, cfC,
        aLh, cZA]
  | succ m ih =>
    have hRm := oi5
      (cfB m)
      (fun q hq => (ih.1 q hq).1) (fun q hq => (ih.1 q hq).2)
      (N := m + 4) (fun q hq => by have := (ih.1 q hq).2; omega)
    have m5 := oi5
      (cfC m)
      (fun q hq => (ih.2.1 q hq).1) (fun q hq => (ih.2.1 q hq).2)
      (N := m + 4) (fun q hq => by have := (ih.2.1 q hq).2; omega)
    constructor
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · simpa only [Nat.add_assoc] using hRm.1 q hq
      · have hq := List.mem_singleton.mp hq
        subst q
        exact ⟨hR m, Nat.zero_le _⟩
    constructor
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · simpa only [Nat.add_assoc] using m5.1 q hq
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨hA m, by change 1 ≤ m + 1 + 1; omega⟩
        · exact ⟨hB m, by change 1 ≤ m + 1 + 1; omega⟩
        · exact ⟨hC m, by change 1 ≤ m + 1 + 1; omega⟩
    · have hsum := Nat.add_le_add hRm.2.2 m5.2.2
      have hbound := Nat.mul_le_mul_left (m + 4) ih.2.2
      rw [Nat.mul_add] at hbound
      simp only [cfB, cfC,
        cZA, aLh, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      change _ + 1 + (_ + (1 + (1 + (1 + 0)))) ≤ _
      dsimp only [aLh] at hsum hbound
      omega
end PoincareMT
end
section
open Set
open scoped ContDiff RealInnerProductSpace
namespace PoincareMT.u9
variable {E : Type*} [Qa E] [Qt ℝ E]
theorem tKb {r : ℝ → E} (hr : Qk ℝ ∞ r)
    (z : E) (y : ℝ) :
    (fderiv ℝ (cfx r) (z, y)).comp
        (ContinuousLinearMap.inr ℝ E ℝ) =
      (-‖deriv r y‖ ^ 2 + ⟪z - r y, deriv (deriv r) y⟫) •
        ContinuousLinearMap.id ℝ ℝ := by
  have hr₁ := (contDiff_infty_iff_deriv.mp hr).1
  have hr₂ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hr).2).1
  have hpartial : Qc (fun s => cfx r (z, s))
      (-‖deriv r y‖ ^ 2 + ⟪z - r y, deriv (deriv r) y⟫) y := by
    simpa only [cfx, Pi.sub_apply, zero_sub, inner_neg_left,
      real_inner_self_eq_norm_sq, add_comm] using
      (((hasDerivAt_const y z).sub (hr₁ y).hasDerivAt).inner ℝ
        (hr₂ y).hasDerivAt)
  have hprod : (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.inr ℝ E ℝ := by
    apply ContinuousLinearMap.ext
    intro s
    rfl
  have sO : Ja (fun s => cfx r (z, s))
      ((fderiv ℝ (cfx r) (z, y)).comp
        (ContinuousLinearMap.inr ℝ E ℝ)) y := by
    simpa only [Function.comp_def, hprod] using
      ((oiw hr).differentiable (by simp)
        (z, y)).hasFDerivAt.comp y
          ((hasFDerivAt_const z y).prodMk (hasFDerivAt_id y))
  rw [sO.unique hpartial.hasFDerivAt]
  apply ContinuousLinearMap.ext
  intro s
  change s * _ = _ * s
  exact mul_comm _ _
theorem h0w {r : ℝ → E} (hr : Qk ℝ ∞ r)
    {m M B rho eps x y : ℝ} {z : E}
    (hm : 0 < m) (hM : 0 < M) (_hB : 0 ≤ B) (jD : 0 < rho) (oQ : 0 < eps)
    (jG : ∀ s, m ≤ ‖deriv r s‖) (j4 : ∀ s, ‖deriv r s‖ ≤ M)
    (kJ : ∀ s, ‖deriv (deriv r) s‖ ≤ B)
    (cQ : 2 * B * (eps + M * rho) ≤ m ^ 2)
    (hz : ‖z - r x‖ < eps) (hy : y ∈ Icc (x - rho) (x + rho)) :
    m ^ 2 / 2 ≤ ‖deriv r y‖ ^ 2 - ⟪z - r y, deriv (deriv r) y⟫ := by
  have hxy : |y - x| ≤ rho := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have zO : ‖r y - r x‖ ≤ M * |y - x| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun s _ => (hr.differentiable (by simp) s)) (fun s _ => j4 s)
        (mem_univ x) (mem_univ y)
  have hdist : ‖z - r y‖ ≤ eps + M * rho := calc
    ‖z - r y‖ ≤ ‖z - r x‖ + ‖r x - r y‖ := by
      simpa only [dist_eq_norm] using dist_triangle z (r x) (r y)
    _ = ‖z - r x‖ + ‖r y - r x‖ := by rw [norm_sub_rev (r x) (r y)]
    _ ≤ eps + M * rho := add_le_add hz.le (zO.trans (mul_le_mul_of_nonneg_left hxy hM.le))
  have hinner : ⟪z - r y, deriv (deriv r) y⟫ ≤ (eps + M * rho) * B :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul hdist (kJ y) (norm_nonneg _) (by positivity))
  have aek : m ^ 2 ≤ ‖deriv r y‖ ^ 2 := by
    nlinarith [jG y, norm_nonneg (deriv r y)]
  nlinarith
theorem jqv {r : ℝ → E} (hr : Qk ℝ ∞ r)
    {m M B rho eps x : ℝ} {z : E}
    (hm : 0 < m) (hM : 0 < M) (hB : 0 ≤ B) (jD : 0 < rho) (oQ : 0 < eps)
    (jG : ∀ s, m ≤ ‖deriv r s‖) (j4 : ∀ s, ‖deriv r s‖ ≤ M)
    (kJ : ∀ s, ‖deriv (deriv r) s‖ ≤ B)
    (cQ : 2 * B * (eps + M * rho) ≤ m ^ 2)
    (aby : 4 * eps * M ≤ m ^ 2 * rho) (hz : ‖z - r x‖ < eps) :
    ∃! y, |y - x| < rho ∧ cfx r (z, y) = 0 := by
  let H : ℝ → ℝ := fun s => cfx r (z, s)
  have hr₁ := (contDiff_infty_iff_deriv.mp hr).1
  have hr₂ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hr).2).1
  have hderiv (s : ℝ) : Qc H
      (-‖deriv r s‖ ^ 2 + ⟪z - r s, deriv (deriv r) s⟫) s := by
    simpa only [H, cfx, Pi.sub_apply, zero_sub, inner_neg_left,
      real_inner_self_eq_norm_sq, add_comm] using
      (((hasDerivAt_const s z).sub (hr₁ s).hasDerivAt).inner ℝ
        (hr₂ s).hasDerivAt)
  have afe : Qj H := continuous_iff_continuousAt.mpr
    (fun s => (hderiv s).continuousAt)
  have oix : Differentiable ℝ H := fun s => (hderiv s).differentiableAt
  have hbound (s : ℝ) (hs : s ∈ Icc (x - rho) (x + rho)) : deriv H s ≤ -(m ^ 2 / 2) := by
    rw [(hderiv s).deriv]
    have h := h0w hr hm hM hB jD oQ
      jG j4 kJ cQ hz hs
    linarith
  have hx : x ∈ Icc (x - rho) (x + rho) := ⟨by linarith, by linarith⟩
  have hab : x - rho ≤ x + rho := by linarith
  have hleft := (convex_Icc (x - rho) (x + rho)).image_sub_le_mul_sub_of_deriv_le
    afe.continuousOn oix.differentiableOn
    (fun s hs => hbound s (interior_subset hs))
    (x - rho) (left_mem_Icc.mpr hab) x hx (by linarith)
  have hright := (convex_Icc (x - rho) (x + rho)).image_sub_le_mul_sub_of_deriv_le
    afe.continuousOn oix.differentiableOn
    (fun s hs => hbound s (interior_subset hs))
    x hx (x + rho) (right_mem_Icc.mpr hab) (by linarith)
  have hcenter : |H x| ≤ eps * M :=
    (abs_real_inner_le_norm (z - r x) (deriv r x)).trans
      (mul_le_mul hz.le (j4 x) (norm_nonneg _) oQ.le)
  have mo : 0 < m ^ 2 * rho := mul_pos (sq_pos_of_pos hm) jD
  have tKc : 0 < H (x - rho) := by
    have ae0p := (abs_le.mp hcenter).1
    nlinarith
  have tKd : H (x + rho) < 0 := by
    have ae0q := (abs_le.mp hcenter).2
    nlinarith
  obtain ⟨y, hy, hzero⟩ := intermediate_value_Ioo' hab afe.continuousOn
    (show (0 : ℝ) ∈ Ioo (H (x + rho)) (H (x - rho)) from ⟨tKd, tKc⟩)
  have hstrict : StrictAntiOn H (Icc (x - rho) (x + rho)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) afe.continuousOn
      (fun s hs => (hbound s (interior_subset hs)).trans_lt (by nlinarith [sq_pos_of_pos hm]))
  refine ⟨y, ⟨abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩, hzero⟩, ?_⟩
  intro y' hy'
  have tKe : y' ∈ Icc (x - rho) (x + rho) := by
    have habs := abs_lt.mp hy'.1
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  exact hstrict.injOn tKe (Ioo_subset_Icc_self hy) (hy'.2.trans hzero.symm)
end PoincareMT.u9
end
section
noncomputable section
open scoped Manifold ContDiff
namespace Poincare.Geometry.Euclidean
variable {E : Type*} [Qa E] [Qt Real E]
  [FiniteDimensional Real E] {v : E}
def agE (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : Jf 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, (Real ∙ v)ᗮ)
      (Real ∙ v)ᗮ (Real ∙ v)ᗮ ∞) :
    Jf 𝓘(Real, E) 𝓘(Real, E) E E ∞ := by
  let T : Jf 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞ := {
    toEquiv := {
      toFun := fun t => c + s * t
      invFun := fun t => (t - c) / s
      left_inv := by intro t; field_simp; ring
      right_inv := by intro t; field_simp; ring }
    contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
    contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const s).contMDiff }
  let H := (aDg hv).toDiffeomorph
  let P : Jf 𝓘(Real, Real × (Real ∙ v)ᗮ)
      𝓘(Real, Real × (Real ∙ v)ᗮ) (Real × (Real ∙ v)ᗮ) (Real × (Real ∙ v)ᗮ) ∞ := {
    toEquiv := T.toEquiv.prodCongr A.toEquiv
    contMDiff_toFun := ((T.contMDiff.contDiff.comp contDiff_fst).prodMk
      (A.contMDiff.contDiff.comp contDiff_snd)).contMDiff
    contMDiff_invFun := ((T.symm.contMDiff.contDiff.comp contDiff_fst).prodMk
      (A.symm.contMDiff.contDiff.comp contDiff_snd)).contMDiff }
  exact (H.symm.trans P).trans H
@[simp] theorem bgG (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : Jf 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, (Real ∙ v)ᗮ)
      (Real ∙ v)ᗮ (Real ∙ v)ᗮ ∞) (x : E) :
    agE hv c s hs A x =
      (c + s * inner Real v x) • v +
        (A ((Real ∙ v)ᗮ.orthogonalProjectionOnto x) : E) := rfl
@[simp] theorem bKP (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : Jf 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, (Real ∙ v)ᗮ)
      (Real ∙ v)ᗮ (Real ∙ v)ᗮ ∞) (x : E) :
    inner Real v (agE hv c s hs A x) = c + s * inner Real v x := by
  rw [bgG]
  simp [inner_add_right, inner_smul_right, hv,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (A _).property]
@[simp] theorem dxg (hv : ‖v‖ = 1)
    (c s : Real) (hs : s ≠ 0)
    (A : Jf 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, (Real ∙ v)ᗮ)
      (Real ∙ v)ᗮ (Real ∙ v)ᗮ ∞) (x : E) :
    (Real ∙ v)ᗮ.orthogonalProjectionOnto (agE hv c s hs A x) =
      A ((Real ∙ v)ᗮ.orthogonalProjectionOnto x) := by
  rw [bgG]
  simp
end Poincare.Geometry.Euclidean
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Geometry.Manifold.Circle
private abbrev S1 := sphere (0 : Qe Real (Fin 2)) 1
theorem so0
    {E H M : Type*} [Qa E] [Qf Real E]
    [Qb H] [Qb M] [T2Space M]
    [Qi H M] {I : Qy Real E H} [Qo I ∞ M]
    {f : S1 -> M} (hf : Qs (𝓡 1) I ∞ f)
    (hinj : Function.Injective f) (hder : ∀ q, Function.Injective (mfderiv (𝓡 1) I f q))
    {K : Set M} (hK : Jb K) (hconn : IsConnected K) (hKr : K ⊆ range f)
    {p : M} (hpr : p ∈ range f) (hp : p ∉ K) :
    ∃ (γ : Real -> M) (a b : Real),
      Qs 𝓘(Real, Real) I ∞ γ ∧ Function.Injective γ ∧
      (∀ t, Function.Injective (mfderiv 𝓘(Real, Real) I γ t)) ∧
      a ≤ b ∧ γ '' Icc a b = K ∧ (K.Nontrivial → a < b) ∧
      range γ ⊆ range f ∧ Topology.IsEmbedding γ ∧ range γ = range f \ {p} := by
  have hfi := (hf.continuous.isClosedEmbedding hinj).isEmbedding
  obtain ⟨q, rfl⟩ := hpr
  have himage : f '' (f ⁻¹' K) = K := by
    rw [image_preimage_eq_inter_range, inter_eq_left.mpr hKr]
  have hcompact : Jb (f ⁻¹' K) :=
    (hK.isClosed.preimage hf.continuous).isCompact
  have hconnected : IsConnected (f ⁻¹' K) := by
    refine ⟨?_, hfi.isInducing.isPreconnected_image.mp ?_⟩
    · obtain ⟨x, hx⟩ := hconn.nonempty
      obtain ⟨y, rfl⟩ := hKr hx
      exact ⟨y, hx⟩
    · simpa only [himage] using hconn.isPreconnected
  obtain ⟨e, a, b, hes, het, he, hei, cqH, hab, ahM, hstrict⟩ :=
    soY hcompact hconnected q hp
  have hed : e.MDifferentiable 𝓘(Real, Real) (𝓡 1) :=
    ⟨he.mdifferentiable (by simp) |>.mdifferentiableOn,
      hei.mdifferentiableOn (by simp)⟩
  refine ⟨f ∘ e, a, b, hf.comp he, hinj.comp cqH,
    ?_, hab, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [mfderiv_comp t (hf.mdifferentiable (by simp) (e t))
      (he.mdifferentiable (by simp) t)]
    exact (hder (e t)).comp (hed.mfderiv_injective (hes ▸ mem_univ t))
  · rw [image_comp, ahM, himage]
  · intro hn
    exact hstrict (nontrivial_of_image f _ (by simpa only [himage] using hn))
  · rintro x ⟨t, rfl⟩
    exact ⟨e t, rfl⟩
  · exact hfi.comp (e.isOpenEmbedding hes).isEmbedding
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨e t, rfl⟩, ?_⟩
      change f (e t) ≠ f q
      intro ht
      have hmem := e.map_source (hes ▸ mem_univ t)
      rw [het] at hmem
      exact hmem (hinj ht)
    · rintro ⟨⟨z, rfl⟩, hz⟩
      change f z ≠ f q at hz
      have hzt : z ∈ e.target := by
        rw [het]
        exact fun h => hz (congrArg f h)
      exact ⟨e.symm z, congrArg f (e.right_inv hzt)⟩
end Poincare.Geometry.Manifold.Circle
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace Poincare
variable {n m : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qi (Qe ℝ (Fin n)) M]
  [Qi (Qe ℝ (Fin m)) N]
def eG5 (e : M ≃ₘ⟮𝓡 n, 𝓡 m⟯ N) (p : M) :
    atD (Qe ℝ (Fin n)) p ≃ₘ⟮𝓡 n, 𝓡 m⟯
      atD (Qe ℝ (Fin m)) (e p) := by
  let U := atD (Qe ℝ (Fin n)) p
  let V := atD (Qe ℝ (Fin m)) (e p)
  let E : U ≃ V :=
    { toFun := fun x => ⟨e x.val, e.continuous.mapsTo_connectedComponent p x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        have hy := e.symm.continuous.mapsTo_connectedComponent (e p) y.property
        change e.symm y.val ∈ connectedComponent p
        simpa only [e.symm_apply_apply] using hy⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  refine { E with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff V E).mp
    exact e.contMDiff.comp contMDiff_subtype_val
  · apply (ContMDiff.subtypeVal_comp_iff U E.symm).mp
    exact e.symm.contMDiff.comp contMDiff_subtype_val
@[simp] theorem aeWr
    (e : M ≃ₘ⟮𝓡 n, 𝓡 m⟯ N) (p : M)
    (x : atD (Qe ℝ (Fin n)) p) :
    (eG5 e p x).val = e x.val := rfl
end Poincare
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open Set Filter
namespace Poincare.Manifold
variable {E : Type*} [Qa E] [Qf ℝ E]
  {H : Type*} [Qb H] {I : Qy ℝ E H}
  {M : Type*} [Qb M] [Qi H M] [Qo I ∞ M]
  [I.Boundaryless]
omit [I.Boundaryless] in
lemma cNZ
    {f : ℝ × M → ℝ} {t : ℝ} {x : M}
    (hf : Qn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (t, x)) :
    Qn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => f (s, p.2)) p.1) (t, x) := by
  have hc : Qn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × ℝ => f (p.2, p.1.2)) ((t, x), t) :=
    hf.comp_of_eq (contMDiffAt_snd.prodMk
      (contMDiffAt_snd.comp ((t, x), t) contMDiffAt_fst)) rfl
  have hd := hc.mfderiv (fun p s => f (s, p.2)) Prod.fst
    contMDiffAt_fst (m := ∞) (by simp)
  have h := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  convert h using 1
  funext p
  rw [inTangentCoordinates_model_space]
  simp only [mfderiv_eq_fderiv, deriv]
lemma c64
    {f : ℝ × M → ℝ} {df : M → ℝ} {t : ℝ} {x : M}
    (hf : Qn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (t, x))
    (hdf : ∀ y, Qc (fun s => f (s, y)) (df y) t) (v : Qu I x) :
    Qc (fun s => mvfderiv I (fun y => f (s, y)) x v)
      (mvfderiv I df x v) t := by
  have g6d : Qw I 𝓘(ℝ, ℝ) df x := by
    have h := (cNZ hf).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    have he : (fun y => deriv (fun s => f (s, y)) t) = df :=
      funext fun y => (hdf y).deriv
    change Qn I 𝓘(ℝ, ℝ) ∞ (fun y => deriv (fun s => f (s, y)) t) x at h
    rw [he] at h
    exact h.mdifferentiableAt (by simp)
  let e := extChartAt I x
  have hx : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hs : Qn 𝓘(ℝ, E) I ∞ e.symm (e x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hc : Qr ℝ ∞ (fun p : ℝ × E => f (p.1, e.symm p.2)) (t, e x) := by
    have hp : Qn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × E => (p.1, e.symm p.2)) (t, e x) :=
      contMDiffAt_fst.prodMk (hs.comp (t, e x) contMDiffAt_snd)
    have h := hf.comp_of_eq hp (by simp [hx])
    simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt
  let w : E := (mfderiv 𝓘(ℝ, E) I e.symm (e x)).inverse v
  have hi := VectorField.b4g
    (I := I) (p := x) (mem_extChartAt_target x)
  have h := Analysis.sp6 hc (fun z => hdf (e.symm z)) w
  have hd : fderiv ℝ (df ∘ e.symm) (e x) w = mvfderiv I df x v := by
    have h := VectorField.g6e
      (I := I) (f := df) (p := x) (by simpa only [e] using (hx.symm ▸ g6d))
      (mem_extChartAt_target x) w
    change fderiv ℝ (df ∘ e.symm) (e x) w =
      mfderiv I 𝓘(ℝ, ℝ) df (e.symm (e x)) (mfderiv 𝓘(ℝ, E) I e.symm (e x) w) at h
    dsimp only [w] at h
    rw [hi.self_apply_inverse, hx] at h
    exact h
  apply (h.congr_deriv hd).congr_of_eventuallyEq
  have ae3 : ∀ᶠ s in 𝓝 t, Qw I 𝓘(ℝ, ℝ) (fun y => f (s, y)) x := by
    have iJ := ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)))
    have htime : Tendsto (fun s : ℝ => (s, x)) (𝓝 t) (𝓝 (t, x)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [htime.eventually iJ] with s hs
    exact (hs.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  filter_upwards [ae3] with s hs
  have h := VectorField.g6e
    (I := I) (f := fun y => f (s, y)) (p := x) (by simpa only [e] using (hx.symm ▸ hs))
    (mem_extChartAt_target x) w
  change fderiv ℝ ((fun y => f (s, y)) ∘ e.symm) (e x) w =
    mfderiv I 𝓘(ℝ, ℝ) (fun y => f (s, y)) (e.symm (e x))
      (mfderiv 𝓘(ℝ, E) I e.symm (e x) w) at h
  dsimp only [w] at h
  rw [hi.self_apply_inverse, hx] at h
  exact h.symm
end Poincare.Manifold
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
set_option backward.isDefEq.respectTransparency false
namespace Poincare.Manifold
theorem kFt
    {n : ℕ} {M : Type*} [Qb M] [T2Space M]
    [Qi (Qe ℝ (Fin n)) M] [Qo (𝓡 n) ∞ M]
    {X : (x : M) → Qu (𝓡 n) x} {U : Set M} (hU : IsOpen U)
    (hX : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) U)
    {α β : ℝ → M} {T δ ε : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hε : 0 < ε)
    (hαU : ∀ t ∈ Ioo (-δ) (T + δ), α t ∈ U)
    (hα : IsMIntegralCurveOn (I := 𝓡 n) α X (Ioo (-δ) (T + δ)))
    (hβ : IsMIntegralCurveOn (I := 𝓡 n) β (fun x => -X x) (Ioo (-ε) (T + ε)))
    (oC : α T = β 0) : β T = α 0 := by
  let d := min δ ε
  have hd : 0 < d := lt_min hδ hε
  have hdδ : d ≤ δ := min_le_left _ _
  have hdε : d ≤ ε := min_le_right _ _
  have hsub : Ioo (-d) (T + d) ⊆ Ioo (-δ) (T + δ) := by
    apply Ioo_subset_Ioo <;> linarith
  have hrev : IsMIntegralCurveOn (I := 𝓡 n) (fun t => β (T-t)) X
      (Ioo (-d) (T+d)) := by
    have hr := ((hβ.comp_add T).comp_mul (-1)).mono
      (show Ioo (-d) (T+d) ⊆ {t : ℝ | t * -1 + T ∈ Ioo (-ε) (T+ε)} from by
        intro t ht
        constructor <;> linarith [ht.1,ht.2])
    simpa only [Function.comp_def, Pi.smul_apply, neg_one_smul, neg_neg,
      mul_neg_one, neg_add_eq_sub, Pi.neg_def] using hr
  have heq := kFu hU hX isOpen_Ioo isPreconnected_Ioo
    (show T ∈ Ioo (-d) (T+d) from ⟨by linarith,by linarith⟩)
    (fun t ht => hαU t (hsub ht)) (hα.mono hsub) hrev
    (by simpa only [sub_self] using oC)
  simpa only [sub_zero] using (heq (show 0 ∈ Ioo (-d) (T+d) from ⟨by linarith,by linarith⟩)).symm
end Poincare.Manifold
end
section
set_option autoImplicit true
open Set Topology
namespace Poincare.Gluing
universe u v
noncomputable section
variable {I : Type u} {E : Type v} [Qb E]
variable (U : I → Set E) (hU : ∀ i, IsOpen (U i))
abbrev Piece (i : I) := U i
instance (priority := 10) aeWn (i : I) : Qb (Piece U i) :=
  inferInstance
def a9K (D : avO (fun i => Piece U i)) (i : I)
    [Nonempty (Piece U i)] [Nonempty E] :
    Qp (Quotient D.setoid) E :=
  ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph).lift_openEmbedding
    (D.buM i)
theorem nLU (D : avO (fun i => Piece U i)) (i : I)
    [Nonempty (Piece U i)] [Nonempty E] (x : Piece U i) :
    a9K U hU D i (D.include i x) = (x : E) := by
  simpa [a9K] using
    (OpenPartialHomeomorph.lift_openEmbedding_apply
      ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph)
      (D.buM i) (x := x))
theorem g56 (D : avO (fun i => Piece U i)) (i : I)
    [Nonempty (Piece U i)] [Nonempty E] :
    (a9K U hU D i).source =
      D.include i '' Set.univ := by
  simp [a9K]
theorem dju (D : avO (fun i => Piece U i)) (i : I)
    [Nonempty (Piece U i)] [Nonempty E] :
    (a9K U hU D i).target = U i := by
  simp [a9K]
theorem d2p (D : avO (fun i => Piece U i)) (i : I)
    [Nonempty (Piece U i)] [Nonempty E] {x : E} (hx : x ∈ U i) :
    (a9K U hU D i).symm x = D.include i ⟨x, hx⟩ := by
  rw [a9K, OpenPartialHomeomorph.lift_openEmbedding_symm]
  change D.include i ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x) = _
  congr 1
  apply Subtype.ext
  exact (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
    (f := (Subtype.val : Piece U i → E))
    (h := (hU i).isOpenEmbedding_subtypeVal) (x := x)
    ⟨⟨x, hx⟩, rfl⟩)
theorem nLV
    (D : avO (fun i => Piece U i)) (i j : I)
    [Nonempty (Piece U i)] [Nonempty (Piece U j)] [Nonempty E] {x : E}
    (hx : x ∈
      ((a9K U hU D i).symm.trans (a9K U hU D j)).source) :
    ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x) ∈
      (D.transition i j).source := by
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hxi : x ∈ U i := by
    rw [← dju U hU D i]
    exact hx.1
  have hqj : (a9K U hU D i).symm x ∈
      (a9K U hU D j).source := hx.2
  rw [g56 U hU D j] at hqj
  rcases hqj with ⟨yj, _, hyj⟩
  have hsub :
      (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x =
        (⟨x, hxi⟩ : Piece U i) := by
    apply Subtype.ext
    exact (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
      (f := (Subtype.val : Piece U i → E))
      (h := (hU i).isOpenEmbedding_subtypeVal) (x := x)
      ⟨⟨x, hxi⟩, rfl⟩)
  have heq : D.include i
      ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x) =
      D.include j yj := by
    rw [hsub, ← d2p U hU D i hxi]
    exact hyj.symm
  exact (D.bZv i j _ _).mp heq |>.1
theorem spt
    (D : avO (fun i => Piece U i)) (i j : I)
    [Nonempty (Piece U i)] [Nonempty (Piece U j)] [Nonempty E] {x : E}
    (hx : x ∈
      ((a9K U hU D i).symm.trans (a9K U hU D j)).source) :
    ((a9K U hU D i).symm.trans (a9K U hU D j)) x =
      ((D.transition i j
        ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x) :
          Piece U j) : E) := by
  have hxi : x ∈ U i := by
    rw [← dju U hU D i]
    exact (by
      rw [OpenPartialHomeomorph.trans_source] at hx
      exact hx.1)
  have hsrc := nLV U hU D i j hx
  have hsub :
      (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x =
        (⟨x, hxi⟩ : Piece U i) := by
    apply Subtype.ext
    exact (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
      (f := (Subtype.val : Piece U i → E))
      (h := (hU i).isOpenEmbedding_subtypeVal) (x := x)
      ⟨⟨x, hxi⟩, rfl⟩)
  rw [OpenPartialHomeomorph.trans_apply]
  rw [d2p U hU D i hxi]
  rw [← hsub]
  have hq := (D.bZv i j _ _).mpr ⟨hsrc, rfl⟩
  rw [hq]
  exact nLU U hU D j (D.transition i j _)
theorem nLW (D : avO (fun i => Piece U i))
    [∀ i, Nonempty (Piece U i)] [Nonempty E] :
    (⋃ i, (a9K U hU D i).source) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
      rcases a with ⟨i, x⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [g56 U hU D i]
      change D.include i x ∈ D.include i '' (Set.univ : Set (Piece U i))
      exact ⟨x, Set.mem_univ _, rfl⟩
@[implicit_reducible]
def atE (D : avO (fun i => Piece U i))
    [∀ i, Nonempty (Piece U i)] [Nonempty E] :
    Qi E (Quotient D.setoid) := by
  let charts : I → Qp (Quotient D.setoid) E :=
    fun i => a9K U hU D i
  have hcover : ∀ q : Quotient D.setoid, ∃ i : I, q ∈ (charts i).source := by
    intro q
    have hq : q ∈ ⋃ i, (charts i).source := by
      rw [nLW U hU D]
      exact Set.mem_univ q
    rcases Set.mem_iUnion.mp hq with ⟨i, hi⟩
    exact ⟨i, hi⟩
  let indexAt : Quotient D.setoid → I := fun q => Classical.choose (hcover q)
  refine {
    atlas := Set.range charts
    chartAt := fun q => charts (indexAt q)
    mem_chart_source := fun q => Classical.choose_spec (hcover q)
    chart_mem_atlas := fun q => ⟨indexAt q, rfl⟩ }
end
end Poincare.Gluing
end
section
set_option backward.isDefEq.respectTransparency false
open Filter Set Metric
open scoped Manifold ContDiff Topology
noncomputable section
namespace Poincare.Manifold
private abbrev E3 := Qe ℝ (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private abbrev cXW := (𝓡 2).prod 𝓘(ℝ, ℝ)
private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
private def b8M (q₀ : S2) (x : E3) : S2 × ℝ :=
  if hx : x = 0 then (q₀, 0) else
    (⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩, ‖x‖ - 1)
private def g6a (z : S2 × ℝ) : E3 := (z.2 + 1) • z.1.val
private theorem spS (q₀ q : S2) :
    b8M q₀ q.val = (q, 0) := by
  have hq : q.val ≠ 0 := ne_zero_of_mem_unit_sphere q
  have hn : ‖q.val‖ = 1 := by simp
  simp [b8M, hq, hn]
private theorem spT (q₀ : S2) {x : E3} (hx : x ≠ 0) :
    g6a (b8M q₀ x) = x := by
  simp [b8M, g6a, hx, smul_smul, norm_ne_zero_iff.mpr hx]
private theorem spU (q₀ : S2) {x : E3} (hx : x ≠ 0) :
    b8M q₀ (-x) = (-(b8M q₀ x).1,
      (b8M q₀ x).2) := by
  simp only [b8M, hx, neg_ne_zero.mpr hx, dite_false, norm_neg]
  apply Prod.ext
  · apply Subtype.ext
    exact smul_neg _ _
  · rfl
private theorem jd8 (q₀ : S2) {x : E3} (hx : x ≠ 0) :
    Qn (𝓡 3) cXW ∞ (b8M q₀) x := by
  let U : TopologicalSpace.Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let xU : U := ⟨x, hx⟩
  have hn : Qs (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y : U => ‖y.val‖) := by
    intro y
    exact (contDiffAt_norm ℝ y.property).contMDiffAt.comp y (contMDiff_subtype_val y)
  have hs : Qs (𝓡 3) (𝓡 2) ∞
      (fun y : U => (⟨‖y.val‖⁻¹ • y.val, by
        simp [norm_smul, norm_ne_zero_iff.mpr y.property]⟩ : S2)) :=
    ((hn.inv₀ (fun y => norm_ne_zero_iff.mpr y.property)).smul
      contMDiff_subtype_val).codRestrict_sphere _
  have h : Qs (𝓡 3) cXW ∞ (fun y : U => b8M q₀ y.val) := by
    convert hs.prodMk (hn.sub (contMDiff_const (c := (1 : ℝ)))) using 1
    funext y
    exact dif_neg y.property
  exact contMDiffAt_subtype_iff.mp (h xU)
private theorem spV :
    Qs cXW (𝓡 3) ∞ g6a :=
  (contMDiff_snd.add contMDiff_const).smul (contMDiff_coe_sphere.comp contMDiff_fst)
private theorem spW (q₀ : S2) {x : E3} (hx : x ≠ 0) :
    Function.Injective (mfderiv (𝓡 3) cXW (b8M q₀) x) := by
  have heq : g6a ∘ b8M q₀ =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact spT q₀ hy
  have hd := mfderiv_comp x
    (spV.mdifferentiable (by simp) _)
    ((jd8 q₀ hx).mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq, mfderiv_id] at hd
  intro u v huv
  have h := congrArg (mfderiv cXW (𝓡 3) g6a
    (b8M q₀ x)) huv
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hd] at h
  exact h
theorem spX
    (F : sphere (0 : Qe ℝ (Fin 3)) 1 × ℝ → Qe ℝ (Fin 3))
    (hF : ∀ q, Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F (q, 0))
    (heven : ∀ q, ∀ᶠ z in 𝓝 (q, (0 : ℝ)), F (-z.1, z.2) = F z) :
    ¬ ∀ q, Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F (q, 0)) := by
  intro hinj
  have hs : IsConnected (sphere (0 : E3) 1) :=
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [E3])) _ zero_le_one
  obtain ⟨q₀, hq₀⟩ := hs.nonempty
  let q₀S : S2 := ⟨q₀, hq₀⟩
  let f : E3 → E3 := F ∘ b8M q₀S
  have jU (x : E3) (hx : x ∈ sphere (0 : E3) 1) :
      b8M q₀S x = (⟨x, hx⟩, 0) := spS q₀S ⟨x, hx⟩
  have hsmooth : ∀ x ∈ sphere (0 : E3) 1, Qr ℝ 1 f x := by
    intro x hx
    have hfx : Qn cXW (𝓡 3) ∞ F (b8M q₀S x) := by
      rw [jU x hx]
      exact hF ⟨x, hx⟩
    exact (hfx.comp x (jd8 q₀S
      (ne_zero_of_mem_unit_sphere ⟨x, hx⟩))).contDiffAt.of_le (by simp)
  have kF7 : ∀ x ∈ sphere (0 : E3) 1, ∀ᶠ y in 𝓝 x, f (-y) = f y := by
    intro x hx
    have hx0 := ne_zero_of_mem_unit_sphere (⟨x, hx⟩ : S2)
    have hc := (jd8 q₀S hx0).continuousAt
    change Tendsto (b8M q₀S) (𝓝 x) (𝓝 (b8M q₀S x)) at hc
    rw [jU x hx] at hc
    have hev := hc (heven ⟨x, hx⟩)
    filter_upwards [hev, isOpen_ne.mem_nhds hx0] with y hy hy0
    change F (b8M q₀S (-y)) = F (b8M q₀S y)
    rw [spU q₀S hy0]
    exact hy
  apply spR
    (E := E3) (by rw [finrank_euclideanSpace_fin]; exact ⟨1, rfl⟩) hs
    (fun x hx => by simpa only [mem_sphere_zero_iff_norm, norm_neg] using hx)
    hsmooth kF7
  intro x hx
  have hx0 := ne_zero_of_mem_unit_sphere (⟨x, hx⟩ : S2)
  have hfx : Qw cXW (𝓡 3) F (b8M q₀S x) := by
    rw [jU x hx]
    exact (hF ⟨x, hx⟩).mdifferentiableAt (by simp)
  have hchain : fderiv ℝ f x =
      (mfderiv cXW (𝓡 3) F (b8M q₀S x)).comp
        (mfderiv (𝓡 3) cXW (b8M q₀S) x) := by
    exact (mfderiv_eq_fderiv (f := f)).symm.trans
      (mfderiv_comp x hfx ((jd8 q₀S hx0).mdifferentiableAt (by simp)))
  have hix : Function.Injective (fderiv ℝ f x) := by
    rw [hchain, jU x hx]
    exact (hinj ⟨x, hx⟩).comp (spW q₀S hx0)
  let L : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hix)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hix))
  exact ⟨L, rfl⟩
theorem spY {a : ℝ} (ha : 0 < a)
    (F : sphere (0 : Qe ℝ (Fin 3)) 1 × ℝ → Qe ℝ (Fin 3))
    (heven : ∀ q t, t ∈ Ioo (-a) a → F (-q, t) = F (q, t)) :
    ¬ IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F
      (univ ×ˢ Ioo (-a) a) := by
  intro hlocal
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_neg_of_pos ha, ha⟩
  have hloc (q : S2) := hlocal ⟨(q, 0), ⟨mem_univ q, hzero⟩⟩
  apply spX F
    (fun q => (hloc q).contMDiffAt)
  · intro q
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (q, (0 : ℝ)) ∈ univ ×ˢ Ioo (-a) a from ⟨mem_univ q, hzero⟩)] with z hz
    exact heven z.1 z.2 hz.2
  · intro q
    exact ((hloc q).mfderivToContinuousLinearEquiv (by simp)).injective
end Poincare.Manifold
end
end
section
set_option autoImplicit true
noncomputable section
open Set Filter Metric
open scoped ContDiff Manifold Topology
namespace Poincare.Manifold
private theorem g54
    {X : Type*} [Qb X] [PreconnectedSpace X]
    {s : Set X} (hdense : Dense s)
    (hlocal : ∀ x : X, ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ s)) :
    IsPreconnected s := by
  intro u v hu hv hcover hsu hsv
  have so4 : (univ : Set X) ⊆ closure (s ∩ u) ∪ closure (s ∩ v) := by
    have hs : s ⊆ closure (s ∩ u) ∪ closure (s ∩ v) := by
      intro x hx
      rcases hcover hx with hxu | hxv
      · exact Or.inl (subset_closure ⟨hx, hxu⟩)
      · exact Or.inr (subset_closure ⟨hx, hxv⟩)
    simpa only [hdense.closure_eq, (isClosed_closure.union isClosed_closure).closure_eq]
      using closure_mono hs
  obtain ⟨x, _, hxu, hxv⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    (closure (s ∩ u)) (closure (s ∩ v)) isClosed_closure isClosed_closure
    so4
    (by obtain ⟨x, hx⟩ := hsu; exact ⟨x, mem_univ x, subset_closure hx⟩)
    (by obtain ⟨x, hx⟩ := hsv; exact ⟨x, mem_univ x, subset_closure hx⟩)
  obtain ⟨U, hU, hconn⟩ := hlocal x
  obtain ⟨a, haU, has, hau⟩ := mem_closure_iff_nhds.mp hxu U hU
  obtain ⟨b, hbU, hbs, hbv⟩ := mem_closure_iff_nhds.mp hxv U hU
  obtain ⟨z, hz, hzu, hzv⟩ := hconn u v hu hv
    (fun y hy => hcover hy.2) ⟨a, ⟨haU, has⟩, hau⟩ ⟨b, ⟨hbU, hbs⟩, hbv⟩
  exact ⟨z, hz.2, hzu, hzv⟩
variable {E H M : Type*}
  [Qa E] [Qf ℝ E]
  [Qb H] {I : Qy ℝ E H}
  [Qb M] [Qi H M] [Qo I ∞ M]
private theorem so5 (x : M) :
    ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ I.interior M) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (extChartAt_target_union_compl_range_mem_nhds_of_mem (mem_extChartAt_target (I := I) x))
  let C := ball (extChartAt I x x) r ∩ interior (range I)
  have hC : C ⊆ (extChartAt I x).target := by
    intro z hz
    exact (hball hz.1).resolve_right (not_not.mpr (interior_subset hz.2))
  let U := (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) r
  have hU : U ∈ 𝓝 x := (isOpen_extChartAt_preimage' x isOpen_ball).mem_nhds
    ⟨mem_extChartAt_source x, mem_ball_self hr⟩
  refine ⟨U, hU, ?_⟩
  have heq : U ∩ I.interior M = (extChartAt I x).symm '' C := by
    ext y
    constructor
    · rintro ⟨⟨hys, azk⟩, aB5⟩
      have bHz := (I.isInteriorPoint_iff_of_mem_atlas
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) (chart_mem_atlas H x)
        (by simpa only [extChartAt_source] using hys)).mp aB5
      exact ⟨extChartAt I x y, ⟨azk,
        (chartAt H x).interior_extend_target_subset_interior_range bHz⟩,
        (extChartAt I x).left_inv hys⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt := hC hz
      have hys := (extChartAt I x).map_target hzt
      refine ⟨⟨hys, ?_⟩, ?_⟩
      · simpa only [mem_preimage, (extChartAt I x).right_inv hzt] using hz.1
      · apply (I.isInteriorPoint_iff_of_mem_atlas
          (by simp : (∞ : WithTop ℕ∞) ≠ 0) (chart_mem_atlas H x)
          (by simpa only [extChartAt_source] using hys)).2
        change extChartAt I x ((extChartAt I x).symm z) ∈ interior (extChartAt I x).target
        rw [(extChartAt I x).right_inv hzt]
        exact (extChartAt_target_eventuallyEq_of_mem hzt).symm.mem_interior hz.2
  rw [heq]
  exact ((convex_ball _ _).inter I.convex_range.interior).isPreconnected.image
    (extChartAt I x).symm ((continuousOn_extChartAt_symm x).mono hC)
theorem so6 [ConnectedSpace M] :
    IsPathConnected (I.interior M) := by
  let : LocallyPathConnectedSpace M := jdX (I := I)
  apply (I.isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)).isConnected_iff_isPathConnected.mp
  exact ⟨(kFP (I := I)).nonempty,
    g54 (kFP (I := I))
      (so5 (I := I))⟩
end Poincare.Manifold
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qi (Qe ℝ (Fin n)) M]
  [Qi (Qe ℝ (Fin n)) N]
  [Qo (𝓡 n) ∞ M] [Qo (𝓡 n) ∞ N]
set_option backward.isDefEq.respectTransparency false in
theorem cxZ {f : M → N} {g : N → M} {x : M}
    (hf : Qn (𝓡 n) (𝓡 n) ∞ f x)
    (hbij : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    (hleft : ∀ᶠ z in 𝓝 x, g (f z) = z) :
    Qn (𝓡 n) (𝓡 n) ∞ g (f x) := by
  let c := extChartAt (𝓡 n) x
  let d := extChartAt (𝓡 n) (f x)
  let F := writtenInExtChartAt (𝓡 n) (𝓡 n) x f
  have hF : Qr ℝ ∞ F (c x) := by
    simpa [F, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp hf).2
  have hderiv : mfderiv (𝓡 n) (𝓡 n) f x = fderiv ℝ F (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [F, c]
  have bnS : Function.Bijective (fderiv ℝ F (c x)) := by
    rwa [hderiv] at hbij
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hdF : Ja F (e : Qe ℝ (Fin n) →L[ℝ]
      Qe ℝ (Fin n)) (c x) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let i := hF.localInverse hdF (by simp)
  have hi : ContDiffAt ℝ ∞ i (F (c x)) := hF.to_localInverse hdF (by simp)
  have hix : i (F (c x)) = c x := hF.localInverse_apply_image hdF (by simp)
  have hFx : F (c x) = d (f x) := by simp [F, c, d, writtenInExtChartAt]
  have hil : ∀ᶠ z in 𝓝 (c x), i (F z) = z :=
    (hF.hasStrictFDerivAt' hdF (by simp)).eventually_left_inverse
  have hc : ContinuousAt c x := continuousAt_extChartAt x
  have heq : g =ᶠ[𝓝 (f x)] fun y => c.symm (i (d y)) := by
    rw [← bVy hf hbij]
    change ∀ᶠ z in 𝓝 x, g (f z) = c.symm (i (d (f z)))
    filter_upwards [hleft, hc.tendsto.eventually hil,
      (isOpen_extChartAt_source (I := 𝓡 n) x).mem_nhds (mem_extChartAt_source x)]
      with z hz hzi hzc
    have hFz : F (c z) = d (f z) := by
      simp only [F, writtenInExtChartAt, Function.comp_apply]
      rw [c.left_inv hzc]
    rw [hz, ← hFz, hzi, c.left_inv hzc]
  have hd : Qn (𝓡 n) (𝓡 n) ∞ d (f x) := contMDiffAt_extChartAt
  have hi' : Qn (𝓡 n) (𝓡 n) ∞ i (d (f x)) := by
    rw [← hFx]
    exact hi.contMDiffAt
  have hcs : Qn (𝓡 n) (𝓡 n) ∞ c.symm (i (d (f x))) := by
    rw [← hFx, hix]
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds (mem_extChartAt_target x))
  exact (hcs.comp (f x) (hi'.comp (f x) hd)).congr_of_eventuallyEq heq
end Poincare
end
section
set_option autoImplicit true
open scoped Manifold ContDiff
universe v u
namespace Poincare.Manifold
@[instance_reducible]
def aMS (H : Type*) [Qb H]
    (M : Type u) [Qb M] [Qi H M] :
    Qi H (ULift.{v} M) :=
  emv.chartedSpace (H := H) Homeomorph.ulift.symm
variable {𝕜 E H : Type*} [Jg 𝕜] [Qa E]
  [Qf 𝕜 E] [Qb H] (I : Qy 𝕜 E H)
  (M : Type u) [Qb M] [Qi H M] [Qo I ∞ M]
theorem aTa :
    letI : Qi H (ULift.{v} M) := aMS H M
    Qo I ∞ (ULift.{v} M) := by
  let : Qi H (ULift.{v} M) := aMS H M
  exact emv.isManifold Homeomorph.ulift.symm I ∞
def bdh :
    letI : Qi H (ULift.{v} M) := aMS H M
    Jf I I (ULift.{v} M) M ∞ := by
  letI : Qi H (ULift.{v} M) := aMS H M
  exact (emv.diffeomorph Homeomorph.ulift.symm I ∞).symm
@[simp] theorem aeV9 (x : ULift.{v} M) :
    letI : Qi H (ULift.{v} M) := aMS H M
    bdh I M x = x.down := rfl
@[simp] theorem aeWa (x : M) :
    letI : Qi H (ULift.{v} M) := aMS H M
    (bdh I M).symm x = ULift.up.{v} x := rfl
end Poincare.Manifold
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
universe u v
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qi (Qe ℝ (Fin n)) M] [Qo (𝓡 n) ∞ M]
theorem nL0 {K : Set M} (hK : Jb K)
    {α : Type v} (U : α → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∃ N : ℕ, ∃ c : Fin N → α, ∃ ψ θ : Fin N → M → ℝ,
      (∀ i, Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ψ i)) ∧
      (∀ i, Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (θ i)) ∧
      (∀ i, Jh (ψ i)) ∧ (∀ i, Jh (θ i)) ∧
      (∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
      (∀ i x, 0 ≤ θ i x ∧ θ i x ≤ 1) ∧
      (∀ i, tsupport (θ i) ⊆ U (c i)) ∧
      (∀ i x, x ∈ tsupport (ψ i) → θ i =ᶠ[𝓝 x] 1) ∧
      ∀ x ∈ K, ∃ i, ψ i =ᶠ[𝓝 x] 1 := by
  classical
  have hex (x : K) : ∃ i, (x : M) ∈ U i := mem_iUnion.mp (hcover x.property)
  choose c hc using hex
  have hb (x : K) : ∃ b : SmoothBumpFunction (𝓡 n) (x : M),
      tsupport b ⊆ U (c x) := by
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n)
      (x : M)).mem_iff.mp ((hU (c x)).mem_nhds (hc x))
    exact ⟨b, hb⟩
  choose b hb using hb
  have hθ (x : K) := fCo (n := n)
    (b x).hasCompactSupport (hU (c x)) (hb x)
  choose θ djv jd3 gkv gkw bBK using hθ
  let W : K → Set M := fun x => interior {y | b x y = 1}
  have hW (x : K) : (x : M) ∈ W x :=
    mem_interior_iff_mem_nhds.mpr (b x).eventuallyEq_one
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hW ⟨x, hx⟩⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i => c (e i).val,
    fun i => b (e i).val, fun i => θ (e i).val,
    fun i => (b (e i).val).contMDiff, fun i => djv (e i).val,
    fun i => (b (e i).val).hasCompactSupport, fun i => jd3 (e i).val,
    fun i x => ⟨(b (e i).val).nonneg, (b (e i).val).le_one⟩,
    fun i => gkw (e i).val, fun i => gkv (e i).val,
    fun i => bBK (e i).val, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
  refine ⟨e.symm ⟨i, hi⟩, ?_⟩
  change ∀ᶠ y in 𝓝 x, b (e (e.symm ⟨i, hi⟩)).val y = 1
  have hei : (e (e.symm ⟨i, hi⟩)).val = i :=
    congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  rw [hei]
  exact mem_interior_iff_mem_nhds.mp hxi
omit [T3Space M] [Qo (𝓡 n) ∞ M] in
theorem spy {U : Set M} (hU : IsOpen U)
    {θ f : M → ℝ} (hθ : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) (hθU : tsupport θ ⊆ U) :
    Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => θ x * f x) := by
  intro x
  by_cases hx : x ∈ tsupport θ
  · exact hθ.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds (hθU hx)))
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_mul]
omit [T3Space M] [Qo (𝓡 n) ∞ M] in
theorem kF0 {U : Set M} (hU : IsOpen U)
    {θ f : M → ℝ} (hθ : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) (hθU : tsupport θ ⊆ U)
    (Q : ℝ) :
    Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => θ x * f x + (1 - θ x) * Q) :=
  (spy hU hθ hf hθU).add
    ((contMDiff_const.sub hθ).mul contMDiff_const)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qi (Qe ℝ (Fin n)) M] [Qo (𝓡 n) ∞ M]
theorem nL1
    (d : M → ℝ) (hd : Qj d) {u : M → ℝ}
    (hu : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    {r0 r1 R0 R1 a b ε : ℝ}
    (hr : r0 < r1) (lP : r1 < R0) (hR : R0 < R1)
    (ha : 0 < a) (_hab : a < b) (hinner : r1 + ε < a) (o9 : b < R0 - ε)
    (kF1 : Jb {x | d x ≤ r0}) (spA : Jb {x | d x ≤ R0})
    (zL : ∀ x, r0 ≤ d x → d x ≤ R1 → |u x - d x| ≤ ε) :
    ∃ f : M → ℝ, ∃ K : Set M,
      Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ Jb K ∧ f ⁻¹' Ioo a b ⊆ K ∧
      (∀ x, r1 < d x → d x < R0 → f =ᶠ[𝓝 x] u) ∧
      (∀ x, f x ∈ Ioo a b → r1 < d x ∧ d x < R0 ∧ f =ᶠ[𝓝 x] u) ∧
      IsProperMap ((Ioo a b).restrictPreimage f) := by
  obtain ⟨ψ, hψ, aeWo, jd4, spB, bbH⟩ :=
    fCo (n := n) kF1
      (isOpen_lt hd continuous_const) (fun x hx => hx.trans_lt hr)
  obtain ⟨θ, hθ, jd3, gkv, gkw, bBK⟩ :=
    fCo (n := n) spA
      (isOpen_lt hd continuous_const) (fun x hx => hx.trans_lt hR)
  let Q := b + 1
  let f : M → ℝ := fun x => θ x * (1 - ψ x) * u x + (1 - θ x) * Q
  have hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ f :=
    ((hθ.mul (contMDiff_const.sub hψ)).mul hu).add
      ((contMDiff_const.sub hθ).mul contMDiff_const)
  have hQ : b < Q := by dsimp only [Q]; linarith
  have aV4 (x : M) (hx : r1 ≤ d x) : ψ x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    exact (jd4 hxs).not_ge hx
  have nW (x : M) (hx : d x ≤ r1) : f x < a := by
    have hθx : θ x = 1 := (bBK x (hx.trans lP.le)).self_of_nhds
    have heq : f x = (1 - ψ x) * u x := by simp only [f, hθx]; ring
    rw [heq]
    by_cases hx0 : d x ≤ r0
    · have hψx : ψ x = 1 := (bbH x hx0).self_of_nhds
      simpa only [hψx, sub_self, zero_mul] using ha
    · have hx0' : r0 ≤ d x := (lt_of_not_ge hx0).le
      have he := (abs_le.mp (zL x hx0' (hx.trans (lP.le.trans hR.le)))).2
      have hub : u x < a := by linarith
      have hp := spB x
      by_cases hu0 : u x ≤ 0
      · have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) hu0
        linarith
      · have eG1 : 0 ≤ u x := (lt_of_not_ge hu0).le
        have hprod := mul_nonneg hp.1 eG1
        nlinarith
  have tW (x : M) (hx : R0 ≤ d x) : b < f x := by
    have hψx : ψ x = 0 := aV4 x (lP.le.trans hx)
    have heq : f x = θ x * u x + (1 - θ x) * Q := by simp only [f, hψx]; ring
    rw [heq]
    by_cases hxR : d x < R1
    · have he := (abs_le.mp (zL x (hr.le.trans (lP.le.trans hx)) hxR.le)).1
      have hbu : b < u x := by linarith
      have hmin : b < min (u x) Q := lt_min hbu hQ
      have hleft := mul_le_mul_of_nonneg_left (min_le_left (u x) Q) (gkw x).1
      have hright := mul_le_mul_of_nonneg_left (min_le_right (u x) Q)
        (sub_nonneg.mpr (gkw x).2)
      nlinarith
    · have hθx : θ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hxs => hxR (gkv hxs))
      simpa only [hθx, zero_mul, sub_zero, one_mul, zero_add] using hQ
  have hagree (x : M) (hx1 : r1 < d x) (hx0 : d x < R0) : f =ᶠ[𝓝 x] u := by
    have hxs : x ∉ tsupport ψ := fun hx => (jd4 hx).not_ge hx1.le
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxs, bBK x hx0.le] with y hyψ hyθ
    simp only [Pi.zero_apply] at hyψ
    simp only [Pi.one_apply] at hyθ
    simp only [f, hyψ, hyθ, sub_zero, one_mul, sub_self, zero_mul, add_zero]
  have sW (x : M) (hx : f x ∈ Ioo a b) :
      r1 < d x ∧ d x < R0 ∧ f =ᶠ[𝓝 x] u := by
    have hx1 : r1 < d x := by
      by_contra h
      have hl := nW x (le_of_not_gt h)
      linarith [hx.1]
    have hx0 : d x < R0 := by
      by_contra h
      have hh := tW x (le_of_not_gt h)
      linarith [hx.2]
    exact ⟨hx1, hx0, hagree x hx1 hx0⟩
  have aRG : f ⁻¹' Ioo a b ⊆ tsupport θ := by
    intro x hx
    by_contra hxs
    have hθx : θ x = 0 := image_eq_zero_of_notMem_tsupport hxs
    have hfx : f x = Q := by simp only [f, hθx, zero_mul, sub_zero, one_mul, zero_add]
    have hxb : f x < b := hx.2
    rw [hfx] at hxb
    linarith
  exact ⟨f, tsupport θ, hf, jd3, aRG, hagree, sW,
    Poincare.kF2 hf.continuous (Ioo a b)
      jd3 aRG⟩
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
variable {m k : ℕ} {E : Type*} [Qa E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m + k)]
  {M : Type*} [Qb M] [Qi E M] [Qo 𝓘(ℝ, E) ∞ M]
  {f : M → Fin k → ℝ}
theorem g6g
    (hf : Qs 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f) (x : M)
    (hreg : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x)) :
    ∃ d : Qp M ((Fin k → ℝ) × Qe ℝ (Fin m)),
      x ∈ d.source ∧
      Ql 𝓘(ℝ, E) 𝓘(ℝ, (Fin k → ℝ) × Qe ℝ (Fin m)) ∞ d d.source ∧
      Ql 𝓘(ℝ, (Fin k → ℝ) × Qe ℝ (Fin m)) 𝓘(ℝ, E) ∞
        d.symm d.target ∧
      ∀ y ∈ d.target, f (d.symm y) = y.1 := by
  let L : E →L[ℝ] (Fin k → ℝ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x
  have hdim : Module.finrank ℝ L.ker = m := by
    have h := (L : E →ₗ[ℝ] (Fin k → ℝ)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hreg, finrank_top, Module.finrank_pi,
      Fact.out (p := Module.finrank ℝ E = m + k)] at h
    simp only [Fintype.card_fin] at h
    omega
  let b : L.ker ≃L[ℝ] Qe ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])
  obtain ⟨e, d, hx, hd, hdi, heq⟩ :=
    so2 hf x hreg
  change E ≃L[ℝ] ((Fin k → ℝ) × L.ker) at e
  let a := e.trans ((ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)).prodCongr b)
  let D := d.trans a.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨D, ⟨hx, Set.mem_univ _⟩, ?_, ?_, ?_⟩
  · exact a.contDiff.contMDiff.comp_contMDiffOn (hd.mono inter_subset_left)
  · exact hdi.comp a.symm.contDiff.contMDiff.contMDiffOn (fun y hy => hy.2)
  · intro y hy
    have h := heq (a.symm y) hy.2
    change f (d.symm (a.symm y)) = y.1
    change f (d.symm (a.symm y)) = (e (a.symm y)).1 at h
    simpa [a] using h
def c65
    (hf : Qs 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f) (x : M)
    (hreg : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x)) :
    Qp M ((Fin k → ℝ) × Qe ℝ (Fin m)) :=
  (g6g (m := m) hf x hreg).choose
variable (hf : Qs 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f) (x : M)
  (hreg : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
theorem kGf : x ∈ (c65 (m := m) hf x hreg).source :=
  (g6g hf x hreg).choose_spec.1
theorem kGe :
    Ql 𝓘(ℝ, E) 𝓘(ℝ, (Fin k → ℝ) × Qe ℝ (Fin m)) ∞
      (c65 (m := m) hf x hreg) (c65 (m := m) hf x hreg).source :=
  (g6g hf x hreg).choose_spec.2.1
theorem nMn :
    Ql 𝓘(ℝ, (Fin k → ℝ) × Qe ℝ (Fin m)) 𝓘(ℝ, E) ∞
      (c65 (m := m) hf x hreg).symm (c65 (m := m) hf x hreg).target :=
  (g6g hf x hreg).choose_spec.2.2.1
theorem sqq {y : (Fin k → ℝ) × Qe ℝ (Fin m)}
    (hy : y ∈ (c65 (m := m) hf x hreg).target) :
    f ((c65 (m := m) hf x hreg).symm y) = y.1 :=
  (g6g hf x hreg).choose_spec.2.2.2 y hy
end Poincare.Geometry.Manifold.aEk
end
end
section
set_option autoImplicit true
open Set Filter Function
open scoped Manifold Topology ContDiff
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Poincare.Geometry.Manifold.ahV
variable {E : Type*} [Qa E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [Qb H] {I : Qy ℝ E H}
  {M : Type*} [Qb M] [Qi H M] [Qo I ∞ M]
  [I.Boundaryless]
def fCb (f : M → ℝ) (q : M) (v : Qu I q) : ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) f q v
omit [FiniteDimensional ℝ E] [Qo I ∞ M] [I.Boundaryless] in
@[simp] theorem snP (f : M → ℝ) (q : M) (v : TangentSpace I q) :
    fCb (I := I) f q v = mfderiv I 𝓘(ℝ, ℝ) f q v := rfl
omit [FiniteDimensional ℝ E] in
theorem kFj {f : M → ℝ}
    (hf : Qs I 𝓘(ℝ, ℝ) ∞ f) (z : M) {y : E}
    (hy : y ∈ (extChartAt I z).target) :
    Qr ℝ ∞ (f ∘ (extChartAt I z).symm) y := by
  have hsymm : Qn 𝓘(ℝ, E) I ∞ (extChartAt I z).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target (I := I) z).mem_nhds hy)
  exact contMDiffAt_iff_contDiffAt.mp
    (ContMDiffAt.comp y (hf ((extChartAt I z).symm y)) hsymm)
omit [FiniteDimensional ℝ E] in
theorem nLh {f : M → ℝ}
    (hf : Qs I 𝓘(ℝ, ℝ) ∞ f) (z : M) :
    Qd ℝ ∞ (f ∘ (extChartAt I z).symm) (extChartAt I z).target :=
  fun _ hy => (kFj hf z hy).contDiffWithinAt
omit [FiniteDimensional ℝ E] [Qo I ∞ M] in
theorem kFh {f : M → ℝ}
    (hf : Qs I 𝓘(ℝ, ℝ) ∞ f) (y : M) :
    Ja (f ∘ (extChartAt I y).symm) (mfderiv I 𝓘(ℝ, ℝ) f y)
      (extChartAt I y y) := by
  have hmd : Qw I 𝓘(ℝ, ℝ) f y :=
    (hf y).mdifferentiableAt (by simp)
  have h := hmd.hasMFDerivAt.2
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h
  have hfun : writtenInExtChartAt I 𝓘(ℝ, ℝ) y f
      = f ∘ (extChartAt I y).symm := by
    simp [writtenInExtChartAt]
  rwa [hfun] at h
theorem fCc
    {f : M → ℝ} (hf : Qs I 𝓘(ℝ, ℝ) ∞ f) (y : M)
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    ∃ G : Qp E E,
      G.source ⊆ (extChartAt I y).target ∧
      extChartAt I y y ∈ G.source ∧
      G (extChartAt I y y) = extChartAt I y y ∧
      Qd ℝ ∞ G G.source ∧ Qd ℝ ∞ G.symm G.target ∧
      ∀ v ∈ G.target, f ((extChartAt I y).symm (G.symm v))
        = f y + fCb (I := I) f y (v - extChartAt I y y) := by
  obtain ⟨G, h1, h2, h3, h4, h5, h6⟩ :=
    snI
      (isOpen_extChartAt_target (I := I) y)
      (nLh hf y)
      (mem_extChartAt_target (I := I) y)
      (kFh hf y) hdf
  refine ⟨G, h1, h2, h3, h4, h5, fun v hv => ?_⟩
  have h := h6 v hv
  rw [Function.comp_apply, Function.comp_apply, extChartAt_to_inv] at h
  rw [snP]
  exact h
end Poincare.Geometry.Manifold.ahV
end
end
section
set_option autoImplicit true
open MeasureTheory Set Function
open scoped ContDiff Manifold Topology
noncomputable section
namespace Poincare.Manifold
open Poincare.Analysis
variable {E : Type*} [Qa E] [Qf ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [Qb M]
  [Qi E M] [Qo 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SecondCountableTopology M]
theorem squ
    {f : M → ℝ} (hf : Qs 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (aqb : volume (f '' {x | ¬ Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)}) = 0) :
    Dense {c : ℝ | ∀ x, f x = c → Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)} := by
  let C : Set ℝ := f '' {x | ¬ Function.Surjective
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)}
  have hC : Dense Cᶜ := sqv volume aqb
  have l7 :
      {c : ℝ | ∀ x, f x = c → Function.Surjective
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)} = Cᶜ := by
    ext c
    constructor
    · intro hc ⟨x, hx, hfx⟩
      exact hx (hc x hfx)
    · intro hc x hfx
      by_contra hns
      exact hc ⟨x, hns, hfx⟩
  rw [l7]
  exact hC
theorem sqw
    {f : M → ℝ} (hf : Qs 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (aqb : volume (f '' {x | ¬ Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)}) = 0)
    {I : Set ℝ} (hI : IsOpen I) (hIn : I.Nonempty) :
    ∃ c ∈ I, ∀ x, f x = c → Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) := by
  rcases (dense_iff_inter_open.mp
    (squ hf aqb) I hI hIn) with
    ⟨c, hcI, hc⟩
  exact ⟨c, hcI, hc⟩
end Poincare.Manifold
end
end
section
set_option autoImplicit true
open scoped Manifold ContDiff
universe u
namespace Poincare.Manifold
@[instance_reducible]
noncomputable def emu (H : Type*) [Qb H]
    (M : Type u) [Qb M] [T0Space M] [SecondCountableTopology M]
    [Qi H M] :
    letI : Small.{0} M := Poincare.Topology.SecondCountable.small M
    Qi H (Shrink.{0} M) := by
  letI : Small.{0} M := Poincare.Topology.SecondCountable.small M
  exact emv.chartedSpace (H := H)
    (Poincare.Topology.SecondCountable.bBI M)
variable {𝕜 E H : Type*} [Jg 𝕜] [Qa E]
  [Qf 𝕜 E] [Qb H] (I : Qy 𝕜 E H)
  (M : Type u) [Qb M] [T0Space M] [SecondCountableTopology M]
  [Qi H M] [Qo I ∞ M]
theorem gkr :
    letI : Small.{0} M := Poincare.Topology.SecondCountable.small M
    letI := emu H M
    Qo I ∞ (Shrink.{0} M) := by
  let : Small.{0} M := Poincare.Topology.SecondCountable.small M
  let := emu H M
  exact emv.isManifold
    (Poincare.Topology.SecondCountable.bBI M) I ∞
noncomputable def buK :
    letI : Small.{0} M := Poincare.Topology.SecondCountable.small M
    letI := emu H M
    Jf I I M (Shrink.{0} M) ∞ := by
  letI : Small.{0} M := Poincare.Topology.SecondCountable.small M
  letI := emu H M
  exact emv.diffeomorph
    (Poincare.Topology.SecondCountable.bBI M) I ∞
end Poincare.Manifold
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
variable {m : ℕ} {M : Type*} [Qb M]
  [Qi (Qe ℝ (Fin (m + 1))) M]
  {K : Set M}
  [Qi (EuclideanHalfSpace (m + 1)) K]
private theorem so9
    (h : _root_.Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞
      (Subtype.val : K → M)) (x : K) :
    ∃ (φ : Qp K (EuclideanHalfSpace (m + 1)))
      (ψ : Qp M (Qe ℝ (Fin (m + 1))))
      (A : Qe ℝ (Fin (m + 1)) ≃L[ℝ]
        Qe ℝ (Fin (m + 1))),
      x ∈ φ.source ∧ (x : M) ∈ ψ.source ∧
      φ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ K ∧
      φ.source ⊆ Subtype.val ⁻¹' ψ.source ∧
      EqOn (ψ ∘ Subtype.val) (A ∘ (𝓡∂ (m + 1)) ∘ φ) φ.source := by
  have hi := h.isImmersion.isImmersionAt x
  let L : Qe ℝ (Fin (m + 1)) →ₗ[ℝ]
      Qe ℝ (Fin (m + 1)) :=
    hi.equiv.toLinearMap.comp (LinearMap.inl ℝ _ _)
  have hL : Function.Injective L := by
    intro u v huv
    exact congrArg Prod.fst (hi.equiv.injective huv)
  let A := (LinearEquiv.ofBijective L
    ⟨hL, LinearMap.injective_iff_surjective.mp hL⟩).toContinuousLinearEquiv
  refine ⟨hi.domChart, hi.codChart, A, hi.mem_domChart_source,
    hi.mem_codChart_source, hi.domChart_mem_maximalAtlas,
    hi.source_subset_preimage_source, ?_⟩
  intro y hy
  have hz := hi.writtenInCharts
    ((hi.domChart.extend (𝓡∂ (m + 1))).map_source (by
      simpa only [OpenPartialHomeomorph.extend_source] using hy))
  dsimp only [Function.comp_apply] at hz
  rw [hi.domChart.extend_left_inv hy] at hz
  exact hz
theorem so8
    (h : _root_.Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞
      (Subtype.val : K → M)) :
    Subtype.val '' (𝓡∂ (m + 1)).interior K = interior K := by
  have hpoint (x : K) :
      (𝓡∂ (m + 1)).IsInteriorPoint x ↔ (x : M) ∈ interior K := by
    obtain ⟨φ, ψ, A, hxφ, hxψ, hφ, hsource, jU⟩ := so9 h x
    have beQ : ψ x = A ((φ.extend (𝓡∂ (m + 1))) x) := jU hxφ
    have himage : A '' (φ.extend (𝓡∂ (m + 1))).target =
        ψ '' (Subtype.val '' φ.source) := by
      rw [φ.extend_target_eq_image_source]
      simp only [image_image]
      apply image_congr
      intro y hy
      exact (jU hy).symm
    rw [ModelWithCorners.nLb
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) hφ hxφ,
      mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
    constructor
    · intro ht
      have ha := A.toHomeomorph.isOpenMap.image_mem_nhds ht
      simp only [ContinuousLinearEquiv.coe_toHomeomorph] at ha
      rw [himage, ← beQ] at ha
      have hb := ψ.symm.image_mem_nhds (ψ.map_source hxψ) ha
      rw [ψ.left_inv hxψ] at hb
      apply mem_of_superset hb
      rintro y ⟨z, ⟨w, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      rw [ψ.left_inv (hsource hv)]
      exact v.property
    · intro hxK
      have hs : Subtype.val '' φ.source ∈ 𝓝 (x : M) := by
        have hs := image_mem_map (m := (Subtype.val : K → M))
          (φ.open_source.mem_nhds hxφ)
        rw [h.isEmbedding.map_nhds_of_mem x (by simpa only [Subtype.range_coe] using hxK)]
          at hs
        exact hs
      have ha := A.symm.toHomeomorph.isOpenMap.image_mem_nhds (ψ.image_mem_nhds hxψ hs)
      simp only [ContinuousLinearEquiv.coe_toHomeomorph] at ha
      rw [beQ, A.symm_apply_apply] at ha
      simpa only [← himage, image_image, Function.comp_def, A.symm_apply_apply,
        image_id'] using ha
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hpoint y).mp hy
  · intro hx
    exact ⟨⟨x, interior_subset hx⟩, (hpoint ⟨x, interior_subset hx⟩).mpr hx, rfl⟩
end Poincare.Manifold
end
section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open Poincare.Analysis Set Function
open scoped Topology ContDiff Manifold
namespace Poincare.Manifold
variable {E : Type*} [Qa E] [Qf ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [Qb M] [Qi E M]
  [Qo 𝓘(ℝ, E) ∞ M]
theorem kFR {f : M → ℝ}
    (hf : Qs 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (a : M)
    (hreg : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f a)) :
    let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f a
    ∃ e : Qp M (ℝ × L.ker),
      a ∈ e.source ∧ e a = (f a, 0) ∧
      Ql 𝓘(ℝ, E) 𝓘(ℝ, ℝ × L.ker) ∞ e e.source ∧
      Ql 𝓘(ℝ, ℝ × L.ker) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      (∀ x ∈ e.source, (e x).1 = f x) ∧
      ∀ c : ℝ, e '' (e.source ∩ {x | c ≤ f x}) = e.target ∩ {y | c ≤ y.1} := by
  dsimp only
  let φ := chartAt E a
  let g : E → ℝ := f ∘ φ.symm
  have hg : Qd ℝ ∞ g φ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)))).contDiffOn
  have hder : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f a = fderiv ℝ g (φ a) := by
    rw [(hf.mdifferentiable (by simp) a).mfderiv]
    simp [writtenInExtChartAt, extChartAt, g, φ, fderivWithin_univ, chartAt_self_eq]
  rw [hder] at hreg ⊢
  obtain ⟨e0, ha0, heV, spa, he0, spb, g55, aeWm⟩ :=
    kFi φ.open_target hg
      (φ.map_source (mem_chart_source E a)) hreg
  let e := φ.trans e0
  have hea : a ∈ e.source := ⟨mem_chart_source E a, ha0⟩
  have c63 : ∀ x ∈ e.source, (e x).1 = f x := by
    intro x hx
    change (e0 (φ x)).1 = f x
    rw [g55 (φ x) (show φ x ∈ e0.source from hx.2)]
    change f (φ.symm (φ x)) = f x
    rw [φ.left_inv hx.1]
  refine ⟨e, hea, ?_, ?_, ?_, c63, ?_⟩
  · change e0 (φ a) = (f a, 0)
    simpa [g, φ] using spa
  · exact he0.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, E))).mono (fun x hx => hx.1))
      (fun x hx => hx.2)
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))).comp
      (spb.contMDiffOn.mono (fun y hy => hy.1)) (fun y hy => hy.2)
  · intro c
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hcx⟩, rfl⟩
      exact ⟨e.map_source hx, by simpa [c63 x hx] using hcx⟩
    · rintro ⟨hy, hcy⟩
      refine ⟨e.symm y, ⟨e.map_target hy, ?_⟩, e.right_inv hy⟩
      change c ≤ f (e.symm y)
      rw [← c63 _ (e.map_target hy), e.right_inv hy]
      exact hcy
theorem spd {f : M → ℝ}
    (hf : Qs 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    (hc : ∀ x, f x = c → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)) :
    frontier {x | c ≤ f x} = {x | f x = c} := by
  apply Subset.antisymm
  · intro x hx
    exact (frontier_le_subset_eq continuous_const hf.continuous hx).symm
  · intro x hx
    obtain ⟨e, hxe, hea, he, hei, hef, dLY⟩ :=
      kFR hf x (hc x hx)
    have himg := OpenPartialHomeomorph.IsImage.of_image_eq (dLY c)
    apply (himg.frontier.apply_mem_iff hxe).mp
    let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
    have kF : {y : ℝ × L.ker | c ≤ y.1} = Ici c ×ˢ univ := by
      ext y
      simp
    rw [kF, frontier_prod_univ_eq, frontier_Ici]
    exact ⟨by simpa [hea] using hx, mem_univ _⟩
end Poincare.Manifold
end
section
open Set
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
variable {𝕜 : Type*} [Jg 𝕜]
  {E F G : Type*}
  [Qa E] [Qf 𝕜 E]
  [Qa F] [Qf 𝕜 F]
  [Qa G] [Qf 𝕜 G]
  {M N : Type*} [Qb M] [Qi E M]
  [Qb N] [Qi G N] {n : ℕ∞ω}
  [Qo 𝓘(𝕜, E) n M] [Qo 𝓘(𝕜, G) n N]
theorem sp0 (e : Qp (M × F) N)
    (he : Ql (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n e e.source)
    (hi : Ql 𝓘(𝕜, G) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n e.symm e.target)
    (L : (E × F) ≃L[𝕜] G) (f : M → F)
    (hf : Qs 𝓘(𝕜, E) 𝓘(𝕜, F) n f)
    (hsource : ∀ x : M, (x, f x) ∈ e.source) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n (fun x => e (x, f x)) := by
  let h : (M × F) ≃ₜ (M × F) :=
    { toFun := fun z => (z.1, z.2 + f z.1)
      invFun := fun z => (z.1, z.2 - f z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.add (hf.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub (hf.continuous.comp continuous_fst)) }
  have hh : Qs (𝓘(𝕜, E).prod 𝓘(𝕜, F))
      (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n h :=
    contMDiff_fst.prodMk (contDiff_add.contMDiff.comp
      (contMDiff_snd.prodMk_space (hf.comp contMDiff_fst)))
  have hh' : Qs (𝓘(𝕜, E).prod 𝓘(𝕜, F))
      (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n h.symm :=
    contMDiff_fst.prodMk ((contDiff_fst.sub contDiff_snd).contMDiff.comp
      (contMDiff_snd.prodMk_space (hf.comp contMDiff_fst)))
  let d := h.toOpenPartialHomeomorph.trans e
  have hd : Ql (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n d d.source :=
    he.comp hh.contMDiffOn (fun z hz => hz.2)
  have hd' : Ql 𝓘(𝕜, G) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n d.symm d.target :=
    hh'.comp_contMDiffOn (hi.mono (fun z hz => hz.1))
  have hzero (x : M) : (x, (0 : F)) ∈ d.source := by
    refine ⟨mem_univ _, ?_⟩
    change (x, 0 + f x) ∈ e.source
    simpa only [zero_add] using hsource x
  have sO := d.jea hd hd' L 0 hzero
  change Manifold.IsSmoothEmbedding _ _ n (fun x => e (x, 0 + f x)) at sO
  simpa only [zero_add] using sO
end OpenPartialHomeomorph
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open Set Filter
namespace Poincare.Manifold.VectorField
variable {E : Type*} [Qa E] [Qf ℝ E] [Qq E]
  {H : Type*} [Qb H] {I : Qy ℝ E H}
  {M : Type*} [Qb M] [Qi H M] [Qo I ∞ M]
  [I.Boundaryless]
theorem jed
    (X Y : (x : M) → Qu I x)
    {f : M → ℝ} (p : M) (hf : Qn I 𝓘(ℝ, ℝ) ∞ f p)
    (hX : Qw I (I.prod 𝓘(ℝ, E)) (fun x ↦ (⟨x, X x⟩ : Jc I M)) p)
    (hY : Qw I (I.prod 𝓘(ℝ, E)) (fun x ↦ (⟨x, Y x⟩ : Jc I M)) p) :
    mvfderiv I f p (VectorField.mlieBracket I X Y p) =
      mvfderiv I (fun q ↦ mvfderiv I f q (Y q)) p (X p) -
        mvfderiv I (fun q ↦ mvfderiv I f q (X q)) p (Y p) := by
  have : Qo I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hpe : (extChartAt I p).symm (extChartAt I p p) = p :=
    (extChartAt I p).left_inv (mem_extChartAt_source p)
  have hmem : extChartAt I p p ∈ (extChartAt I p).target := mem_extChartAt_target p
  have htopen : IsOpen (extChartAt I p).target := isOpen_extChartAt_target p
  let g : E → ℝ := f ∘ (extChartAt I p).symm
  let V : E → E := VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X
  let W : E → E := VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Y
  have nMe : ∀ᶠ q in 𝓝 p, Qw I 𝓘(ℝ, ℝ) f q := by
    have hfinite : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p := hf.of_le (by simp)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hfinite).mono
      fun q hq ↦ hq.mdifferentiableAt one_ne_zero
  have hgC : Qr ℝ ∞ g (extChartAt I p p) := by
    have hsymm : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm
        (Set.range I) (extChartAt I p p) := contMDiffWithinAt_extChartAt_symm_range p hmem
    have hcd : ContDiffWithinAt ℝ ∞ (f ∘ (extChartAt I p).symm)
        (Set.range I) (extChartAt I p p) :=
      (hf.comp_contMDiffWithinAt_of_eq hsymm hpe).contDiffWithinAt
    rwa [I.range_eq_univ, contDiffWithinAt_univ] at hcd
  have hdiff (Z : (x : M) → Qu I x)
      (hZ : Qw I (I.prod 𝓘(ℝ, E))
        (fun x ↦ (⟨x, Z x⟩ : Jc I M)) p) :
      Qv ℝ
        (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z) (extChartAt I p p) := by
    have h := hZ.mdifferentiableWithinAt (s := Set.univ)
      |>.differentiableWithinAt_mpullbackWithin_vectorField
    rw [Set.preimage_univ, Set.univ_inter, I.range_eq_univ, differentiableWithinAt_univ,
      VectorField.mpullbackWithin_univ] at h
    exact h
  have hLHS : mfderiv I 𝓘(ℝ, ℝ) f p (VectorField.mlieBracket I X Y p) =
      fderiv ℝ g (extChartAt I p p) (VectorField.lieBracket ℝ V W (extChartAt I p p)) := by
    have hact := kGd (h := f) (p := p) (z := extChartAt I p p)
      hmem (by rw [hpe]; exact nMe.self_of_nhds) (VectorField.mlieBracket I X Y)
    rw [hpe] at hact
    rw [← hact]
    congr 1
    rw [VectorField.mpullback_mlieBracket
        (hpe.symm ▸ hX) (hpe.symm ▸ hY)
        ((contMDiffOn_extChartAt_symm p).contMDiffAt (htopen.mem_nhds hmem)) le_rfl,
      ← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ]
  have hEA (Z : (x : M) → Qu I x) :
      (fun q ↦ mfderiv I 𝓘(ℝ, ℝ) f q (Z q)) ∘ (extChartAt I p).symm
        =ᶠ[𝓝 (extChartAt I p p)]
      (fun z ↦ fderiv ℝ g z
        (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z z)) := by
    have hsymm := ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      (htopen.mem_nhds hmem)).continuousAt
    rw [ContinuousAt, hpe] at hsymm
    filter_upwards [htopen.mem_nhds hmem, hsymm.eventually nMe] with z hz hzf
    exact (kGd hz hzf Z).symm
  have hterm (Z₁ Z₂ : (x : M) → Qu I x)
      (hZ₂ : Qw I (I.prod 𝓘(ℝ, E))
        (fun x ↦ (⟨x, Z₂ x⟩ : Jc I M)) p) :
      mfderiv I 𝓘(ℝ, ℝ) (fun q ↦ mfderiv I 𝓘(ℝ, ℝ) f q (Z₂ q)) p (Z₁ p) =
        fderiv ℝ (fun z ↦ fderiv ℝ g z
          (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z₂ z))
          (extChartAt I p p)
          (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z₁ (extChartAt I p p)) := by
    have sp8 : Qv ℝ
        (fun z ↦ fderiv ℝ g z
          (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z₂ z))
        (extChartAt I p p) := by
      have hfd : Qv ℝ (fun z ↦ fderiv ℝ g z) (extChartAt I p p) :=
        (hgC.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
      exact hfd.clm_apply (hdiff Z₂ hZ₂)
    have sp9 : Qw I 𝓘(ℝ, ℝ)
        (fun q ↦ mfderiv I 𝓘(ℝ, ℝ) f q (Z₂ q)) p := by
      have sqa : Qv ℝ
          ((fun q ↦ mfderiv I 𝓘(ℝ, ℝ) f q (Z₂ q)) ∘ (extChartAt I p).symm)
          (extChartAt I p p) := sp8.congr_of_eventuallyEq (hEA Z₂)
      have sqb : Qw 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          ((fun q ↦ mfderiv I 𝓘(ℝ, ℝ) f q (Z₂ q)) ∘ (extChartAt I p).symm)
          (extChartAt I p p) := sqa.mdifferentiableAt
      have lC : Qw I 𝓘(ℝ, E) (extChartAt I p) p :=
        mdifferentiableAt_extChartAt (mem_chart_source H p)
      have hcong : ((fun q ↦ mfderiv I 𝓘(ℝ, ℝ) f q (Z₂ q)) ∘ (extChartAt I p).symm)
          ∘ (extChartAt I p) =ᶠ[𝓝 p] (fun q ↦ mfderiv I 𝓘(ℝ, ℝ) f q (Z₂ q)) := by
        filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)]
          with q hq
        show mfderiv I 𝓘(ℝ, ℝ) f ((extChartAt I p).symm (extChartAt I p q))
            (Z₂ ((extChartAt I p).symm (extChartAt I p q))) =
          mfderiv I 𝓘(ℝ, ℝ) f q (Z₂ q)
        rw [(extChartAt I p).left_inv hq]
      exact (sqb.comp p lC).congr_of_eventuallyEq hcong.symm
    have hact := kGd
      (h := fun q ↦ mfderiv I 𝓘(ℝ, ℝ) f q (Z₂ q))
      (p := p) (z := extChartAt I p p) hmem (by rw [hpe]; exact sp9) Z₁
    rw [hpe] at hact
    rw [← hact, (hEA Z₂).fderiv_eq]
  change (mfderiv I 𝓘(ℝ, ℝ) f p (VectorField.mlieBracket I X Y p) : ℝ) =
    @Sub.sub ℝ _
      (mfderiv I 𝓘(ℝ, ℝ) (fun q ↦ (mfderiv I 𝓘(ℝ, ℝ) f q (Y q) : ℝ)) p (X p))
      (mfderiv I 𝓘(ℝ, ℝ) (fun q ↦ (mfderiv I 𝓘(ℝ, ℝ) f q (X q) : ℝ)) p (Y p))
  rw [hLHS, hterm X Y hY, hterm Y X hX]
  exact VectorField.fderiv_apply_lieBracket (n := ∞) hgC
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    (hdiff Y hY) (hdiff X hX)
theorem sqc
    (X Y : (x : M) → Qu I x)
    {f : M → ℝ} (hf : Qs I 𝓘(ℝ, ℝ) ∞ f) (p : M)
    (hX : Qw I (I.prod 𝓘(ℝ, E)) (fun x ↦ (⟨x, X x⟩ : Jc I M)) p)
    (hY : Qw I (I.prod 𝓘(ℝ, E)) (fun x ↦ (⟨x, Y x⟩ : Jc I M)) p) :
    mvfderiv I f p (VectorField.mlieBracket I X Y p) =
      mvfderiv I (fun q ↦ mvfderiv I f q (Y q)) p (X p) -
        mvfderiv I (fun q ↦ mvfderiv I f q (X q)) p (Y p) :=
  jed X Y p (hf p) hX hY
end Poincare.Manifold.VectorField
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle VectorField
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold.VectorField
section Coordinates
variable {E H M : Type*} [Qa E] [Qf ℝ E]
  [Qb H] {I : Qy ℝ E H}
  [Qb M] [Qi H M] [Qo I ∞ M]
private theorem nMf
    (V : (q : M) → Qu I q) (p : M)
    (hV : Qn I I.tangent ∞ (T% V) p) :
    Qn I 𝓘(ℝ, E) ∞
      (fun q => mfderiv I 𝓘(ℝ, E) (extChartAt I p) q (V q)) p := by
  have hc : Qn I 𝓘(ℝ, E) ∞ (extChartAt I p) p :=
    contMDiffAt_extChartAt
  have hd := (hc.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hV hc
  have h := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).contMDiffAt.comp _ hd
  exact h
private theorem nMg
    (V W : (q : M) → Qu I q) (p : M)
    (hV : Qn I I.tangent ∞ (T% V) p)
    (hW : Qn I I.tangent ∞ (T% W) p) :
    mlieBracket I V W p =
      (show E from mfderiv I 𝓘(ℝ, E)
        (fun q => mfderiv I 𝓘(ℝ, E) (extChartAt I p) q (W q)) p (V p)) -
      (show E from mfderiv I 𝓘(ℝ, E)
        (fun q => mfderiv I 𝓘(ℝ, E) (extChartAt I p) q (V q)) p (W p)) := by
  let φ := extChartAt I p
  have jU (Z : (q : M) → Qu I q)
      (hZ : Qn I I.tangent ∞ (T% Z) p) :
      fderivWithin ℝ (mpullbackWithin 𝓘(ℝ, E) I φ.symm Z (range I))
          (range I) (φ p) =
        mfderiv I 𝓘(ℝ, E) (fun q => mfderiv I 𝓘(ℝ, E) φ q (Z q)) p := by
    let zc : M → E := fun q => mfderiv I 𝓘(ℝ, E) φ q (Z q)
    have heq : (zc ∘ φ.symm) =ᶠ[𝓝[range I] (φ p)]
        mpullbackWithin 𝓘(ℝ, E) I φ.symm Z (range I) := by
      filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) p] with y hy
      dsimp [zc, Function.comp_def, mpullbackWithin]
      have hi := isInvertible_mfderivWithin_extChartAt_symm (I := I) hy
      have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) hy
      have hid := congrArg (fun L => L
        ((mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) y).inverse (Z (φ.symm y)))) hinv
      dsimp only [φ] at hid ⊢
      change (mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm y))
        ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) y)
          ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) y).inverse
            (Z ((extChartAt I p).symm y)))) = _ at hid
      rw [hi.self_apply_inverse] at hid
      simpa only [ContinuousLinearMap.comp_apply, hi.self_apply_inverse,
        ContinuousLinearMap.id_apply] using! hid
    have hs := (nMf Z p hZ).mdifferentiableAt (by simp)
    rw [mfderiv, if_pos hs]
    have emC : (zc ∘ φ.symm) (φ p) =
        mpullbackWithin 𝓘(ℝ, E) I φ.symm Z (range I) (φ p) := by
      exact heq.eq_of_nhdsWithin (mem_range_self (chartAt H p p))
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp] using (heq.fderivWithin_eq emC).symm
  simp only [mlieBracket, mlieBracketWithin_apply, preimage_univ, univ_inter,
    mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id,
    lieBracketWithin]
  rw [jU W hW, jU V hV]
  simp only [mpullbackWithin,
    mfderivWithin_extChartAt_symm_inverse_apply]
  dsimp only [TangentSpace] at *
  simp only [φ, ContinuousLinearMap.id_apply]
  have hp : (extChartAt I p).symm (extChartAt I p p) = p :=
    (extChartAt I p).left_inv (mem_extChartAt_source p)
  rw [hp]
end Coordinates
section Product
variable {E H M E' H' N : Type*}
  [Qa E] [Qf ℝ E]
  [Qa E'] [Qf ℝ E']
  [Qb H] {I : Qy ℝ E H}
  [Qb H'] {J : Qy ℝ E' H'}
  [Qb M] [Qi H M] [Qo I ∞ M]
  [Qb N] [Qi H' N] [Qo J ∞ N]
theorem nMh
    (A : (t : M) → Qu I t)
    (W V : (t : M) → (x : N) → Qu J x) (p : M × N)
    (hX : Qn (I.prod J) (I.prod J).tangent ∞
      (fun q : M × N => (⟨q, (A q.1, W q.1 q.2)⟩ : Jc (I.prod J) (M × N))) p)
    (hY : Qn (I.prod J) (I.prod J).tangent ∞
      (fun q : M × N => (⟨q, (0, V q.1 q.2)⟩ : Jc (I.prod J) (M × N))) p) :
    (mlieBracket (I.prod J)
      (fun q : M × N => (A q.1, W q.1 q.2))
      (fun q : M × N => (0, V q.1 q.2)) p).2 =
      (show E' from mfderiv I 𝓘(ℝ, E')
        (fun s : M => (show E' from V s p.2)) p.1 (A p.1)) +
      (show E' from mlieBracket J (W p.1) (V p.1) p.2) := by
  let X : (q : M × N) → Qu (I.prod J) q := fun q => (A q.1, W q.1 q.2)
  let Y : (q : M × N) → Qu (I.prod J) q := fun q => (0, V q.1 q.2)
  let coord (Z : (q : M × N) → Qu (I.prod J) q) : M × N → E × E' :=
    fun q => mfderiv (I.prod J) 𝓘(ℝ, E × E') (extChartAt (I.prod J) p) q (Z q)
  let sc (Z : (q : M × N) → Qu (I.prod J) q) : M × N → E' :=
    fun q => mfderiv J 𝓘(ℝ, E') (extChartAt J p.2) q.2 (Z q).2
  have r8 (Z : (q : M × N) → Qu (I.prod J) q)
      (hZ : Qn (I.prod J) (I.prod J).tangent ∞ (T% Z) p) :
      Qn (I.prod J) 𝓘(ℝ, E') ∞ (sc Z) p ∧
      ∀ w : Qu (I.prod J) p,
        (mfderiv (I.prod J) 𝓘(ℝ, E × E') (coord Z) p w).2 =
          mfderiv (I.prod J) 𝓘(ℝ, E') (sc Z) p w := by
    have hc : Qn (I.prod J) 𝓘(ℝ, E × E') ∞ (coord Z) p :=
      nMf Z p hZ
    have hs := (ContinuousLinearMap.snd ℝ E E').contDiff.contMDiff.contMDiffAt.comp p hc
    have heq : (fun q => (coord Z q).2) =ᶠ[𝓝 p] sc Z :=
      sqd Z p
    refine ⟨hs.congr_of_eventuallyEq heq.symm, ?_⟩
    intro w
    have hd := mfderiv_comp_apply (x := p)
      (ContinuousLinearMap.snd ℝ E E').differentiableAt.mdifferentiableAt
      (hc.mdifferentiableAt (by simp)) w
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hd
    change mfderiv (I.prod J) 𝓘(ℝ, E') (fun q => (coord Z q).2) p w =
      (mfderiv (I.prod J) 𝓘(ℝ, E × E') (coord Z) p w).2 at hd
    rw [heq.mfderiv_eq] at hd
    exact hd.symm
  have hZX := r8 X hX
  have hZY := r8 Y hY
  have hprod := congrArg (fun w : Qu (I.prod J) p => w.2)
    (nMg X Y p hX hY)
  change (mlieBracket (I.prod J) X Y p).2 =
    (mfderiv (I.prod J) 𝓘(ℝ, E × E') (coord Y) p (X p)).2 -
      (mfderiv (I.prod J) 𝓘(ℝ, E × E') (coord X) p (Y p)).2 at hprod
  rw [hZY.2, hZX.2] at hprod
  have jee := mfderiv_prod_eq_add_apply (p := p)
    (hZY.1.mdifferentiableAt (by simp)) (v := X p)
  have sqe := mfderiv_prod_eq_add_apply (p := p)
    (hZX.1.mdifferentiableAt (by simp)) (v := Y p)
  have sqg : (fun s : M => sc Y (s, p.2)) =
      (fun s : M => (show E' from V s p.2)) := by
    funext s
    dsimp only [sc, Y]
    rw [mfderiv_extChartAt_self]
    rfl
  rw [sqg] at jee
  have nMi := (contMDiff_equivTangentBundleProd
    (I := I) (M := M) (I' := J) (M' := N) (n := ∞)).snd
  have hWt : Qn J J.tangent ∞ (T% (W p.1)) p.2 := by
    exact (nMi.contMDiffAt.comp p hX).comp p.2
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hVt : Qn J J.tangent ∞ (T% (V p.1)) p.2 := by
    exact (nMi.contMDiffAt.comp p hY).comp p.2
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have ag1 := nMg (W p.1) (V p.1) p.2 hWt hVt
  rw [hprod, jee, sqe, ag1]
  dsimp only [X, Y, sc]
  rw [map_zero, zero_add]
  dsimp only [TangentSpace]
  abel
end Product
end Poincare.Manifold.VectorField
end
section
open Set Filter Metric
open scoped Topology ContDiff Pointwise
namespace PoincareMT.bcx
variable {E F : Type*} [Qa E] [Qf ℝ E]
  [Qa F] [Qf ℝ F] {x₀ : E}
private theorem ioX {ρ : ℝ} (hρ : 0 < ρ) :
    Jd ℝ (closedBall x₀ ρ) := by
  apply uniqueDiffOn_convex (convex_closedBall x₀ ρ)
  rw [interior_closedBall x₀ hρ.ne']
  exact ⟨x₀, by simpa using hρ⟩
theorem fSK
    {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ × E → F)
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall x₀ ρ))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ ball x₀ ρ) (r : ℕ) :
    iteratedFDeriv ℝ r (fun y => f (t, y)) x =
      (iteratedFDerivWithin ℝ r f (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let a : ℝ × E := (t, 0)
  let ι : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let S : Set (ℝ × E) := Iic (-t) ×ˢ closedBall x₀ ρ
  have hball := ioX (x₀ := x₀) hρ
  have hS : Jd ℝ S := (uniqueDiffOn_Iic (-t)).prod hball
  have hpre : ι ⁻¹' S = closedBall x₀ ρ := by
    ext y
    simp [ι, S, neg_nonneg.mpr ht]
  have hshift : Qd ℝ ∞ (fun z : ℝ × E => f (a + z)) S := by
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    refine ⟨?_, by simpa [a] using hz.2⟩
    change t + z.1 ≤ 0
    have cuF : z.1 ≤ -t := hz.1
    linarith
  have hιx : ι x ∈ S := by
    exact ⟨neg_nonneg.mpr ht, ball_subset_closedBall hx⟩
  have hr : (r : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)
  have hcomp := ι.iteratedFDerivWithin_comp_right hshift hS
    (hpre ▸ hball) hιx hr
  have hset : a +ᵥ S = Iic 0 ×ˢ closedBall x₀ ρ := by
    ext z
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [S, a, mem_prod, mem_Iic, Prod.fst_add, Prod.fst_neg,
      Prod.snd_add, Prod.snd_neg, neg_zero, zero_add, vadd_eq_add]
    constructor <;> intro hz <;> exact ⟨by linarith [hz.1], hz.2⟩
  have sO : Qd ℝ ∞ (fun y => f (t, y)) (closedBall x₀ ρ) := by
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)
  have lHG := sO.contDiffAt
    (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
  rw [hpre] at hcomp
  rw [iteratedFDerivWithin_comp_add_left, hset] at hcomp
  simpa [a, ι, Function.comp_def,
    iteratedFDerivWithin_eq_iteratedFDeriv hball (lHG.of_le hr)
      (ball_subset_closedBall hx)] using hcomp
theorem p5O
    {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ × E → F)
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall x₀ ρ))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ closedBall x₀ ρ) :
    derivWithin (fun s => f (s, x)) (Iic 0) t =
      iteratedFDerivWithin ℝ 1 f (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)
        (fun _ => (1, 0)) := by
  have hu := (uniqueDiffOn_Iic 0).prod (ioX (x₀ := x₀) hρ)
  have hd := (hf (t, x) ⟨ht, hx⟩).differentiableWithinAt (by simp)
  have hs : Qx (fun s : ℝ => (s, x)) (1, 0) (Iic 0) t :=
    (hasDerivWithinAt_id t (Iic 0)).prodMk (hasDerivWithinAt_const t (Iic 0) x)
  have hmap : MapsTo (fun s : ℝ => (s, x)) (Iic 0) (Iic 0 ×ˢ closedBall x₀ ρ) :=
    fun s hs => ⟨hs, hx⟩
  have hc := hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hs hmap
  simpa only [Function.comp_def, iteratedFDerivWithin_one_apply (hu (t, x) ⟨ht, hx⟩)]
    using hc.derivWithin (uniqueDiffOn_Iic 0 t ht)
theorem yFM
    {α : Type*} {l : Filter α} {ρ : ℝ} (hρ : 0 < ρ)
    (fseq : α → ℝ × E → F) (f : ℝ × E → F)
    (hseq : ∀ k, Qd ℝ ∞ (fseq k) (Iic 0 ×ˢ closedBall x₀ ρ))
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall x₀ ρ))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ ball x₀ ρ) (r : ℕ)
    (h : Tendsto (fun k => iteratedFDerivWithin ℝ r (fseq k)
      (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)) l
      (𝓝 (iteratedFDerivWithin ℝ r f (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y => fseq k (t, y)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => f (t, y)) x)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := F) (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ E)
  simpa only [fSK hρ _ hf ht hx,
    fSK hρ _ (hseq _) ht hx, Function.comp_def,
    P, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    using P.continuous.continuousAt.tendsto.comp h
theorem yFN
    {α : Type*} {l : Filter α} {ρ : ℝ} (hρ : 0 < ρ)
    (fseq : α → ℝ × E → F) (f : ℝ × E → F)
    (hseq : ∀ k, Qd ℝ ∞ (fseq k) (Iic 0 ×ˢ closedBall x₀ ρ))
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall x₀ ρ))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ closedBall x₀ ρ)
    (h : Tendsto (fun k => iteratedFDerivWithin ℝ 1 (fseq k)
      (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)) l
      (𝓝 (iteratedFDerivWithin ℝ 1 f (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)))) :
    Tendsto (fun k => derivWithin (fun s => fseq k (s, x)) (Iic 0) t) l
      (𝓝 (derivWithin (fun s => f (s, x)) (Iic 0) t)) := by
  simpa only [p5O hρ _ hf ht hx,
    p5O hρ _ (hseq _) ht hx, Function.comp_def]
    using (continuous_eval_const (fun _ : Fin 1 => (1, (0 : E)))).continuousAt.tendsto.comp h
end PoincareMT.bcx
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PoincareMT
theorem pfV
    {L s : ℝ} (hL : 0 < L) (hs : s ∉ Ioo (-L) L) :
    deriv (bd1 L) s = 0 := by
  rcases le_or_gt s (-L) with hs' | hs'
  · have hmin : IsLocalMin (bd1 L) s := by
      filter_upwards [] with t
      rw [jLs hL hs']
      exact (jLr L t).1
    exact hmin.deriv_eq_zero
  · have hsL : L ≤ s := le_of_not_gt (fun h => hs ⟨hs', h⟩)
    have hmax : IsLocalMax (bd1 L) s := by
      filter_upwards [] with t
      rw [jLt hL hsL]
      exact (jLr L t).2
    exact hmax.deriv_eq_zero
theorem lFV
    {L R κ : ℝ} (hL : 0 < L) (hLR : L ≤ R) (hκ : 0 ≤ κ) :
    ∫⁻ s in Ioo (-R) R, ENNReal.ofReal
      (κ * deriv (bd1 L) s) = ENNReal.ofReal κ := by
  let F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (κ * deriv (bd1 L) s)
  have hsupp : Function.support F ⊆ Ioo (-L) L := by
    intro s hs
    by_contra hnot
    exact hs (by simp [F, pfV hL hnot])
  have wi8 : Function.support F ⊆ Ioo (-R) R :=
    hsupp.trans (Ioo_subset_Ioo (neg_le_neg hLR) hLR)
  calc
    (∫⁻ s in Ioo (-R) R, F s) = ∫⁻ s, F s :=
      setLIntegral_eq_of_support_subset wi8
    _ = ∫⁻ s in Ioo (-L) L, F s :=
      (setLIntegral_eq_of_support_subset hsupp).symm
    _ = ENNReal.ofReal κ := wi9 hL hκ
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
abbrev aZ :=
  {x : Qe ℝ (Fin 3) // x ∈ Metric.sphere (0 : Qe ℝ (Fin 3)) 1}
abbrev e8 := aZ × ℝ
abbrev n6 := Qe ℝ (Fin 2) × ℝ
abbrev aiK (z : e8) :=
  Qu ((𝓡 2).prod 𝓘(ℝ, ℝ)) z
abbrev abl :=
  (z : e8) → aiK z → aiK z → ℝ
noncomputable def ada (u : ℝ) : abl :=
  fun z v w ↦
    2 * (1 - u) * inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ ↦ x.1) z.1 v.1)
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ ↦ x.1) z.1 w.1) +
      v.2 * w.2
noncomputable def oK : Fin 3 → n6 :=
  ![(EuclideanSpace.basisFun (Fin 2) ℝ 0, 0),
    (EuclideanSpace.basisFun (Fin 2) ℝ 1, 0), (0, 1)]
noncomputable def oP
    {M : Type u} [Qb M]
    [Qi (Qe ℝ (Fin 3)) M] [Qo (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (coordinate : e8 → M) :
    abl :=
  fun z v w ↦ g.inner (coordinate z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)
noncomputable def vh (B : abl)
    (c : Qp aZ (Qe ℝ (Fin 2)))
    (p : n6) (a b : Fin 3) : ℝ :=
  let z : e8 := (c.symm p.1, p.2)
  let v := oK a
  let w := oK b
  B z (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 v.1, v.2)
    (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 w.1, w.2)
noncomputable def ab6 (u : ℝ)
    (c : Qp aZ (Qe ℝ (Fin 2)))
    (p : n6) : Matrix (Fin 3) (Fin 3) ℝ :=
  vh (ada u) c p
noncomputable def akc (u : ℝ)
    (c : Qp aZ (Qe ℝ (Fin 2)))
    (p : n6) (a b d : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 3, (ab6 u c p)⁻¹ a j *
    (fderiv ℝ (fun q ↦ ab6 u c q d j) p
        (oK b) +
      fderiv ℝ (fun q ↦ ab6 u c q b j) p
        (oK d) -
      fderiv ℝ (fun q ↦ ab6 u c q b d) p
        (oK j))
noncomputable def awk (u : ℝ)
    (c : Qp aZ (Qe ℝ (Fin 2)))
    {r : ℕ} (T : n6 → (Fin r → Fin 3) → ℝ) :
    n6 → (Fin (r + 1) → Fin 3) → ℝ :=
  fun p a ↦
    fderiv ℝ (fun q ↦ T q (fun i ↦ a i.succ)) p
        (oK (a 0)) -
      ∑ i : Fin r, ∑ j : Fin 3,
        akc u c p j (a 0) (a i.succ) *
          T p (Function.update (fun k ↦ a k.succ) i j)
noncomputable def abt (u : ℝ)
    (c : Qp aZ (Qe ℝ (Fin 2)))
    (B : abl) :
    (k : ℕ) → n6 → (Fin (2 + k) → Fin 3) → ℝ
  | 0 => fun p a ↦ vh B c p (a 0) (a 1) -
      ab6 u c p (a 0) (a 1)
  | k + 1 => awk u c (abt u c B k)
noncomputable def akP (u : ℝ)
    (c : Qp aZ (Qe ℝ (Fin 2)))
    (p : n6) {r : ℕ} (T : (Fin r → Fin 3) → ℝ) : ℝ :=
  ∑ a : Fin r → Fin 3, ∑ b : Fin r → Fin 3,
    (∏ i : Fin r, (ab6 u c p)⁻¹ (a i) (b i)) * T a * T b
noncomputable def ah1 (u : ℝ) (B : abl)
    (order : ℕ) (z : e8) : ℝ :=
  let c := chartAt (Qe ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  ∑ k ∈ Finset.range (order + 1),
    akP u c p (abt u c B k p)
def akJ (epsilon : ℝ) (B : abl) : Prop :=
  ∀ (q : aZ) (a b : Fin 3),
    Qd ℝ ∞
      (fun p : n6 =>
        vh B
          (chartAt (Qe ℝ (Fin 2)) q) p a b)
      ((chartAt (Qe ℝ (Fin 2)) q).target ×ˢ
        Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
def acF (epsilon u : ℝ) (B : abl) : Prop :=
  akJ epsilon B ∧
    ∃ bound : ℝ, bound < epsilon ^ 2 ∧
      ∀ z : e8, z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ah1 u B ⌊epsilon⁻¹⌋₊ z ≤ bound
def aiP (epsilon : ℝ) (I : Set ℝ)
    (B : ℝ → abl) : Prop :=
  (∀ u ∈ I, akJ epsilon (B u)) ∧
    ∃ bound : ℝ, bound < epsilon ^ 2 ∧
      ∀ u ∈ I, ∀ z : e8,
        z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
          ah1 u (B u) ⌊epsilon⁻¹⌋₊ z ≤ bound
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure d5 (n : ℕ) where
  carrier : Type u
  topologicalSpace : Qb carrier
  measurableSpace : MeasurableSpace carrier
  borelSpace : @BorelSpace carrier topologicalSpace measurableSpace
  chartedSpace : Qi (Qe ℝ (Fin n)) carrier
  isManifold : Qo (𝓡 n) ∞ carrier
  t2Space : T2Space carrier
  t3Space : T3Space carrier
  abd : SecondCountableTopology carrier
  connected : IsConnected (Set.univ : Set carrier)
abbrev d5.tangent {n : ℕ} (C : d5 n) (x : C.carrier) :=
  @TangentSpace ℝ _ (Qe ℝ (Fin n)) _ _ (Qe ℝ (Fin n)) _ (𝓡 n) C.carrier
    C.topologicalSpace C.chartedSpace x
theorem d5.subsingleton_zero (C : d5 0) : Subsingleton C.carrier := by
  let : Qb C.carrier := C.topologicalSpace
  let : Qi (Qe ℝ (Fin 0)) C.carrier := C.chartedSpace
  let : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
  exact Poincare.g5N C.carrier
end PoincareMT
end
section
open Set Filter
open scoped Topology NNReal
namespace PoincareMT.adN
private theorem zno
    {ι : Type*} [Countable ι] {X : ι → Type*} [∀ i, Qb (X i)]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, SigmaCompactSpace (X i)]
    (f : ∀ i, ℕ → X i → ℝ) (heq : ∀ i, Equicontinuous (f i))
    (hb : ∀ i x, ∃ B : ℝ, ∀ k, |f i k x| ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : ∀ i, C(X i, ℝ),
      ∀ i, TendstoLocallyUniformly (fun k => f i (σ k)) (F i) atTop := by
  let u : ∀ i, ℕ → C(X i, ℝ) := fun i k => ⟨f i k, (heq i).continuous k⟩
  have hc (i : ι) : Jb (closure (range (u i))) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun v : C(X i, ℝ) => (v : X i → ℝ))
      (𝔖 := {K | Jb K}) (fun _ h => h)
      (show Topology.IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
        C(X i, ℝ) → UniformOnFun (X i) ℝ {K | Jb K}) from
        ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
          rw [ContinuousMap.range_toUniformOnFunIsCompact]
          exact UniformOnFun.isClosed_setOfPred_continuous
            CompactlyCoherentSpace.isCoherentWith⟩)
    · intro K hK
      have h : Equicontinuous (fun v : range (u i) => (v.val : X i → ℝ)) := by
        intro x V hV
        filter_upwards [heq i x V hV] with y hy v
        obtain ⟨k, hk⟩ := v.property
        simpa only [← hk, u, ContinuousMap.coe_mk] using hy k
      exact h.equicontinuousOn K
    · intro K hK x hx
      obtain ⟨B, hB⟩ := hb i x
      refine ⟨Metric.closedBall (0 : ℝ) B, isCompact_closedBall _ _, ?_⟩
      rintro v ⟨k, rfl⟩
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, u,
        ContinuousMap.coe_mk] using hB k
  have : ∀ i, FirstCountableTopology C(X i, ℝ) := fun i => by
    have : Filter.IsCountablyGenerated (uniformity C(X i, ℝ)) := inferInstance
    exact UniformSpace.firstCountableTopology _
  obtain ⟨F, _, σ, hσ, hF⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (x := fun k i => u i k) (fun k i => subset_closure (mem_range_self k))
  exact ⟨σ, hσ, F, fun i =>
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (tendsto_pi_nhds.mp hF i)⟩
theorem fNU
    {X : ℕ → Type*} [∀ i, Ji (X i)]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, SigmaCompactSpace (X i)]
    {M : ℕ → Type*} [∀ k, Ji (M k)]
    (e : ∀ k i, X i → M k) (L : ℕ → ℝ≥0)
    (he : ∀ k i, LipschitzWith (L i) (e k i))
    (hb : ∀ i j (x : X i) (y : X j), ∃ B : ℝ,
      ∀ k, dist (e k i x) (e k j y) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ D : ∀ i j, C(X i × X j, ℝ),
      ∀ i j, TendstoLocallyUniformly
        (fun k (p : X i × X j) => dist (e (σ k) i p.1) (e (σ k) j p.2))
        (D i j) atTop := by
  let f (a : ℕ × ℕ) (k : ℕ) (p : X a.1 × X a.2) : ℝ :=
    dist (e k a.1 p.1) (e k a.2 p.2)
  have hlip (a : ℕ × ℕ) (k : ℕ) : LipschitzWith (L a.1 + L a.2) (f a k) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      calc
        dist (f a k x) (f a k y) ≤
            dist (e k a.1 x.1) (e k a.1 y.1) +
              dist (e k a.2 x.2) (e k a.2 y.2) := dist_dist_dist_le _ _ _ _
        _ ≤ (L a.1 : ℝ) * dist x y + (L a.2 : ℝ) * dist x y :=
          add_le_add ((he k a.1).dist_le_mul_of_le (le_max_left _ _))
            ((he k a.2).dist_le_mul_of_le (le_max_right _ _))
        _ = (L a.1 + L a.2 : ℝ≥0) * dist x y := by rw [NNReal.coe_add, add_mul]
  have heq (a : ℕ × ℕ) : Equicontinuous (f a) := by
    apply Metric.equicontinuous_of_continuity_modulus
      (fun r => (L a.1 + L a.2 : ℝ≥0) * r)
    · simpa using (tendsto_const_nhds.mul tendsto_id :
        Tendsto (fun r : ℝ => (L a.1 + L a.2 : ℝ≥0) * r)
          (𝓝 0) (𝓝 ((L a.1 + L a.2 : ℝ≥0) * (0 : ℝ))))
    · intro x y k
      exact (hlip a k).dist_le_mul x y
  obtain ⟨σ, hσ, F, hF⟩ := zno f heq (by
    intro a p
    obtain ⟨B, hB⟩ := hb a.1 a.2 p.1 p.2
    exact ⟨B, fun k => by simpa only [f, abs_of_nonneg dist_nonneg] using hB k⟩)
  exact ⟨σ, hσ, fun i j => F (i, j), fun i j => hF (i, j)⟩
section Relation
variable {ι : Type*} {X : ι → Type*} {M : ℕ → Type*}
  [∀ k, Ji (M k)]
  {e : ∀ k i, X i → M k} {D : ∀ i j, X i × X j → ℝ}
  (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
    (𝓝 (D i j (x, y))))
include hD
theorem nonneg (i j : ι) (x : X i) (y : X j) : 0 ≤ D i j (x, y) :=
  ge_of_tendsto (hD i j x y) (Eventually.of_forall fun _ => dist_nonneg)
theorem self (i : ι) (x : X i) : D i i (x, x) = 0 := by
  apply tendsto_nhds_unique (hD i i x x)
  simp only [dist_self]
  exact tendsto_const_nhds
theorem comm (i j : ι) (x : X i) (y : X j) : D i j (x, y) = D j i (y, x) := by
  exact tendsto_nhds_unique (hD i j x y) (by simpa only [dist_comm] using hD j i y x)
theorem triangle (i j l : ι) (x : X i) (y : X j) (z : X l) :
    D i l (x, z) ≤ D i j (x, y) + D j l (y, z) :=
  le_of_tendsto_of_tendsto (hD i l x z) ((hD i j x y).add (hD j l y z))
    (Eventually.of_forall fun _ => dist_triangle _ _ _)
theorem qkx {i j l : ι} {x : X i} {y : X j} {z : X l}
    (hxy : D i j (x, y) = 0) (hyz : D j l (y, z) = 0) :
    D i l (x, z) = 0 := by
  apply le_antisymm _ (nonneg hD i l x z)
  simpa only [hxy, hyz, add_zero] using triangle hD i j l x y z
theorem lower [∀ i, Ji (X i)]
    (c : ι → ℝ) (he : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (i : ι) (x y : X i) : c i * dist x y ≤ D i i (x, y) :=
  ge_of_tendsto (hD i i x y) (Eventually.of_forall fun k => he k i x y)
theorem upper [∀ i, Ji (X i)]
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (i : ι) (x y : X i) : D i i (x, y) ≤ (L i : ℝ) * dist x y :=
  le_of_tendsto (hD i i x y) (Eventually.of_forall fun k => (he k i).dist_le_mul x y)
theorem znp [∀ i, Qz (X i)]
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (he : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    {i j : ι} {x : X i} {y z : X j}
    (hy : D i j (x, y) = 0) (hz : D i j (x, z) = 0) : y = z := by
  have hyz : D j j (y, z) = 0 :=
    qkx hD ((comm hD j i y x).trans hy) hz
  have h := lower hD c he j y z
  rw [hyz] at h
  have hdist : dist y z ≤ 0 := by
    by_contra hpos
    have : 0 < c j * dist y z := mul_pos (hc j) (lt_of_not_ge hpos)
    exact (not_lt_of_ge h) this
  exact dist_le_zero.mp hdist
end Relation
theorem qku {X Y : Type*} [Qb X] [Qb Y]
    (D : C(X × Y, ℝ)) : IsClosed {p | D p = 0} :=
  isClosed_eq D.continuous continuous_const
end PoincareMT.adN
end
section
open Filter Topology
open scoped BigOperators ContDiff
namespace PoincareMT.aaH
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
theorem uVL
    (f : E → ℝ) (energy : ℕ → E → ℝ) (c : ℕ → ℝ)
    (L : ℕ → E →L[ℝ] ℝ) (Q : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (d R K B ρ0 C0 : ℝ)
    (hd : 0 < d) (hdR : d ≤ R) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hρ0 : 0 < ρ0) (hC0 : 0 ≤ C0) (hf0 : f 0 = d)
    (hc : ∀ j, d ≤ c j ∧ c j ≤ R) (csA : Tendsto c atTop (𝓝 d))
    (cOU : ∀ j, energy j 0 = c j ^ 2)
    (hL : ∀ j, ‖L j‖ ≤ 2 * c j) (hQ : ∀ j, ‖Q j‖ ≤ B)
    (lir : ∀ j v w, Q j v w = Q j w v)
    (htrace : ∀ j, ∑ i, Q j (e i) (e i) ≤
      2 * (n : ℝ) + 2 * (n : ℝ) * K * c j ^ 2)
    (yJ : ∀ j z, ‖z‖ < ρ0 →
      |energy j z - energy j 0 - L j z - Q j z z / 2| ≤ C0 * ‖z‖ ^ 3)
    (arJ : ∀ j z, ‖z‖ < ρ0 → f z ≤ Real.sqrt (energy j z))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (P : E → ℝ) (r : ℝ), 0 < r ∧ r ≤ ρ0 ∧ Qk ℝ ∞ P ∧
      P 0 = d ∧ (∀ z, ‖z‖ < r → f z ≤ P z) ∧
      ‖fderiv ℝ P 0‖ ≤ 1 ∧
      (∑ i, fderiv ℝ (fderiv ℝ P) 0 (e i) (e i)) ≤
        (n : ℝ) / d + (n : ℝ) * K * d + ε := by
  classical
  have hR : 0 < R := hd.trans_le hdR
  have hcpos (j : ℕ) : 0 < c j := hd.trans_le (hc j).1
  have biT (j : ℕ) : ‖L j‖ ≤ 2 * R :=
    (hL j).trans (mul_le_mul_of_nonneg_left (hc j).2 (by norm_num))
  let T : ℕ → E →L[ℝ] E →L[ℝ] ℝ :=
    fun j => (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (L j) (L j)
  have liu (j : ℕ) (v w : E) : T j v w = L j v * L j w := rfl
  have cO6 (j : ℕ) : ‖T j‖ ≤ (2 * R) ^ 2 := by
    apply (T j).opNorm_le_bound₂ (sq_nonneg _)
    intro v w
    rw [liu, norm_mul]
    calc
      ‖L j v‖ * ‖L j w‖ ≤ ((2 * R) * ‖v‖) * ((2 * R) * ‖w‖) := by
        apply mul_le_mul
        · exact ((L j).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (biT j) (norm_nonneg v))
        · exact ((L j).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right (biT j) (norm_nonneg w))
        · exact norm_nonneg _
        · positivity
      _ = (2 * R) ^ 2 * ‖v‖ * ‖w‖ := by ring
  let A : ℕ → E →L[ℝ] ℝ := fun j => (2 * c j)⁻¹ • L j
  let H : ℕ → E →L[ℝ] E →L[ℝ] ℝ :=
    fun j => (2 * c j)⁻¹ • Q j - (4 * c j ^ 3)⁻¹ • T j
  have hh6 (j : ℕ) (v : E) : A j v = L j v / (2 * c j) := by
    simp only [A, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have ibM (j : ℕ) (v w : E) : H j v w =
      Q j v w / (2 * c j) - (L j v * L j w) / (4 * c j ^ 3) := by
    simp only [H, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, liu]
    ring
  have bBT (j : ℕ) : ‖A j‖ ≤ 1 := by
    have hden : 0 < 2 * c j := mul_pos (by norm_num) (hcpos j)
    rw [show A j = (2 * c j)⁻¹ • L j from rfl, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hden]
    calc
      (2 * c j)⁻¹ * ‖L j‖ ≤ (2 * c j)⁻¹ * (2 * c j) :=
        mul_le_mul_of_nonneg_left (hL j) (inv_nonneg.mpr hden.le)
      _ = 1 := inv_mul_cancel₀ hden.ne'
  have kLN (j : ℕ) : ‖H j‖ ≤ B / (2 * d) + (2 * R) ^ 2 / (4 * d ^ 3) := by
    have hden : 0 < 2 * c j := mul_pos (by norm_num) (hcpos j)
    have bav : 0 < 4 * c j ^ 3 := by have := hcpos j; positivity
    apply (H j).opNorm_le_bound₂ (by positivity)
    intro v w
    have ffP : |Q j v w| ≤ B * ‖v‖ * ‖w‖ := by
      simpa only [Real.norm_eq_abs] using ((Q j).le_opNorm₂ v w).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hQ j) (norm_nonneg v)) (norm_nonneg w))
    have fIC : |L j v * L j w| ≤ (2 * R) ^ 2 * ‖v‖ * ‖w‖ := by
      simpa only [liu, Real.norm_eq_abs] using ((T j).le_opNorm₂ v w).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (cO6 j) (norm_nonneg v)) (norm_nonneg w))
    calc
      ‖H j v w‖ ≤ |Q j v w| / (2 * c j) +
          |L j v * L j w| / (4 * c j ^ 3) := by
        rw [Real.norm_eq_abs, ibM]
        have habs := abs_sub_le (Q j v w / (2 * c j)) 0
          (L j v * L j w / (4 * c j ^ 3))
        simpa only [sub_zero, zero_sub, abs_neg, abs_div,
          abs_of_pos hden, abs_of_pos bav] using habs
      _ ≤ (B * ‖v‖ * ‖w‖) / (2 * d) +
          ((2 * R) ^ 2 * ‖v‖ * ‖w‖) / (4 * d ^ 3) := by
        apply add_le_add
        · exact div_le_div₀ (by positivity) ffP (by positivity)
            (mul_le_mul_of_nonneg_left (hc j).1 (by norm_num))
        · exact div_le_div₀ (by positivity) fIC (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (hc j).1 3)
              (by norm_num))
      _ = (B / (2 * d) + (2 * R) ^ 2 / (4 * d ^ 3)) * ‖v‖ * ‖w‖ := by ring
  have fMx (j : ℕ) (v w : E) : H j v w = H j w v := by
    rw [ibM, ibM, lir j v w, mul_comm (L j v) (L j w)]
  have ibN (j : ℕ) : ∑ i, H j (e i) (e i) ≤
      (n : ℝ) / c j + (n : ℝ) * K * c j := by
    have hden : 0 < 2 * c j := mul_pos (by norm_num) (hcpos j)
    have bav : 0 ≤ 4 * c j ^ 3 := by have := hcpos j; positivity
    calc
      (∑ i, H j (e i) (e i)) ≤ ∑ i, Q j (e i) (e i) / (2 * c j) := by
        apply Finset.sum_le_sum
        intro i _
        rw [ibM]
        exact sub_le_self _ (div_nonneg (mul_self_nonneg _) bav)
      _ = (∑ i, Q j (e i) (e i)) / (2 * c j) := by rw [Finset.sum_div]
      _ ≤ (2 * (n : ℝ) + 2 * (n : ℝ) * K * c j ^ 2) / (2 * c j) :=
        div_le_div_of_nonneg_right (htrace j) hden.le
      _ = (n : ℝ) / c j + (n : ℝ) * K * c j := by
        field_simp [(hcpos j).ne'] <;> ring
  obtain ⟨ρ, C, hρ, _hρ1, ibO, hC, yT⟩ :=
    uVM (V := E) d (2 * R) B C0 ρ0
      hd (by positivity) hB hC0 hρ0
  have hsupport (j : ℕ) (z : E) (hz : ‖z‖ < ρ) :
      f z ≤ c j + A j z + (1 / 2 : ℝ) * H j z z + C * ‖z‖ ^ 3 := by
    have akM := (yT (c j) (energy j) (L j) (Q j) (hc j).1
      (biT j) (hQ j) (fun z hz => by
        simpa only [cOU j] using yJ j z hz) z hz).2
    have am5 : c j + A j z + (1 / 2 : ℝ) * H j z z + C * ‖z‖ ^ 3 =
        c j + L j z / (2 * c j) + Q j z z / (4 * c j) -
          (L j z) ^ 2 / (8 * c j ^ 3) + C * ‖z‖ ^ 3 := by
      rw [hh6, ibM]
      field_simp [(hcpos j).ne']
      ring
    rw [am5]
    exact (arJ j z (hz.trans_le ibO)).trans akM
  have uVN : Tendsto (fun j => (n : ℝ) / c j + (n : ℝ) * K * c j)
      atTop (𝓝 ((n : ℝ) / d + (n : ℝ) * K * d)) :=
    (tendsto_const_nhds.div csA hd.ne').add (tendsto_const_nhds.mul csA)
  have uVO : Tendsto c atTop (𝓝 (f 0)) := by simpa only [hf0] using csA
  obtain ⟨P, r, hr, hrρ, hP, hP0, liv, uVP, uVQ⟩ :=
    uVR f c
      (fun j => (n : ℝ) / c j + (n : ℝ) * K * c j) A H ρ C
      (B / (2 * d) + (2 * R) ^ 2 / (4 * d ^ 3))
      ((n : ℝ) / d + (n : ℝ) * K * d)
      hρ hC uVO uVN bBT kLN fMx ibN hsupport ε hε
  exact ⟨P, r, hr, hrρ.trans ibO, hP, hP0.trans hf0, liv, uVP, uVQ⟩
end PoincareMT.aaH
end
section
open Set
open scoped NNReal
noncomputable section
namespace PoincareMT.bY.Frame
variable {V : Type*} [Qa V] [Qt ℝ V]
  [Qq V] [FiniteDimensional ℝ V]
private noncomputable def gDz :
    (Fin (Module.finrank ℝ V) → V) ≃L[ℝ] (V →L[ℝ] V) :=
  (((Module.finBasis ℝ V).constr ℝ).trans
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := V))).toContinuousLinearEquiv
private theorem lGr
    (f : Fin (Module.finrank ℝ V) → V) (i : Fin (Module.finrank ℝ V)) :
    gDz f ((Module.finBasis ℝ V) i) = f i := by
  simp [gDz]
noncomputable def dCL
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hcont : Qh A (Icc a b)) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (t : ℝ) : V →L[ℝ] V :=
  gDz (fun i =>
    Poincare.ODE.Linear.bTH hab hcont hK ((Module.finBasis ℝ V) i) t)
@[simp] theorem lGs
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hcont : Qh A (Icc a b)) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) {t : ℝ} (ht : t ∈ Icc a b) (v : V) :
    dCL (V := V) A hab hcont hK t v =
      Poincare.ODE.Linear.bTH hab hcont hK v t := by
  have hmaps : dCL (V := V) A hab hcont hK t =
      gDz (fun i =>
        Poincare.ODE.Linear.bTH hab hcont hK ((Module.finBasis ℝ V) i) t) := by
    apply ContinuousLinearMap.coe_injective
    apply (Module.finBasis ℝ V).ext
    intro i
    simp [dCL, lGr]
  let S : V →ₗ[ℝ] V :=
    { toFun := fun x => Poincare.ODE.Linear.bTH hab hcont hK x t
      map_add' := fun x y => Poincare.ODE.Linear.wkV hab hcont hK x y ht
      map_smul' := fun c x => Poincare.ODE.Linear.wkW hab hcont hK c x ht }
  have hS : gDz (fun i =>
      Poincare.ODE.Linear.bTH hab hcont hK ((Module.finBasis ℝ V) i) t) =
      S.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply (Module.finBasis ℝ V).ext
    intro i
    simp [S, lGr]
  rw [hmaps, hS]
  rfl
theorem o2W
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hcont : Qh A (Icc a b)) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) {t : ℝ} (ht : t ∈ Icc a b) :
    Qx (dCL (V := V) A hab hcont hK)
      ((A t).comp (dCL (V := V) A hab hcont hK t)) (Icc a b) t := by
  have jU : Qx
      (fun s : ℝ => fun i : Fin (Module.finrank ℝ V) =>
        Poincare.ODE.Linear.bTH hab hcont hK ((Module.finBasis ℝ V) i) s)
      (fun i : Fin (Module.finrank ℝ V) =>
        A t (Poincare.ODE.Linear.bTH hab hcont hK ((Module.finBasis ℝ V) i) t))
      (Icc a b) t := by
    rw [hasDerivWithinAt_pi]
    intro i
    exact Poincare.ODE.Linear.dDy hab hcont hK _ t ht
  have z8 :=
    (gDz (V := V)).hasFDerivAt.comp_hasDerivWithinAt t jU
  convert z8 using 1 <;> try rfl
  apply ContinuousLinearMap.coe_injective
  apply (Module.finBasis ℝ V).ext
  intro i
  simp [dCL, lGr]
@[simp] theorem o2V
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hcont : Qh A (Icc a b)) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) :
    dCL A hab hcont hK a = ContinuousLinearMap.id ℝ V := by
  ext v
  rw [lGs A hab hcont hK ⟨le_rfl, hab⟩]
  exact Poincare.ODE.Linear.fTr hab hcont hK v
theorem wkX
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hcont : Qh A (Icc a b)) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K)
    {Ψ : ℝ → V →L[ℝ] V} (hΨa : Ψ a = ContinuousLinearMap.id ℝ V)
    (hΨ : ∀ t ∈ Icc a b,
      Qx Ψ ((A t).comp (Ψ t)) (Icc a b) t) :
    EqOn (dCL A hab hcont hK) Ψ (Icc a b) := by
  intro t ht
  ext v
  rw [lGs A hab hcont hK ht]
  apply Poincare.ODE.Linear.bET.fDe hK
    (Poincare.ODE.Linear.dDy hab hcont hK v) (W := fun s => Ψ s v) _ _ ht
  · intro s hs
    simpa using (hΨ s hs).clm_apply (hasDerivWithinAt_const s (Icc a b) v)
  · simp [Poincare.ODE.Linear.fTr, hΨa]
theorem o2X
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hcont : Qh A (Icc a b)) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) {t : ℝ} (ht : t ∈ Icc a b) :
    Function.Bijective (dCL A hab hcont hK t) := by
  suffices hi : Function.Injective (dCL A hab hcont hK t) from
    ⟨hi, (LinearMap.injective_iff_surjective
      (f := (dCL A hab hcont hK t).toLinearMap)).mp hi⟩
  intro v w hvw
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have adR (v : V) : Poincare.ODE.Linear.bET A a t
      (Poincare.ODE.Linear.bTH hab hcont hK v) :=
    fun s hs => (Poincare.ODE.Linear.dDy hab hcont hK v s (hsub hs)).mono hsub
  have heq := Poincare.ODE.Linear.bET.jkM
    (fun s hs => hK s (hsub hs)) (adR v) (adR w)
    (by simpa only [lGs A hab hcont hK ht] using hvw)
    (show a ∈ Icc a t from ⟨le_rfl, ht.1⟩)
  simpa only [Poincare.ODE.Linear.fTr] using heq
end PoincareMT.bY.Frame
end
end
section
open Set Filter
open scoped Topology
namespace Poincare.acI
theorem u5R
    {A : Type*} [Qb A] [CompactSpace A]
    {N D : A → ℝ → ℝ} {C b : ℝ}
    (hC : 0 < C) (hb : 0 ≤ b) (hbC : b ≤ 1 / (2 * C))
    (hN : Qh (Function.uncurry N) (univ ×ˢ Icc 0 b))
    (hnonneg : ∀ q t, t ∈ Icc 0 b → 0 ≤ N q t)
    (hderiv : ∀ q t, t ∈ Ioc 0 b →
      Qx (fun s => N q s ^ 2) (D q t) (Icc 0 b) t)
    (hmax : ∀ q t, t ∈ Ioc 0 b →
      (∀ p, N p t ≤ N q t) → D q t ≤ C * N q t ^ 3)
    (oC : ∀ q, N q 0 ≤ 1) :
    ∀ q t, t ∈ Icc 0 b → N q t ≤ 2 := by
  let p : ℝ → ℝ := fun t => 1 / (1 - C * t)
  have hden (t : ℝ) (ht : t ∈ Icc 0 b) : 1 / 2 ≤ 1 - C * t := by
    have hbt := mul_le_mul_of_nonneg_left ht.2 hC.le
    have hbC' := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hC)).mp hbC
    linarith
  have cyh (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < 1 - C * t :=
    lt_of_lt_of_le (by norm_num) (hden t ht)
  have hppos (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < p t :=
    one_div_pos.mpr (cyh t ht)
  have u5S (t : ℝ) (ht : t ∈ Icc 0 b) : p t ≤ 2 := by
    apply (div_le_iff₀ (cyh t ht)).mpr
    linarith [hden t ht]
  have hpc : Qh (fun q : A × ℝ => p q.2) (univ ×ˢ Icc 0 b) :=
    continuousOn_const.div
      (continuous_const.sub (continuous_const.mul continuous_snd)).continuousOn
      (fun q hq => (cyh q.2 hq.2).ne')
  have hpd (t : ℝ) (ht : t ∈ Icc 0 b) :
      Qc (fun s => p s ^ 2) (2 * C * p t ^ 3) t := by
    have hd : Qc p (C / (1 - C * t)^2) t := by
      simpa only [p, one_div, id_eq, mul_one, neg_neg] using!
        (((hasDerivAt_id t).const_mul C).const_sub 1).inv (cyh t ht).ne'
    convert! hd.pow 2 using 1
    dsimp [p]
    field_simp [(cyh t ht).ne']
  obtain ⟨K, hK⟩ :=
    ((isCompact_univ : Jb (univ : Set A)).prod isCompact_Icc).bddAbove_image hN
  have hKpos : 0 < max K 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (q : A) (t : ℝ) (ht : t ∈ Icc 0 b) : N q t ≤ max K 1 :=
    (hK (mem_image_of_mem (Function.uncurry N)
      (show (q, t) ∈ univ ×ˢ Icc 0 b from ⟨mem_univ q, ht⟩))).trans (le_max_left _ _)
  have hF := dyL
    (F := fun q t => N q t ^ 2 - p t ^ 2)
    (F' := fun q t => D q t - 2 * C * p t ^ 3)
    (a := 0) (b := b) (K := 3 * C * max K 1)
    (by simpa only [Function.uncurry, Pi.sub_apply, Pi.pow_apply] using!
      (hN.pow 2).sub (hpc.pow 2))
    (fun q t ht => (hderiv q t ht).sub (hpd t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun q t ht hpos oD => by
      have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2⟩
      have hNq := hnonneg q t ht'
      have hp := (hppos t ht').le
      have hpN : p t ≤ N q t := by nlinarith
      have lkQ (z : A) : N z t ≤ N q t := by
        have hz := oD z
        nlinarith [hnonneg z t ht']
      have hD := hmax q t ht lkQ
      have hNK := hbound q t ht'
      have hpK := hpN.trans hNK
      have afR : N q t ^ 2 + N q t * p t + p t ^ 2 ≤
          3 * max K 1 * (N q t + p t) := by
        nlinarith [mul_le_mul_of_nonneg_right hNK hNq,
          mul_le_mul_of_nonneg_right hNK hp, mul_le_mul_of_nonneg_right hpK hp,
          mul_nonneg hKpos.le hNq, mul_nonneg hKpos.le hp]
      have am5 : N q t ^ 3 - p t ^ 3 ≤
          3 * max K 1 * (N q t ^ 2 - p t ^ 2) := by
        calc
          _ = (N q t - p t) * (N q t ^ 2 + N q t * p t + p t ^ 2) := by ring
          _ ≤ (N q t - p t) * (3 * max K 1 * (N q t + p t)) :=
            mul_le_mul_of_nonneg_left afR (sub_nonneg.mpr hpN)
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_left am5 hC.le,
        mul_nonneg hC.le (pow_nonneg hp 3)])
    (fun q => by
      have hq := pow_le_pow_left₀ (hnonneg q 0 ⟨le_rfl, hb⟩) (oC q) 2
      simpa only [p, mul_zero, sub_zero, div_one, one_pow, sub_nonpos] using hq)
  intro q t ht
  have h := hF q t ht
  have hp := pow_le_pow_left₀ (hppos t ht).le (u5S t ht) 2
  nlinarith
end Poincare.acI
end
section
open scoped Manifold ContDiff Bundle
variable {𝕜 E F E' H M : Type*} [Jg 𝕜]
  [Qa E] [Qf 𝕜 E]
  [Qa F] [Qf 𝕜 F]
  [Qa E'] [Qf 𝕜 E']
  [Qb H] {I : Qy 𝕜 E' H}
  [Qb M] [Qi H M]
  {S : Set E} {U : Set F} {α : E × F → M} {m k : ℕ∞ω}
theorem vFb
    {x : E} {y : F} (hS : UniqueDiffWithinAt 𝕜 S x) (hy : y ∈ U)
    (hα : MDifferentiableWithinAt ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I
      α (S ×ˢ U) (x, y)) (v : E) :
    mfderivWithin (𝓘(𝕜, E)) I (fun r => α (r, y)) S x v =
      mfderivWithin ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I α (S ×ˢ U) (x, y) (v, 0) := by
  have hi : Qw (𝓘(𝕜, E)) ((𝓘(𝕜, E)).prod (𝓘(𝕜, F)))
      (fun r : E => (r, y)) x := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hchain := mfderivWithin_comp (I := 𝓘(𝕜, E))
    (I' := (𝓘(𝕜, E)).prod (𝓘(𝕜, F))) (I'' := I)
    (f := fun r : E => (r, y)) (g := α) x hα
    hi.mdifferentiableWithinAt
    (fun _ hr => ⟨hr, hy⟩) hS.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_mfderiv hS.uniqueMDiffWithinAt hi, mfderiv_prod_left] at hchain
  exact congrArg (fun L => L v) hchain
set_option backward.isDefEq.respectTransparency false in
theorem ContMDiffOn.gzO
    [Qo I 1 M]
    (hα : Ql ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I m α (S ×ˢ U))
    (hS : Jd 𝕜 S) (hU : Jd 𝕜 U) (v : E) (hkm : k + 1 ≤ m) :
    Ql ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I.tangent k
      (fun z => Bundle.TotalSpace.mk' E' (α z)
        (mfderivWithin (𝓘(𝕜, E)) I (fun r => α (r, z.2)) S z.1 v)) (S ×ˢ U) := by
  have hα' : Ql (𝓘(𝕜, E × F)) I m α (S ×ˢ U) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hα
  have h := hα'.gzW (hS.prod hU) (v, 0) hkm
  have hpartial : Ql (𝓘(𝕜, E × F)) I.tangent k
      (fun z => Bundle.TotalSpace.mk' E' (α z)
        (mfderivWithin (𝓘(𝕜, E)) I (fun r => α (r, z.2)) S z.1 v)) (S ×ˢ U) := by
    apply h.congr
    intro z hz
    have hm : (1 : ℕ∞ω) ≤ m := le_trans le_add_self hkm
    have heq := vFb (hS z.1 hz.1) hz.2
      ((hα z hz).mdifferentiableWithinAt (ne_of_gt (zero_lt_one.trans_le hm))) v
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at heq
    exact congrArg (fun w : Qu I (α z) => Bundle.TotalSpace.mk' E' (α z) w) heq
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hpartial
  exact hpartial
theorem vFc (hU : IsOpen U)
    {x : E} {y : F} (hx : x ∈ S) (hy : y ∈ U)
    (hα : MDifferentiableWithinAt ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I
      α (S ×ˢ U) (x, y)) (v : F) :
    mfderiv (𝓘(𝕜, F)) I (fun r => α (x, r)) y v =
      mfderivWithin ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I α (S ×ˢ U) (x, y) (0, v) := by
  have hchain := mfderivWithin_comp (I := 𝓘(𝕜, F))
    (I' := (𝓘(𝕜, E)).prod (𝓘(𝕜, F))) (I'' := I)
    (f := fun r : F => (x, r)) (g := α) y hα
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id).mdifferentiableWithinAt
    (fun _ hr => ⟨hx, hr⟩) (hU.uniqueMDiffOn y hy)
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hy),
    mfderivWithin_of_mem_nhds (hU.mem_nhds hy), mfderiv_prod_right] at hchain
  exact congrArg (fun L => L v) hchain
set_option backward.isDefEq.respectTransparency false in
theorem ContMDiffOn.luy
    [Qo I 1 M]
    (hα : Ql ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I m α (S ×ˢ U))
    (hS : Jd 𝕜 S) (hU : IsOpen U) (v : F) (hkm : k + 1 ≤ m) :
    Ql ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I.tangent k
      (fun z => Bundle.TotalSpace.mk' E' (α z)
        (mfderiv (𝓘(𝕜, F)) I (fun r => α (z.1, r)) z.2 v)) (S ×ˢ U) := by
  have hα' : Ql (𝓘(𝕜, E × F)) I m α (S ×ˢ U) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hα
  have h := hα'.gzW
    (hS.prod hU.uniqueDiffOn) (0, v) hkm
  have hpartial : Ql (𝓘(𝕜, E × F)) I.tangent k
      (fun z => Bundle.TotalSpace.mk' E' (α z)
        (mfderiv (𝓘(𝕜, F)) I (fun r => α (z.1, r)) z.2 v)) (S ×ˢ U) := by
    apply h.congr
    intro z hz
    have hm : (1 : ℕ∞ω) ≤ m := le_trans (le_add_self) hkm
    have heq := vFc hU hz.1 hz.2
      ((hα z hz).mdifferentiableWithinAt (ne_of_gt (zero_lt_one.trans_le hm))) v
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at heq
    exact congrArg (fun w : Qu I (α z) => Bundle.TotalSpace.mk' E' (α z) w) heq
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hpartial
  exact hpartial
end
section
open Set Filter
open scoped ContDiff Topology NNReal
namespace PoincareMT.k6
variable {E : Type*} [Qa E] [Qf ℝ E]
  {F : Type*} [Qa F] [Qf ℝ F] [FiniteDimensional ℝ F]
set_option backward.isDefEq.respectTransparency false in
theorem vEA
    {f : E × ℝ → F × ℝ} {S : Set (E × ℝ)}
    (hSc : Convex ℝ S) (hS : Jd ℝ S) (hf : Qd ℝ ∞ f S)
    (hft : ∀ z ∈ S, (f z).2 = z.2) {x : E × ℝ} (hx : x ∈ S)
    (L : (E × ℝ) ≃L[ℝ] (F × ℝ))
    (hL : (L : (E × ℝ) →L[ℝ] (F × ℝ)) = fderivWithin ℝ f S x)
    (hLt : ∀ z, (L z).2 = z.2) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ x ∈ U ∧
      ∃ g : (E × ℝ) ≃ₜ (F × ℝ), EqOn f g (U ∩ S) ∧
        (∀ z, (g z).2 = z.2) ∧
        Qd ℝ ∞ g.symm (g '' (U ∩ S)) ∧
        ∀ z ∈ U ∩ S, (fderivWithin ℝ f S z).IsInvertible := by
  let : FiniteDimensional ℝ (E × ℝ) := L.symm.finiteDimensional
  obtain ⟨c, hcpos, hc⟩ := exists_pos_mul_lt
    (inv_pos.mpr L.nnnorm_symm_pos) (lipschitzExtensionConstant F)
  obtain ⟨U₀, hU₀, lwl, happ⟩ :=
    o0d hSc hS (hf.of_le (by simp)) hx c hcpos
  rw [← hL] at happ
  have iJ : ∀ᶠ z in 𝓝[S] x, (fderivWithin ℝ f S z).IsInvertible := by
    have hnhds := L.nhds
    rw [hL] at hnhds
    exact (hf.continuousOn_fderivWithin hS (by simp) x hx) hnhds
  obtain ⟨V, hV, hxV, lwm⟩ := mem_nhdsWithin.mp iJ
  let U := U₀ ∩ V
  have hU : IsOpen U := hU₀.inter hV
  have hUS : U ∩ S ⊆ U₀ ∩ S := fun _ hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨g, hgf, hgt⟩ := vEw
    (happ.mono_set hUS) (fun z hz => hft z hz.2) hLt hc
  have hinv (z : E × ℝ) (hz : z ∈ U ∩ S) :
      (fderivWithin ℝ f S z).IsInvertible := lwm ⟨hz.1.2, hz.2⟩
  refine ⟨U, hU, ⟨lwl, hxV⟩, g, hgf, hgt, ?_, hinv⟩
  have vFf : Jd ℝ (U ∩ S) := by
    rw [inter_comm]
    exact hS.inter hU
  apply vFd vFf (hf.mono inter_subset_right)
    g.symm.continuous.continuousOn
  · rintro y ⟨z, hz, rfl⟩
    simpa only [g.symm_apply_apply] using hz
  · rintro y ⟨z, hz, rfl⟩
    simpa only [g.symm_apply_apply] using hgf hz
  · intro z hz
    rw [inter_comm, fderivWithin_inter (hU.mem_nhds hz.1)]
    exact hinv z hz
end PoincareMT.k6
end
section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.k6
variable {E : Type*} [Qa E] [Qf ℝ E]
theorem vD4 {f : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hf : Qh f (Icc a b))
    (hdf : DifferentiableOn ℝ f (Ioo a b))
    (hd : MemLp (deriv f) 2 (volume.restrict (Icc a b))) (hb : f b = 0) :
    (∫ s in a..b, ‖f s‖ ^ 2) ≤
      (b - a) ^ 2 * ∫ s in a..b, ‖deriv f s‖ ^ 2 := by
  have he : 0 ≤ ∫ s in a..b, ‖deriv f s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hpoint (s : ℝ) (hs : s ∈ Icc a b) :
      ‖f s‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖deriv f t‖ ^ 2 := by
    have h := jFN hf hdf hd hs
    rw [hb, zero_sub, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hs.1 b) he)
  have hi : Qm (fun s => ‖f s‖ ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuous_pow 2).comp_continuousOn hf.norm
  have h := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hpoint
  simpa only [intervalIntegral.integral_const, smul_eq_mul, pow_two, mul_assoc] using h
theorem vD5 {f : ℝ → E} {a b : ℝ}
    (hf : Qh f (Icc a b)) (hdf : DifferentiableOn ℝ f (Ioo a b))
    (hd : MemLp (deriv f) 2 (volume.restrict (Icc a b))) (hb : f b = 0)
    (he : (∫ s in a..b, ‖deriv f s‖ ^ 2) = 0) {s : ℝ} (hs : s ∈ Icc a b) :
    f s = 0 := by
  have h := jFN hf hdf hd hs
  rw [hb, zero_sub, norm_neg, he, mul_zero] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f s)])
end PoincareMT.k6
end
section
open Set Filter MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.k6
variable {E : Type*} [Qa E] [Qt ℝ E]
theorem vDQ {a b : ℝ} (hab : a ≤ b)
    (P Q w : ℝ → E) (hP : Qh P (Icc a b))
    (hQ : Qh Q (Icc a b)) (hw : Qh w (Icc a b))
    (hPd : ∀ s ∈ Ioo a b, Qc P (Q s) s)
    (hwd : DifferentiableOn ℝ w (Ioo a b))
    (hd : MemLp (deriv w) 2 (volume.restrict (Icc a b))) (ha : w a = 0) (hb : w b = 0) :
    Qm (fun s => inner ℝ (Q s) (w s) + inner ℝ (P s) (deriv w s))
        volume a b ∧
      (∫ s in a..b, inner ℝ (Q s) (w s) + inner ℝ (P s) (deriv w s)) = 0 := by
  have ayH : Qm (fun s => inner ℝ (Q s) (w s)) volume a b :=
    (hQ.inner hw).intervalIntegrable_of_Icc hab
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  have oM : Integrable (deriv w) (volume.restrict (Icc a b)) := hd.integrable (by norm_num)
  have boN : Qm (fun s => inner ℝ (P s) (deriv w s)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    apply (oM.norm.const_mul |C|).mono'
      ((hP.aestronglyMeasurable measurableSet_Icc).inner hd.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (norm_inner_le_norm (P s) (deriv w s)).trans
      (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_abs_self C)) (norm_nonneg _))
  have hi := ayH.add boN
  refine ⟨hi, ?_⟩
  have hder : ∀ s ∈ Ioo a b,
      Qc (fun r => inner ℝ (P r) (w r))
        (inner ℝ (Q s) (w s) + inner ℝ (P s) (deriv w s)) s := by
    intro s hs
    have hdw := ((hwd s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    simpa only [add_comm] using (hPd s hs).inner ℝ hdw
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hP.inner hw) hder hi
  simpa only [ha, hb, inner_zero_right, sub_self] using h
end PoincareMT.k6
end
section
open Set
open scoped Topology intervalIntegral
namespace PoincareMT.k6
theorem vD2 (e e' : ℝ → ℝ) {H A : ℝ}
    (hA : 0 ≤ A) (hc : Qh e (Icc 0 H))
    (he : ∀ s ∈ Icc 0 H, 0 ≤ e s)
    (hd : ∀ s ∈ Icc 0 H, Qx e (e' s) (Icc 0 H) s)
    (hbound : ∀ s ∈ Icc 0 H, |e' s| ≤ A * (e s + 1))
    {r t : ℝ} (hr : r ∈ Icc 0 H) (ht : t ∈ Icc 0 H) :
    e r + 1 ≤ (e t + 1) * Real.exp (A * H) := by
  let c : ℝ → ℝ := fun s => t + s * (r - t)
  have hmap : MapsTo c (Icc 0 1) (Icc 0 H) := by
    intro s hs
    dsimp [c]
    constructor
    · nlinarith [mul_nonneg hs.1 hr.1, mul_nonneg (sub_nonneg.mpr hs.2) ht.1]
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hr.2),
        mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)]
  have hcn : ∀ s ∈ Icc 0 1, 0 ≤ e (c s) + 1 :=
    fun s hs => by linarith [he (c s) (hmap hs)]
  have hrt : |r - t| ≤ H := abs_le.mpr ⟨by linarith [hr.1, ht.2],
    by linarith [hr.2, ht.1]⟩
  have hcd (s : ℝ) : Qc c (r - t) s := by
    simpa only [c, id_eq, one_mul] using ((hasDerivAt_id s).mul_const (r - t)).const_add t
  have hf : Qh (fun s => e (c s) + 1) (Icc 0 1) :=
    (hc.comp (continuous_const.add
      (continuous_id.mul continuous_const)).continuousOn hmap).add_const 1
  have hdf : ∀ s ∈ Ico 0 1,
      Qx (fun s => e (c s) + 1) (e' (c s) * (r - t)) (Ici s) s := by
    intro s hs
    have h := ((hd (c s) (hmap ⟨hs.1, hs.2.le⟩)).comp s
      (hcd s).hasDerivWithinAt hmap).add_const 1
    exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hbf : ∀ s ∈ Ico 0 1,
      ‖e' (c s) * (r - t)‖ ≤ A * H * ‖e (c s) + 1‖ + 0 := by
    intro s hs
    have hn := hcn s ⟨hs.1, hs.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hn, add_zero]
    calc
      _ ≤ (A * (e (c s) + 1)) * H :=
        mul_le_mul (hbound (c s) (hmap ⟨hs.1, hs.2.le⟩)) hrt
          (abs_nonneg _) (mul_nonneg hA hn)
      _ = _ := by ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hf hdf
    (δ := e t + 1) (K := A * H) (ε := 0)
    (by simpa only [c, zero_mul, add_zero, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ e t + 1 by linarith [he t ht])]
        using le_refl (e t + 1)) hbf 1
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  have hc1 : c 1 = r := by dsimp [c]; ring
  simpa only [hc1, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ e r + 1 by linarith [he r hr]), gronwallBound_ε0,
    sub_zero, mul_one] using hg
theorem vD3 (e e' : ℝ → ℝ) {H A : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hc : Qh e (Icc 0 H))
    (he : ∀ s ∈ Icc 0 H, 0 ≤ e s)
    (hd : ∀ s ∈ Icc 0 H, Qx e (e' s) (Icc 0 H) s)
    (hbound : ∀ s ∈ Icc 0 H, |e' s| ≤ A * (e s + 1))
    {r : ℝ} (hr : r ∈ Icc 0 H) :
    H * (e r + 1) ≤ Real.exp (A * H) * (∫ s in (0 : ℝ)..H, e s + 1) := by
  have hi : Qm (fun s => e s + 1) MeasureTheory.volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hH] using hc.add_const 1
  have hm := intervalIntegral.integral_mono_on hH intervalIntegrable_const
    (hi.const_mul (Real.exp (A * H))) (fun t ht => by
      simpa only [mul_comm] using
        vD2 e e' hA hc he hd hbound hr ht)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul] using hm
theorem vxW (e e' R : ℝ → ℝ) {H A C : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : Qh e (Icc 0 H)) (he : ∀ s ∈ Icc 0 H, 0 ≤ e s)
    (hd : ∀ s ∈ Icc 0 H, Qx e (e' s) (Icc 0 H) s)
    (hbound : ∀ s ∈ Icc 0 H, |e' s| ≤ A * (e s + 1))
    (hRc : Qh R (Icc 0 H)) (hR : ∀ s ∈ Icc 0 H, -C ≤ R s)
    {r : ℝ} (hr : r ∈ Icc 0 H) :
    H * (e r + 1) ≤ Real.exp (A * H) *
      (2 * (∫ s in (0 : ℝ)..H, 2 * s ^ 2 * R s + (1 / 2 : ℝ) * e s) +
        4 * C * H ^ 3 + H) := by
  let L : ℝ → ℝ := fun s => 2 * s ^ 2 * R s + (1 / 2 : ℝ) * e s
  have hi : Qm e MeasureTheory.volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hH] using hc
  have hLi : Qm L MeasureTheory.volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hH]
    exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hRc).add
      (continuousOn_const.mul hc)
  have hpoint : ∀ s ∈ Icc 0 H, e s ≤ 2 * L s + 4 * C * H ^ 2 := by
    intro s hs
    have hs2 : s ^ 2 ≤ H ^ 2 := by nlinarith [hs.1, hs.2]
    have h1 := mul_le_mul_of_nonneg_left (hR s hs) (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_left hs2 hC
    dsimp [L]
    nlinarith
  have zQ := intervalIntegral.integral_mono_on hH hi
    ((hLi.const_mul 2).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hLi.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at zQ
  simp only [sub_zero, smul_eq_mul] at zQ
  have ano := vD3 e e' hH hA hc he hd hbound hr
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const] at ano
  simp only [sub_zero, smul_eq_mul, mul_one] at ano
  apply ano.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  dsimp [L] at zQ
  nlinarith
end PoincareMT.k6
end
section
open Set Filter
open scoped ContDiff Topology NNReal
namespace PoincareMT.k6
variable {E H : Type*} [Qa E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qa H] [Qf ℝ H]
theorem vEg
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {b : ℝ} (hb : 0 < b) (D : ℝ × E → E →L[ℝ] H)
    (hD : Qd ℝ ∞ D (Icc 0 b ×ˢ U))
    (hzero : ∀ y ∈ U, D (0, y) = 0) (L : E →L[ℝ] H)
    (hL : Function.Injective L)
    (nQ : fderivWithin ℝ D (Icc 0 b ×ˢ U) (0, x) (1, 0) = L) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ b ∧
        ∀ y ∈ V, ∀ s ∈ Ioc 0 d, Function.Injective (D (s, y)) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let B := Metric.ball x ρ
  have hB : IsOpen B := Metric.isOpen_ball
  have hxB : x ∈ B := Metric.mem_ball_self hρ
  let S := Icc (0 : ℝ) b ×ˢ B
  have hsub : S ⊆ Icc 0 b ×ˢ U := prod_mono Subset.rfl hρU
  have hS : Jd ℝ S := (uniqueDiffOn_Icc hb).prod hB.uniqueDiffOn
  have hcenter : ((0 : ℝ), x) ∈ S := ⟨⟨le_rfl, hb.le⟩, hxB⟩
  have hDS := hD.mono hsub
  let A := fderivWithin ℝ D S (0, x)
  have hA : A (1, 0) = L := by
    rw [show A = fderivWithin ℝ D (Icc 0 b ×ˢ U) (0, x) from
      fderivWithin_subset hsub (hS (0, x) hcenter)
        ((hD (0, x) (hsub hcenter)).differentiableWithinAt (by simp))]
    exact nQ
  obtain ⟨ε, hε, vEm⟩ := Metric.mem_nhds_iff.mp
    (ContinuousLinearMap.isOpen_injective.mem_nhds hL)
  let c : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hc : 0 < c := half_pos hε
  obtain ⟨O, hO, xQ, happ⟩ := o0d
    ((convex_Icc (0 : ℝ) b).prod (convex_ball x ρ)) hS
    (hDS.of_le (by simp)) hcenter c hc
  have iJ : {z : E × ℝ | (z.2, z.1) ∈ O} ∈ 𝓝[B ×ˢ Icc 0 b] (x, 0) :=
    mem_nhdsWithin_of_mem_nhds
      ((hO.preimage (continuous_snd.prodMk continuous_fst)).mem_nhds xQ)
  obtain ⟨V, hV, hxV, hVB, d, hd, hdb, hVO⟩ :=
    o0c hB hxB hb iJ
  refine ⟨V, hV, hxV, hVB.trans hρU, d, hd, hdb, ?_⟩
  intro y hy s hs
  have hsC : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.trans hdb⟩
  have hsD : s ∈ Icc 0 d := Ioc_subset_Icc_self hs
  have h0D : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have vEn : (s, y) ∈ O := hVO (show (y, s) ∈ V ×ˢ Icc 0 d from ⟨hy, hsD⟩)
  have vEo : ((0 : ℝ), y) ∈ O :=
    hVO (show (y, (0 : ℝ)) ∈ V ×ˢ Icc 0 d from ⟨hy, h0D⟩)
  have aq1 := happ (s, y) ⟨vEn, hsC, hVB hy⟩
    (0, y) ⟨vEo, ⟨le_rfl, hb.le⟩, hVB hy⟩
  have hpair : (s, (0 : E)) = s • ((1 : ℝ), (0 : E)) := by simp
  change ‖D (s, y) - D (0, y) - A ((s, y) - (0, y))‖ ≤
    (c : ℝ) * ‖(s, y) - (0, y)‖ at aq1
  simp only [Prod.mk_sub_mk, sub_zero, sub_self, hzero y (hρU (hVB hy))] at aq1
  rw [hpair, map_smul, hA] at aq1
  have hnorm : ‖(s, (0 : E))‖ = s := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg s), Real.norm_of_nonneg hs.1.le]
  have a3U : ‖s • ((1 : ℝ), (0 : E))‖ = s := hpair ▸ hnorm
  rw [a3U] at aq1
  have abK : s⁻¹ • D (s, y) - L = s⁻¹ • (D (s, y) - s • L) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
  have hbound : ‖s⁻¹ • D (s, y) - L‖ ≤ (c : ℝ) := by
    rw [abK, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs.1)]
    calc
      s⁻¹ * ‖D (s, y) - s • L‖ ≤ s⁻¹ * ((c : ℝ) * s) :=
        mul_le_mul_of_nonneg_left aq1 (inv_nonneg.mpr hs.1.le)
      _ = c := by field_simp [hs.1.ne']
  have hinj : Function.Injective (s⁻¹ • D (s, y)) := vEm (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hbound.trans_lt (half_lt_self hε))
  intro v w hvw
  apply hinj
  change s⁻¹ • D (s, y) v = s⁻¹ • D (s, y) w
  rw [hvw]
end PoincareMT.k6
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.k6
theorem lv8 {a b c d t : ℝ} (hat : a ≤ t) (htb : t < b)
    (iJ : Icc c d ∈ 𝓝[Icc a b] t) : t < d := by
  obtain ⟨N, hN, htN, hsub⟩ := mem_nhdsWithin.mp iJ
  obtain ⟨l, u, ⟨hlt, htu⟩, hln⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hN.mem_nhds htN)
  obtain ⟨q, htq, hq⟩ := exists_between (lt_min htb htu)
  exact htq.trans_le (hsub ⟨hln ⟨hlt.trans htq, hq.trans_le (min_le_right _ _)⟩,
    hat.trans htq.le, hq.le.trans (min_le_left _ _)⟩).2
theorem vEz {a b : ℝ} (P : ℝ → Prop)
    (hmono : ∀ {r s : ℝ}, P r → s ∈ Icc a r → P s)
    (oC : ∃ r ∈ Ioc a b, P r)
    (hstep : ∀ t ∈ Ioc a b, ∃ c d : ℝ, a ≤ c ∧ c < t ∧ t ≤ d ∧ d ≤ b ∧
      (t < b → t < d) ∧ ∀ r ∈ Ioo c t, P r → P d) : P b := by
  let B := {r | r ∈ Icc a b ∧ P r}
  obtain ⟨r₀, hr₀, hP₀⟩ := oC
  have hB : B.Nonempty := ⟨r₀, ⟨hr₀.1.le, hr₀.2⟩, hP₀⟩
  have hbound : BddAbove B := ⟨b, fun _ hr => hr.1.2⟩
  let t := sSup B
  have hrt : r₀ ≤ t := le_csSup hbound ⟨⟨hr₀.1.le, hr₀.2⟩, hP₀⟩
  have hat : a < t := hr₀.1.trans_le hrt
  have htb : t ≤ b := csSup_le hB (fun _ hr => hr.1.2)
  obtain ⟨c, d, hac, hct, htd, hdb, hstrict, bql⟩ := hstep t ⟨hat, htb⟩
  obtain ⟨m, hcm, hmt⟩ := exists_between hct
  obtain ⟨q, hq, hmq⟩ := exists_lt_of_lt_csSup hB hmt
  have hPd : P d := bql m ⟨hcm, hmt⟩
    (hmono hq.2 ⟨hac.trans hcm.le, hmq.le⟩)
  have hdt : d ≤ t := le_csSup hbound ⟨⟨hat.le.trans htd, hdb⟩, hPd⟩
  have hbt : b ≤ t := le_of_not_gt (fun hlt => (hstrict hlt).not_ge hdt)
  have d8S : d = b := le_antisymm hdb (hbt.trans htd)
  exact d8S ▸ hPd
end PoincareMT.k6
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.k6
theorem iid {E : Type*} [Qb E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {a b t : ℝ} (hat : a < t) (htb : t ≤ b) {S : Set (E × ℝ)}
    (hS : S ∈ 𝓝[U ×ˢ Icc a b] (x, t)) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ c d : ℝ, a < c ∧ c < t ∧ t ≤ d ∧ d ≤ b ∧ V ×ˢ Icc c d ⊆ S ∧
        Icc c d ∈ 𝓝[Icc a b] t := by
  rw [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hS
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hS
  obtain ⟨V, asj, hV, hxV⟩ := mem_nhds_iff.mp (inter_mem hA (hU.mem_nhds hx))
  obtain ⟨c, d, hac, hct, htd, hdb, hC, iJ⟩ :=
    ija hat htb hB
  exact ⟨V, hV, hxV, fun _ hy => (asj hy).2, c, d, hac, hct, htd, hdb,
    fun z hz => hAB ⟨(asj hz.1).1, hC hz.2⟩, iJ⟩
end PoincareMT.k6
end
section
open Set Metric
open scoped ContDiff NNReal
namespace PoincareMT.k6
variable {E : Type*} [Qa E] [Qf ℝ E] [Qq E]
theorem vEV
    {f : ℝ → E → E} {a b : ℝ} {t₀ : Icc a b} {x₀ x : E} {A r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ x₀ A r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ MapsTo α (Icc a b) (closedBall x₀ A) ∧
      ∀ t ∈ Icc a b, Qx α (f t (α t)) (Icc a b) t := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, ?_, fun _ _ => α.compProj_mem_closedBall hf.mul_max_le, ?_⟩
  · rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply ODE.hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
theorem vEW
    {f : ℝ → E → E} {a b : ℝ} (hab : a < b) {t₀ : Icc a b}
    {x₀ : E} {A r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ A r L K)
    {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ A ⊆ U)
    (hsm : Qd ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ U)) :
    ∃ α : E × ℝ → E, Qh α (closedBall x₀ r ×ˢ Icc a b) ∧
      ∀ x ∈ closedBall x₀ r, α (x, t₀) = x ∧
        MapsTo (fun t => α (x, t)) (Icc a b) U ∧
        Qd ℝ ∞ (fun t => α (x, t)) (Icc a b) ∧
        ∀ t ∈ Icc a b,
          Qx (fun s => α (x, s)) (f t (α (x, t))) (Icc a b) t := by
  obtain ⟨α, hα, hc⟩ := hf.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨α, hc, ?_⟩
  intro x hx
  obtain ⟨β, hβ₀, vEX, hβ⟩ := vEV hf hx
  have hmap : MapsTo β (Icc a b) U := fun t ht => hball (vEX ht)
  have heq := lwf hab hU (Function.uncurry f) hsm hmap
    hβ (hα x hx).2 t₀.property (hβ₀.trans (hα x hx).1.symm)
  have o0k : MapsTo (fun t => α (x, t)) (Icc a b) U := by
    intro t ht
    rw [← heq ht]
    exact hmap ht
  exact ⟨(hα x hx).1, o0k,
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) hsm (hα x hx).2 o0k,
    (hα x hx).2⟩
end PoincareMT.k6
end
section
open Set MeasureTheory
open scoped intervalIntegral
namespace Poincare.Geometry.bY.ad8
structure lhm (T a b : ℝ) where
  hTa : T < a
  hab : a ≤ b
  f : ℝ → ℝ
  f' : ℝ → ℝ
  clN : ℝ → ℝ
  ffC : Qh f (Icc a b)
  ibl : Qh clN (Ioo a b)
  ibm : Qm clN volume a b
  derivative : ∀ t ∈ Ioo a b, Qc f (f' t) t
  differential : ∀ t ∈ Ioo a b,
    0 ≤ f' t + f t / (t - T) + clN t / 2 * f t
theorem lhm.integrated {T a b : ℝ}
    (H : lhm T a b) :
    H.f a * (a - T) *
        Real.exp (-(∫ t in a..b, H.clN t) / 2) ≤
      H.f b * (b - T) := by
  exact Poincare.ODE.uRm H.hTa H.hab
    H.ffC H.ibl H.ibm H.derivative
    H.differential
structure lhn (a b : ℝ) where
  hab : a ≤ b
  f : ℝ → ℝ
  f' : ℝ → ℝ
  clN : ℝ → ℝ
  ffC : Qh f (Icc a b)
  ibl : Qh clN (Ioo a b)
  ibm : Qm clN volume a b
  derivative : ∀ t ∈ Ioo a b, Qc f (f' t) t
  differential : ∀ t ∈ Ioo a b, 0 ≤ f' t + clN t / 2 * f t
theorem lhn.integrated {a b : ℝ}
    (H : lhn a b) :
    H.f a * Real.exp (-(∫ t in a..b, H.clN t) / 2) ≤ H.f b := by
  exact Poincare.ODE.uRn H.hab H.ffC
    H.ibl H.ibm H.derivative H.differential
end Poincare.Geometry.bY.ad8
end
section
open scoped BigOperators
namespace Poincare.bY.ad8
variable {I : Type*} [Fintype I]
lemma pmA
    (R : I → I → I → I → ℝ) (P : I → I → ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (cuj : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b, P a b = -P b a) (a b : I) :
    2 * (∑ d, ∑ e, R a d b e * P d e) =
      ∑ d, ∑ e, R a b d e * P d e := by
  have hpoint (d e : I) : R a b d e = R a d b e - R a e b d := by
    have h := cuj a d b e
    rw [hpair d b a e, hlast a e d b, fO b a d e] at h
    linarith only [h]
  have hswap : (∑ d, ∑ e, R a e b d * P d e) =
      -(∑ d, ∑ e, R a d b e * P d e) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    rw [hP e d]
    ring
  simp only [hpoint, sub_mul, Finset.sum_sub_distrib, hswap]
  ring
lemma wAG
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (cuj : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a) :
    4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) *
        U a b * W c) =
      8 * (∑ a, ∑ d, ∑ b, ∑ c, ∑ e, R a d c e * P d b e * U a b * W c) +
      2 * (∑ a, ∑ b, (∑ c, P a b c * W c) * (∑ d, ∑ e, R a b d e * U d e)) := by
  have hswap :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, R b d c e * P a d e * U a b * W c) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, R a d c e * P d b e * U a b * W c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    rw [hP b d e, hU b a]
    ring
  have mD :
      2 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, R a d b e * P d e c * U a b * W c) =
        ∑ a, ∑ b, (∑ c, P a b c * W c) * (∑ d, ∑ e, R a b d e * U d e) := by
    have hlocal (a b c : I) :
        2 * (∑ d, ∑ e, R a d b e * P d e c * U a b * W c) =
          ∑ d, ∑ e, R a b d e * P d e c * U a b * W c := by
      simpa only [Finset.sum_mul, mul_assoc] using congrArg
        (fun q : ℝ => q * U a b * W c)
        (pmA R (fun d e => P d e c)
          fO hlast hpair cuj (fun d e => hP d e c) a b)
    have hsum := congrArg
      (fun f : I → I → I → ℝ => ∑ a, ∑ b, ∑ c, f a b c)
      (funext fun a => funext fun b => funext (hlocal a b))
    simp only [← Finset.mul_sum] at hsum
    rw [hsum]
    let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
      { toFun := fun (a, b, c, d, e) => (d, e, c, a, b)
        invFun := fun (a, b, c, d, e) => (d, e, c, a, b)
        left_inv := by rintro ⟨a, b, c, d, e⟩; rfl
        right_inv := by rintro ⟨a, b, c, d, e⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, b, c, d, e) => R a b d e * P d e c * U a b * W c)
      (fun (a, b, c, d, e) => P a b c * W c * (R a b d e * U d e))
      (by rintro ⟨a, b, c, d, e⟩; dsimp [σ]; rw [hpair a b d e]; ring)
    simp only [Fintype.sum_prod_type] at he
    rw [he]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have horder :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, R a d c e * P d b e * U a b * W c) =
        ∑ a, ∑ d, ∑ b, ∑ c, ∑ e, R a d c e * P d b e * U a b * W c := by
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm_cycle
  simp only [add_mul, Finset.sum_add_distrib, hswap]
  rw [← horder]
  linarith only [mD]
lemma wAH
    (R : I → I → I → I → ℝ) (U : I → I → ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (cuj : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hU : ∀ a b, U a b = -U b a) :
    4 * (∑ a, ∑ b, ∑ c, ∑ d,
      (∑ e, ∑ f, R a e b f * R c e d f) * U a b * U c d) =
        ∑ e, ∑ f, (∑ a, ∑ b, R e f a b * U a b) ^ 2 := by
  classical
  have aCw (a e b f : I) : R a e b f = R e a f b := by
    rw [fO a e b f, hlast e a b f, neg_neg]
  have hlocal (e f : I) :
      2 * (∑ a, ∑ b, R a e b f * U a b) = ∑ a, ∑ b, R e f a b * U a b := by
    simpa only [aCw] using
      pmA R U fO hlast hpair cuj hU e f
  have horder :
      (∑ a, ∑ b, ∑ c, ∑ d, (∑ e, ∑ f, R a e b f * R c e d f) * U a b * U c d) =
        ∑ e, ∑ f, (∑ a, ∑ b, R a e b f * U a b) ^ 2 := by
    let σ : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      { toFun := fun (a, b, c, d, e, f) => (e, f, a, b, c, d)
        invFun := fun (e, f, a, b, c, d) => (a, b, c, d, e, f)
        left_inv := by rintro ⟨a, b, c, d, e, f⟩; rfl
        right_inv := by rintro ⟨e, f, a, b, c, d⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, b, c, d, e, f) => (R a e b f * R c e d f) * U a b * U c d)
      (fun (e, f, a, b, c, d) => (R a e b f * U a b) * (R c e d f * U c d))
      (by rintro ⟨a, b, c, d, e, f⟩; dsimp [σ]; ring)
    simp only [Fintype.sum_prod_type] at he
    simp only [Finset.sum_mul]
    rw [he]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [horder, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [← hlocal]
  ring
lemma wAI
    (R : I → I → I → I → ℝ) (U : I → I → ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (cuj : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hU : ∀ a b, U a b = -U b a) :
    let B := fun a b c d => ∑ e, ∑ f, R a e b f * R c e d f
    2 * (∑ a, ∑ b, ∑ c, ∑ d,
      (B a b c d - B a b d c - B a d b c + B a c b d) * U a b * U c d) =
      4 * (∑ a, ∑ e, ∑ b, ∑ c, ∑ f, ∑ d, R a e c f * R b e d f * U a b * U c d) +
      ∑ a, ∑ b, (∑ c, ∑ d, R a b c d * U c d) ^ 2 := by
  let B := fun a b c d => ∑ e, ∑ f, R a e b f * R c e d f
  have hswap (A : I → I → I → I → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ d, A a b d c * U a b * U c d) =
        -(∑ a, ∑ b, ∑ c, ∑ d, A a b c d * U a b * U c d) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    rw [hU d c]
    ring
  have hs₁ := hswap B
  have hs₂ := hswap (fun a b c d => B a c b d)
  have aek := wAH R U fO hlast hpair cuj hU
  have horder : (∑ a, ∑ b, ∑ c, ∑ d, B a c b d * U a b * U c d) =
      ∑ a, ∑ e, ∑ b, ∑ c, ∑ f, ∑ d, R a e c f * R b e d f * U a b * U c d := by
    classical
    let σ : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      { toFun := fun (a, b, c, d, e, f) => (a, e, b, c, f, d)
        invFun := fun (a, e, b, c, f, d) => (a, b, c, d, e, f)
        left_inv := by rintro ⟨a, b, c, d, e, f⟩; rfl
        right_inv := by rintro ⟨a, e, b, c, f, d⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, b, c, d, e, f) => (R a e c f * R b e d f) * U a b * U c d)
      (fun (a, e, b, c, f, d) => R a e c f * R b e d f * U a b * U c d)
      (by rintro ⟨a, b, c, d, e, f⟩; rfl)
    simpa only [B, Finset.sum_mul, Fintype.sum_prod_type] using he
  dsimp only
  change 2 * (∑ a, ∑ b, ∑ c, ∑ d,
    (B a b c d - B a b d c - B a d b c + B a c b d) * U a b * U c d) = _
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hs₁, hs₂, horder]
  dsimp only [B]
  linarith only [aek]
lemma wzb
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (cuj : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef) :
    let B := fun a b c d => ∑ e, ∑ f, R a e b f * R c e d f
    0 ≤ 2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b) -
      2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
      (∑ a, ∑ b, ∑ c, ∑ d, P c d a * P c d b * W a * W b) +
      4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) *
          U a b * W c) +
      2 * (∑ a, ∑ b, ∑ c, ∑ d,
        (B a b c d - B a b d c - B a d b c + B a c b d) * U a b * U c d) := by
  have hp := wAG R P U W
    fO hlast hpair cuj hP hU
  have hr := wAI R U
    fO hlast hpair cuj hU
  have hnonneg := wyC R P M U W hpair hP hU hQ
  have hPP : (∑ a, ∑ b, ∑ c, ∑ d, P c d a * P c d b * W a * W b) =
      ∑ c, ∑ d, (∑ a, P c d a * W a) ^ 2 := by
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro d _
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have aek :
      (∑ a, ∑ b, ((∑ c, P a b c * W c) + (∑ c, ∑ d, R a b c d * U c d)) ^ 2) =
      (∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2) +
      2 * (∑ a, ∑ b, (∑ c, P a b c * W c) * (∑ c, ∑ d, R a b c d * U c d)) +
      (∑ a, ∑ b, (∑ c, ∑ d, R a b c d * U c d) ^ 2) := by
    simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only at hr ⊢
  rw [hp, hr, hPP]
  rw [aek] at hnonneg
  linarith only [hnonneg]
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators
open Matrix
namespace Poincare.bY.ad8
variable {I : Type*} [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
lemma wzI {A : Matrix I I ℝ} (hA : A.PosSemidef)
    (z : I → ℝ) (hz : z ⬝ᵥ (A *ᵥ z) = 0) (L : Matrix I I ℝ) :
    z ⬝ᵥ ((L * A + A * L.transpose) *ᵥ z) = 0 := by
  have hzero : A *ᵥ z = 0 :=
    (hA.dotProduct_mulVec_zero_iff z).mp (by simpa only [star_trivial] using hz)
  have hleft : z ᵥ* A = 0 := by
    ext i
    have hs (j) : A j i = A i j := by simpa only [star_trivial] using hA.1.apply i j
    simpa only [vecMul, mulVec, dotProduct, hs, mul_comm] using congrFun hzero i
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, hzero, mulVec_zero, dotProduct_zero,
    zero_add, ← mulVec_mulVec, dotProduct_mulVec, hleft, zero_dotProduct]
lemma wyM
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U C : I → I → ℝ) (W : I → ℝ)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef)
    (aag : (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) = 0) :
    (∑ a, ∑ b, (∑ e, (C a e * M e b + C b e * M a e)) * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c,
        (∑ e, (C a e * P e b c + C b e * P a e c + C c e * P a b e)) * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, (C a e * R e b c d + C b e * R a e c d +
          C c e * R a b e d + C d e * R a b c e)) * U a b * U c d) = 0 := by
  let A : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ := Matrix.fromBlocks
    (fun ac bd => R ac.1 ac.2 bd.1 bd.2) (fun ac d => P ac.1 ac.2 d)
    (fun c bd => P bd.1 bd.2 c) M
  let L : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ := Matrix.fromBlocks
    (fun ac bd => (if ac.2 = bd.2 then C ac.1 bd.1 else 0) +
      (if ac.1 = bd.1 then C ac.2 bd.2 else 0)) 0 0 C
  let S : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ := Matrix.fromBlocks
    (fun ac bd => ∑ e, (C ac.1 e * R e ac.2 bd.1 bd.2 +
      C ac.2 e * R ac.1 e bd.1 bd.2 + C bd.1 e * R ac.1 ac.2 e bd.2 +
      C bd.2 e * R ac.1 ac.2 bd.1 e))
    (fun ac d => ∑ e, (C ac.1 e * P e ac.2 d + C ac.2 e * P ac.1 e d +
      C d e * P ac.1 ac.2 e))
    (fun c bd => ∑ e, (C bd.1 e * P e bd.2 c + C bd.2 e * P bd.1 e c +
      C c e * P bd.1 bd.2 e))
    (fun a b => ∑ e, (C a e * M e b + C b e * M a e))
  have hS : L * A + A * L.transpose = S := by
    ext (ac | a) (bd | b) <;>
      simp only [L, A, S, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add, add_mul, mul_add, ite_mul, mul_ite,
        Finset.sum_add_distrib, Finset.sum_ite_irrel,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    all_goals simp only [mul_comm, add_comm, add_assoc]
  let z : ((I × I) ⊕ I) → ℝ := Sum.elim (fun ac => U ac.1 ac.2) W
  have hz : z ⬝ᵥ (A *ᵥ z) = 0 :=
    (fTY R P M U W).trans aag
  have h := wzI hQ z hz L
  rw [hS] at h
  have heval := fTY
    (fun a b c d => ∑ e, (C a e * R e b c d + C b e * R a e c d +
      C c e * R a b e d + C d e * R a b c e))
    (fun a b c => ∑ e, (C a e * P e b c + C b e * P a e c + C c e * P a b e))
    (fun a b => ∑ e, (C a e * M e b + C b e * M a e)) U W
  exact heval.symm.trans h
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Poincare.bY.ad8
variable {I : Type*} [Fintype I]
theorem pmh
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hM : ∀ a b, M a b = M b a)
    (hQ : ∀ z : Qe ℝ ((I × I) ⊕ I), ‖z‖ = 1 →
      (∀ a b, z (Sum.inl (a, b)) = -z (Sum.inl (b, a))) →
      0 ≤ (∑ a, ∑ b, M a b * z (Sum.inr a) * z (Sum.inr b)) +
        2 * (∑ a, ∑ b, ∑ c,
          P a b c * z (Sum.inl (a, b)) * z (Sum.inr c)) +
        (∑ a, ∑ b, ∑ c, ∑ d,
          R a b c d * z (Sum.inl (a, b)) * z (Sum.inl (c, d)))) :
    (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef := by
  apply wyE R P M hR fO hlast hP hM
  intro U W hU
  let z : Qe ℝ ((I × I) ⊕ I) :=
    WithLp.toLp 2 (Sum.elim (fun ab => U ab.1 ab.2) W)
  by_cases hz : z = 0
  · have hu (a b) : U a b = 0 := congrArg (fun z : Qe ℝ ((I × I) ⊕ I) =>
      z (Sum.inl (a, b))) hz
    have hw (a) : W a = 0 := congrArg (fun z : Qe ℝ ((I × I) ⊕ I) =>
      z (Sum.inr a)) hz
    simp only [hu, hw, mul_zero, Finset.sum_const_zero, add_zero, le_refl]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let v : Qe ℝ ((I × I) ⊕ I) := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := by
      simp only [v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have bgF (a b) : v (Sum.inl (a, b)) = -v (Sum.inl (b, a)) := by
      change ‖z‖⁻¹ * U a b = -(‖z‖⁻¹ * U b a)
      rw [hU a b, mul_neg]
    have h := hQ v hv bgF
    change 0 ≤ (∑ a, ∑ b, M a b * (‖z‖⁻¹ * W a) * (‖z‖⁻¹ * W b)) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * (‖z‖⁻¹ * U a b) * (‖z‖⁻¹ * W c)) +
      (∑ a, ∑ b, ∑ c, ∑ d,
        R a b c d * (‖z‖⁻¹ * U a b) * (‖z‖⁻¹ * U c d)) at h
    have hmul (a b c : ℝ) : a * (‖z‖⁻¹ * b) * (‖z‖⁻¹ * c) =
        ‖z‖⁻¹ ^ 2 * (a * b * c) := by ring
    simp only [hmul, ← Finset.mul_sum] at h
    have heq (a b c : ℝ) :
        ‖z‖⁻¹ ^ 2 * a + 2 * (‖z‖⁻¹ ^ 2 * b) + ‖z‖⁻¹ ^ 2 * c =
          ‖z‖⁻¹ ^ 2 * (a + 2 * b + c) := by ring
    rw [heq] at h
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero (inv_ne_zero hn))).mp h
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open Set
namespace PoincareMT.aaI
theorem wqf
    {E : Type*} [Qa E] [Qf ℝ E]
    {f : ℝ → E} {a C K D : ℝ}
    (hcont : Qh f (Icc a 0))
    (hf : ∀ t ∈ Ioo a 0, Qv ℝ f t)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (oC : ‖f 0‖ ≤ D)
    (hbound : ∀ t ∈ Ioo a 0, ‖deriv f t‖ ≤ C + K * ‖f t‖)
    {t : ℝ} (ht : t ∈ Icc a 0) :
    ‖f t‖ ≤ max D 1 * Real.exp ((C + K) * |t|) := by
  have ha : a ≤ 0 := ht.1.trans ht.2
  rcases ha.eq_or_lt with ha | ha
  · have ht0 : t = 0 := le_antisymm ht.2 (ha ▸ ht.1)
    simpa [ht0] using oC.trans (le_max_left D 1)
  have aAb {s u : ℝ} (hs : s ∈ Ioo a 0) (hu : u ∈ Ioo a 0) :
      ‖f s‖ ≤ max ‖f u‖ 1 * Real.exp ((C + K) * |s - u|) := by
    let g : ℝ → E := fun v => f (v + u)
    have hmem {v : ℝ} (hv : v ∈ Ioo (a - u) (-u)) : v + u ∈ Ioo a 0 := by
      constructor <;> linarith [hv.1, hv.2]
    have hg {v : ℝ} (hv : v ∈ Ioo (a - u) (-u)) :
        Qc g (deriv f (v + u)) v := by
      simpa only [g, Function.comp_def, id_eq, one_smul] using
        (hf _ (hmem hv)).hasDerivAt.scomp v ((hasDerivAt_id v).add_const u)
    have h := fgB
      (convex_Ioo (a - u) (-u))
      (show (0 : ℝ) ∈ Ioo (a - u) (-u) by constructor <;> linarith [hu.1, hu.2])
      (fun v hv => (hg hv).differentiableAt) hC hK
      (show ‖g 0‖ ≤ ‖f u‖ by simp [g])
      (fun v hv => (hg hv).deriv ▸ hbound _ (hmem hv))
      (show s - u ∈ Ioo (a - u) (-u) by constructor <;> linarith [hs.1, hs.2])
    simpa [g] using h
  have hinterior {s : ℝ} (hs : s ∈ Ioo a 0) :
      ‖f s‖ ≤ max D 1 * Real.exp ((C + K) * |s|) := by
    have hzero : (0 : ℝ) ∈ closure (Ioo a 0) := by
      rw [closure_Ioo ha.ne]
      exact ⟨ha.le, le_rfl⟩
    have hright : ContinuousWithinAt
        (fun u => max ‖f u‖ 1 * Real.exp ((C + K) * |s - u|)) (Ioo a 0) 0 := by
      have hc := (hcont 0 ⟨ha.le, le_rfl⟩).mono Ioo_subset_Icc_self
      fun_prop
    have h := ContinuousWithinAt.closure_le hzero continuousWithinAt_const hright
      (fun u hu => aAb hs hu)
    have h' : ‖f s‖ ≤ max ‖f 0‖ 1 * Real.exp ((C + K) * |s|) := by simpa using h
    exact h'.trans
      (mul_le_mul_of_nonneg_right (max_le_max oC le_rfl) (Real.exp_nonneg _))
  have bWK : t ∈ closure (Ioo a 0) := by rwa [closure_Ioo ha.ne]
  apply ContinuousWithinAt.closure_le bWK
    ((hcont t ht).norm.mono Ioo_subset_Icc_self)
    (by fun_prop)
  exact fun s hs => hinterior hs
end PoincareMT.aaI
end
section
open Set Filter Metric
open scoped Topology ContDiff Pointwise
namespace Poincare.air
variable {E F : Type*} [Qa E] [Qf ℝ E]
  [Qa F] [Qf ℝ F]
private theorem ioX {ρ : ℝ} (hρ : 0 < ρ) :
    Jd ℝ (closedBall (0 : E) ρ) := by
  apply uniqueDiffOn_convex (convex_closedBall 0 ρ)
  rw [interior_closedBall (0 : E) hρ.ne']
  exact ⟨0, by simpa using hρ⟩
theorem piT
    {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ × E → F)
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall 0 ρ))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ ball 0 ρ) (r : ℕ) :
    iteratedFDeriv ℝ r (fun y => f (t, y)) x =
      (iteratedFDerivWithin ℝ r f (Iic 0 ×ˢ closedBall 0 ρ) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let a : ℝ × E := (t, 0)
  let ι : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let S : Set (ℝ × E) := Iic (-t) ×ˢ closedBall 0 ρ
  have hball := ioX (E := E) hρ
  have hS : Jd ℝ S := (uniqueDiffOn_Iic (-t)).prod hball
  have hpre : ι ⁻¹' S = closedBall (0 : E) ρ := by
    ext y
    simp [ι, S, neg_nonneg.mpr ht]
  have hshift : Qd ℝ ∞ (fun z : ℝ × E => f (a + z)) S := by
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    refine ⟨?_, by simpa [a] using hz.2⟩
    change t + z.1 ≤ 0
    have cuF : z.1 ≤ -t := hz.1
    linarith
  have hιx : ι x ∈ S := by
    exact ⟨neg_nonneg.mpr ht, ball_subset_closedBall hx⟩
  have hr : (r : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)
  have hcomp := ι.iteratedFDerivWithin_comp_right hshift hS
    (hpre ▸ hball) hιx hr
  have hset : a +ᵥ S = Iic 0 ×ˢ closedBall (0 : E) ρ := by
    ext z
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp only [S, a, mem_prod, mem_Iic, Prod.fst_add, Prod.fst_neg,
      Prod.snd_add, Prod.snd_neg, neg_zero, zero_add, vadd_eq_add]
    constructor <;> intro hz <;> exact ⟨by linarith [hz.1], hz.2⟩
  have sO : Qd ℝ ∞ (fun y => f (t, y)) (closedBall 0 ρ) := by
    exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩)
  have lHG := sO.contDiffAt
    (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
  rw [hpre] at hcomp
  rw [iteratedFDerivWithin_comp_add_left, hset] at hcomp
  simpa [a, ι, Function.comp_def,
    iteratedFDerivWithin_eq_iteratedFDeriv hball (lHG.of_le hr)
      (ball_subset_closedBall hx)] using hcomp
theorem piU
    {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ × E → F)
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall 0 ρ))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ closedBall 0 ρ) :
    derivWithin (fun s => f (s, x)) (Iic 0) t =
      iteratedFDerivWithin ℝ 1 f (Iic 0 ×ˢ closedBall 0 ρ) (t, x)
        (fun _ => (1, 0)) := by
  have hu := (uniqueDiffOn_Iic 0).prod (ioX (E := E) hρ)
  have hd := (hf (t, x) ⟨ht, hx⟩).differentiableWithinAt (by simp)
  have hs : Qx (fun s : ℝ => (s, x)) (1, 0) (Iic 0) t :=
    (hasDerivWithinAt_id t (Iic 0)).prodMk (hasDerivWithinAt_const t (Iic 0) x)
  have hmap : MapsTo (fun s : ℝ => (s, x)) (Iic 0) (Iic 0 ×ˢ closedBall 0 ρ) :=
    fun s hs => ⟨hs, hx⟩
  have hc := hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hs hmap
  simpa only [Function.comp_def, iteratedFDerivWithin_one_apply (hu (t, x) ⟨ht, hx⟩)]
    using hc.derivWithin (uniqueDiffOn_Iic 0 t ht)
theorem piV
    {α : Type*} {l : Filter α} {ρ : ℝ} (hρ : 0 < ρ)
    (fseq : α → ℝ × E → F) (f : ℝ × E → F)
    (hseq : ∀ k, Qd ℝ ∞ (fseq k) (Iic 0 ×ˢ closedBall 0 ρ))
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall 0 ρ))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ ball 0 ρ) (r : ℕ)
    (h : Tendsto (fun k => iteratedFDerivWithin ℝ r (fseq k)
      (Iic 0 ×ˢ closedBall 0 ρ) (t, x)) l
      (𝓝 (iteratedFDerivWithin ℝ r f (Iic 0 ×ˢ closedBall 0 ρ) (t, x)))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y => fseq k (t, y)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => f (t, y)) x)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := F) (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ E)
  simpa only [piT hρ _ hf ht hx,
    piT hρ _ (hseq _) ht hx, Function.comp_def,
    P, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    using P.continuous.continuousAt.tendsto.comp h
theorem piW
    {α : Type*} {l : Filter α} {ρ : ℝ} (hρ : 0 < ρ)
    (fseq : α → ℝ × E → F) (f : ℝ × E → F)
    (hseq : ∀ k, Qd ℝ ∞ (fseq k) (Iic 0 ×ˢ closedBall 0 ρ))
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall 0 ρ))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ closedBall 0 ρ)
    (h : Tendsto (fun k => iteratedFDerivWithin ℝ 1 (fseq k)
      (Iic 0 ×ˢ closedBall 0 ρ) (t, x)) l
      (𝓝 (iteratedFDerivWithin ℝ 1 f (Iic 0 ×ˢ closedBall 0 ρ) (t, x)))) :
    Tendsto (fun k => derivWithin (fun s => fseq k (s, x)) (Iic 0) t) l
      (𝓝 (derivWithin (fun s => f (s, x)) (Iic 0) t)) := by
  simpa only [piU hρ _ hf ht hx,
    piU hρ _ (hseq _) ht hx, Function.comp_def]
    using (continuous_eval_const (fun _ : Fin 1 => (1, (0 : E)))).continuousAt.tendsto.comp h
theorem wqn
    {α : Type*} {l : Filter α} {ρ : ℝ} (hρ : 0 < ρ)
    (fseq : α → ℝ × E → F) (f : ℝ × E → F)
    (hseq : ∀ k, Qd ℝ ∞ (fseq k) (Iic 0 ×ˢ closedBall 0 ρ))
    (hf : Qd ℝ ∞ f (Iic 0 ×ˢ closedBall 0 ρ))
    (h : ∀ r K, Jb K → K ⊆ Iic 0 ×ˢ closedBall (0 : E) ρ →
      Je
        (fun k => iteratedFDerivWithin ℝ r (fseq k) (Iic 0 ×ˢ closedBall 0 ρ))
        (iteratedFDerivWithin ℝ r f (Iic 0 ×ˢ closedBall 0 ρ)) l K)
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ ball 0 ρ) :
    (∀ r, Tendsto (fun k => iteratedFDeriv ℝ r (fun y => fseq k (t, y)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => f (t, y)) x))) ∧
    Tendsto (fun k => derivWithin (fun s => fseq k (s, x)) (Iic 0) t) l
      (𝓝 (derivWithin (fun s => f (s, x)) (Iic 0) t)) := by
  have hp : (t, x) ∈ Iic 0 ×ˢ closedBall (0 : E) ρ :=
    ⟨ht, ball_subset_closedBall hx⟩
  have hc (r : ℕ) := (h r {(t, x)} isCompact_singleton
    (singleton_subset_iff.mpr hp)).tendsto_at (mem_singleton (t, x))
  exact ⟨fun r => piV hρ fseq f hseq hf ht hx r (hc r),
    piW hρ fseq f hseq hf ht
      (ball_subset_closedBall hx) (hc 1)⟩
end Poincare.air
end
section
open Set Filter
open scoped Topology
namespace Poincare.air.alU
variable {X : Type*} [Qz X]
theorem wq9
    (f : X → ℝ) (x z y : X)
    (be4 : ∀ᶠ a : ℝ in 𝓝 1, ∃ w : X,
      dist x w ^ 2 = 2 * a ^ 2 * f z + 2 * f x -
        a * (2 * f z + 2 * f x - dist x z ^ 2) ∧
      dist y w ^ 2 = 2 * a ^ 2 * f z + 2 * f y -
        a * (2 * f z + 2 * f y - dist y z ^ 2))
    (hxz : 0 < dist x z) (hzy : 0 < dist z y)
    (aAb : dist x y = dist x z + dist z y) :
    dist x y * f z = dist z y * f x + dist x z * f y -
      dist x y * dist x z * dist z y / 2 := by
  let P : X → ℝ → ℝ := fun p a =>
    2 * a ^ 2 * f z + 2 * f p - a * (2 * f z + 2 * f p - dist p z ^ 2)
  have dDP (p : X) : P p 1 = dist p z ^ 2 := by dsimp [P]; ring
  have eSM (p : X) : Real.sqrt (P p 1) = dist p z := by
    rw [dDP, Real.sqrt_sq dist_nonneg]
  have cQ9 (p : X) : Qc (P p)
      (2 * f z - 2 * f p + dist p z ^ 2) 1 := by
    convert! ((((hasDerivAt_id (1 : ℝ)).pow 2).const_mul 2 |>.mul_const (f z)).add
      (hasDerivAt_const 1 (2 * f p)) |>.sub
      ((hasDerivAt_id 1).mul_const (2 * f z + 2 * f p - dist p z ^ 2))) using 1
    norm_num
    ring
  have hPx : P x 1 ≠ 0 := by rw [dDP]; exact pow_ne_zero 2 hxz.ne'
  have hPy : P y 1 ≠ 0 := by
    rw [dDP, dist_comm y z]
    exact pow_ne_zero 2 hzy.ne'
  let L : ℝ → ℝ := fun a => Real.sqrt (P x a) + Real.sqrt (P y a)
  have hmin : IsLocalMin L 1 := by
    filter_upwards [be4] with a ha
    obtain ⟨w, hxw, hyw⟩ := ha
    change Real.sqrt (P x 1) + Real.sqrt (P y 1) ≤
      Real.sqrt (P x a) + Real.sqrt (P y a)
    rw [eSM x, eSM y, dist_comm y z, ← aAb,
      show P x a = dist x w ^ 2 from hxw.symm,
      show P y a = dist y w ^ 2 from hyw.symm,
      Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, dist_comm y w]
    exact dist_triangle x w y
  have hzero := hmin.hasDerivAt_eq_zero
    (((cQ9 x).sqrt hPx).add ((cQ9 y).sqrt hPy))
  rw [eSM x, eSM y, dist_comm y z] at hzero
  have hcancel :
      (2 * f z - 2 * f x + dist x z ^ 2) * dist z y +
      (2 * f z - 2 * f y + dist z y ^ 2) * dist x z = 0 := by
    field_simp [hxz.ne', hzy.ne'] at hzero
    nlinarith [hzero]
  rw [aAb]
  nlinarith [hcancel]
theorem oPY
    (f : X → ℝ) (x z y : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hxz : dist x z = t * dist x y) (hzy : dist z y = (1 - t) * dist x y)
    (be4 : 0 < dist x z → 0 < dist z y →
      ∀ᶠ a : ℝ in 𝓝 1, ∃ w : X,
        dist x w ^ 2 = 2 * a ^ 2 * f z + 2 * f x -
          a * (2 * f z + 2 * f x - dist x z ^ 2) ∧
        dist y w ^ 2 = 2 * a ^ 2 * f z + 2 * f y -
          a * (2 * f z + 2 * f y - dist y z ^ 2)) :
    f z = (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2 / 2 := by
  by_cases hxy : dist x y = 0
  · have hzx : z = x := (dist_eq_zero.mp (hxz.trans (by simp [hxy]))).symm
    have hyx : y = x := (dist_eq_zero.mp hxy).symm
    subst z
    subst y
    simp only [dist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      zero_div, sub_zero]
    ring
  have io3 : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
  by_cases ht0 : t = 0
  · have hzx : z = x := (dist_eq_zero.mp (hxz.trans (by simp [ht0]))).symm
    subst z
    simp [ht0]
  by_cases ht1 : t = 1
  · have eaB : z = y := dist_eq_zero.mp (hzy.trans (by simp [ht1]))
    subst z
    simp [ht1]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have lHU : t < 1 := lt_of_le_of_ne ht.2 ht1
  have jMa : 0 < dist x z := by rw [hxz]; exact mul_pos htpos io3
  have jMb : 0 < dist z y := by rw [hzy]; exact mul_pos (sub_pos.mpr lHU) io3
  have aAb : dist x y = dist x z + dist z y := by rw [hxz, hzy]; ring
  have h := wq9 f x z y
    (be4 jMa jMb) jMa jMb aAb
  rw [hxz, hzy] at h
  apply mul_left_cancel₀ hxy
  nlinarith [h]
end Poincare.air.alU
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.air.alU
theorem wue
    {ι : Type*} {A : ι → Type*} [∀ i, Qz (A i)] [∀ i, CompactSpace (A i)]
    {B : Type*} [Qz B] [CompactSpace B]
    (f : ℕ → ∀ i, A i → B) (D : ∀ i j, A i → A j → ℝ)
    (hdiag : ∀ i, TendstoUniformly
      (fun k (z : A i × A i) => dist (f k i z.1) (f k i z.2))
      (fun z => dist z.1 z.2) atTop)
    (mD : ∀ i j x y, Tendsto (fun k => dist (f k i x) (f k j y))
      atTop (𝓝 (D i j x y))) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ ∃ e : ∀ i, A i → B,
      (∀ i, Isometry (e i)) ∧
      (∀ i, TendstoUniformly (fun k => f k i) (e i) (U : Filter ℕ)) ∧
      (∀ i j x y, dist (e i x) (e j y) = D i j x y) ∧
      ∀ i y, (∀ ε > 0, ∀ᶠ k in atTop, ∃ x, dist (f k i x) y < ε) → y ∈ range (e i) := by
  obtain ⟨e, _, he⟩ :=
    (isCompact_univ : Jb (univ : Set (∀ i, A i → B))).exists_mapClusterPt
      (f := atTop) (u := f) (by simp)
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp he
  have hpoint (i : ι) (x : A i) :
      Tendsto (fun k => f k i x) (U : Filter ℕ) (𝓝 (e i x)) :=
    (continuous_apply x).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp hlim)
  have evI (i : ι) : Isometry (e i) := by
    apply Isometry.of_dist_eq
    intro x y
    exact tendsto_nhds_unique ((hpoint i x).dist (hpoint i y))
      (((hdiag i).tendsto_at (x, y)).mono_left hU)
  have huniform (i : ι) : TendstoUniformly (fun k => f k i) (e i) (U : Filter ℕ) := by
    apply pkc (evI i) (hpoint i)
    rw [Metric.tendstoUniformly_iff]
    exact fun ε hε => hU (Metric.tendstoUniformly_iff.mp (hdiag i) ε hε)
  refine ⟨U, hU, e, evI, huniform, ?_, ?_⟩
  · intro i j x y
    exact tendsto_nhds_unique ((hpoint i x).dist (hpoint j y)) ((mD i j x y).mono_left hU)
  · intro i y hy
    exact lIA (evI i).continuous (huniform i)
      (fun ε hε => hU (hy ε hε))
end Poincare.air.alU
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.air.alU
variable {A B ι : Type*} [Qz A] [Qz B]
theorem wtC [CompactSpace A]
    (X : ι → Type*) [∀ k, Qz (X k)]
    (Φ : ∀ k, A → X k) (R : ∀ k, X k → B → Prop)
    (ψ : ι → A → B) (e : A → B) (o : A) {ρ : ℝ}
    {l : Filter ι} [l.NeBot]
    (he : Qj e) (hlim : TendstoUniformly ψ e l)
    (ε : ι → ℝ) (hε : Tendsto ε l (𝓝 0))
    (b1Y : ∀ᶠ k in l, ∀ x : A, R k (Φ k x) (ψ k x))
    (hdist : ∀ᶠ k in l, ∀ (x y : X k) (z w : B),
      R k x z → R k y w → |dist x y - dist z w| ≤ ε k)
    (hcover : ∀ᶠ k in l, ∀ y : B, ∃ x : X k, R k x y)
    (lC : ∀ᶠ k in l, ∀ y : X k,
      dist (Φ k o) y < ρ → ∃ x : A, Φ k x = y) :
    Metric.ball (e o) ρ ⊆ range e := by
  intro y hy
  have lU : dist (e o) y < ρ := by
    simpa only [Metric.mem_ball, dist_comm] using hy
  let margin := ρ - dist (e o) y
  have aby : 0 < margin := sub_pos.mpr lU
  apply lIA he hlim
  intro η hη
  have hcenter : ∀ᶠ k in l, dist (ψ k o) (e o) < margin / 3 :=
    Metric.tendsto_nhds.mp (hlim.tendsto_at o) _ (by positivity)
  have cQ : ∀ᶠ k in l, ε k < margin / 3 :=
    hε.eventually_lt_const (by positivity)
  have yJ : ∀ᶠ k in l, ε k < η := hε.eventually_lt_const hη
  filter_upwards [b1Y, hdist, hcover, lC, hcenter, cQ, yJ]
    with k pkk fkL bqR eSV wtD wtE d8x
  obtain ⟨q, hq⟩ := bqR y
  have wtF := fkL (Φ k o) q (ψ k o) y (pkk o) hq
  have hsource : dist (Φ k o) q < ρ := by
    have j4 := (le_abs_self (dist (Φ k o) q - dist (ψ k o) y)).trans wtF
    have adp := dist_triangle (ψ k o) (e o) y
    dsimp only [margin] at wtD wtE
    linarith
  obtain ⟨x, hx⟩ := eSV q hsource
  have dTD : R k (Φ k x) y := hx ▸ hq
  have lZ := fkL (Φ k x) (Φ k x) (ψ k x) y (pkk x) dTD
  simp only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at lZ
  exact ⟨x, lZ.trans_lt d8x⟩
end Poincare.air.alU
end
end
section
noncomputable section
open Set
open scoped Topology
namespace Poincare.air.alU
theorem wt9
    {A B : Type*} [Qz A] [Qz B]
    {K : Set A} {p : A} (hp : p ∈ interior K)
    (e : K → B) (he : Isometry e) {ρ : ℝ} (hρ : 0 < ρ)
    (hcover : Metric.ball (e ⟨p, interior_subset hp⟩) ρ ⊆ range e) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧
      ∃ (hrK : Metric.ball p r ⊆ K) (F : Qp A B),
        F.source = Metric.ball p r ∧
        F.target = Metric.ball (e ⟨p, interior_subset hp⟩) r ∧
        F p = e ⟨p, interior_subset hp⟩ ∧
        (∀ x (hx : x ∈ Metric.ball p r), F x = e ⟨x, hrK hx⟩) ∧
        (∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, dist (F x) (F y) = dist x y) ∧
        (∀ x ∈ Metric.ball (e ⟨p, interior_subset hp⟩) r,
          ∀ y ∈ Metric.ball (e ⟨p, interior_subset hp⟩) r,
          dist (F.symm x) (F.symm y) = dist x y) := by
  obtain ⟨R, hR, hRK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have kF : 0 < R / 2 := half_pos hR
  have hclosed : Metric.closedBall p (R / 2) ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRK
  let e₀ : Metric.closedBall p (R / 2) → B := fun x => e ⟨x.1, hclosed x.property⟩
  have he₀ : Isometry e₀ := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    exact he.dist_eq _ _
  let r := min ρ (R / 2 / 2)
  have hr : 0 < r := lt_min hρ (half_pos kF)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrR : r < R / 2 := (min_le_right _ _).trans_lt (half_lt_self kF)
  have hrK : Metric.ball p r ⊆ K :=
    (Metric.ball_subset_closedBall).trans ((Metric.closedBall_subset_closedBall hrR.le).trans hclosed)
  have a5N : Metric.ball (e₀ ⟨p, Metric.mem_closedBall_self kF.le⟩) r ⊆ range e₀ := by
    intro y hy
    have hyρ : y ∈ Metric.ball (e ⟨p, interior_subset hp⟩) ρ :=
      (Metric.ball_subset_ball hrρ) hy
    obtain ⟨x, hx⟩ := hcover hyρ
    have apn : x.1 ∈ Metric.closedBall p (R / 2) := by
      have hd := he.dist_eq x ⟨p, interior_subset hp⟩
      change dist (e x) (e ⟨p, interior_subset hp⟩) = dist x.1 p at hd
      change dist x.1 p ≤ R / 2
      rw [← hd, hx]
      exact hy.le.trans hrR.le
    exact ⟨⟨x.1, apn⟩, hx⟩
  let F := dTC p kF e₀ he₀ hr hrR a5N
  refine ⟨r, hr, hrρ, hrK, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lIx p kF e₀ he₀ hr hrR a5N
  · exact lIy p kF e₀ he₀ hr hrR a5N
  · exact wti p kF e₀ he₀ hr hrR a5N
  · intro x hx
    exact jMq p kF e₀ he₀ hr hrR a5N hx
  · intro x hx y hy
    exact pj5 p kF e₀ he₀ hr hrR a5N hx hy
  · intro x hx y hy
    exact wtj p kF e₀ he₀ hr hrR a5N hx hy
end Poincare.air.alU
end
end
section
open Filter Set
open scoped Topology
namespace Poincare.air.alU
open Splitting (bMq)
private theorem wro {X : Type*} [Qz X]
    (minus plus : ℝ → X) (hzero : minus 0 = plus 0)
    (aec : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (minus s) (minus t) = |s - t|)
    (aeB : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (plus s) (plus t) = |s - t|)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -1 ≤ bMq minus plus a b ∧
      bMq minus plus a b ≤ 1 := by
  have hm : dist (minus a) (minus 0) = a := by
    rw [aec a ha.le 0 le_rfl, sub_zero, abs_of_nonneg ha.le]
  have hp : dist (plus b) (minus 0) = b := by
    rw [hzero, aeB b hb.le 0 le_rfl, sub_zero, abs_of_nonneg hb.le]
  have j4 : dist (minus a) (plus b) ≤ a + b := by
    simpa only [hm, dist_comm (minus 0) (plus b), hp] using
      dist_triangle (minus a) (minus 0) (plus b)
  have hleft : a ≤ dist (minus a) (plus b) + b := by
    simpa only [hm, hp] using dist_triangle (minus a) (plus b) (minus 0)
  have hright : b ≤ dist (minus a) (plus b) + a := by
    simpa only [hm, hp, dist_comm (plus b) (minus a)] using
      dist_triangle (plus b) (minus a) (minus 0)
  have jG : |a - b| ≤ dist (minus a) (plus b) := by
    rw [abs_le]
    constructor <;> linarith
  have ae6Z := pow_le_pow_left₀ dist_nonneg j4 2
  have wrp := pow_le_pow_left₀ (abs_nonneg (a - b)) jG 2
  rw [sq_abs] at wrp
  have hden : 0 < 2 * a * b := by positivity
  constructor
  · rw [bMq, le_div_iff₀ hden]
    nlinarith
  · rw [bMq, div_le_iff₀ hden]
    nlinarith
private theorem lH0 {X : Type*} [Qz X]
    (minus plus : ℝ → X)
    (mK : ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
        s ^ 2 + t ^ 2 - 2 * s * t * bMq minus plus a b ≤
          dist (minus s) (plus t) ^ 2)
    {a b s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hsa : s ≤ a) (htb : t ≤ b) :
    bMq minus plus s t ≤ bMq minus plus a b := by
  have h := mK a b (hs.trans_le hsa) (ht.trans_le htb)
    s ⟨hs.le, hsa⟩ t ⟨ht.le, htb⟩
  rw [bMq, div_le_iff₀ (by positivity : 0 < 2 * s * t)]
  nlinarith
theorem lHV {X : Type*} [Qz X]
    (minus plus : ℝ → X) (hzero : minus 0 = plus 0)
    (aec : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (minus s) (minus t) = |s - t|)
    (aeB : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (plus s) (plus t) = |s - t|)
    (mK : ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
        s ^ 2 + t ^ 2 - 2 * s * t * bMq minus plus a b ≤
          dist (minus s) (plus t) ^ 2) :
    ∃ q ∈ Icc (-1 : ℝ) 1, ∀ r s : ℝ, 0 < r → 0 < s →
      Tendsto (fun L : ℝ => bMq minus plus (r * L) (s * L))
        atTop (𝓝 q) ∧
      Tendsto (fun L : ℝ => dist (minus (r * L)) (plus (s * L)) / L)
        atTop (𝓝 (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * q))) := by
  let f : ℝ → ℝ := fun L => bMq minus plus (max L 1) (max L 1)
  have hfmono : Monotone f := by
    intro a b hab
    exact lH0 minus plus mK
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (max_le_max_right _ hab) (max_le_max_right _ hab)
  have lH1 (L : ℝ) : -1 ≤ f L ∧ f L ≤ 1 :=
    wro minus plus hzero aec aeB
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hfbdd : BddAbove (range f) := ⟨1, by rintro _ ⟨L, rfl⟩; exact (lH1 L).2⟩
  let q := ⨆ L, f L
  have hf : Tendsto f atTop (𝓝 q) := tendsto_atTop_ciSup hfmono hfbdd
  have hq : q ∈ Icc (-1 : ℝ) 1 := by
    exact ⟨le_trans (lH1 0).1 (le_ciSup hfbdd 0), ciSup_le (fun L => (lH1 L).2)⟩
  refine ⟨q, hq, ?_⟩
  intro r s hr hs
  have hmin : 0 < min r s := lt_min hr hs
  have hmax : 0 < max r s := hr.trans_le (le_max_left _ _)
  have pjj : Tendsto (fun L : ℝ => min r s * L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hmin).2 tendsto_id
  have wrq : Tendsto (fun L : ℝ => max r s * L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hmax).2 tendsto_id
  have hcos : Tendsto (fun L : ℝ =>
      bMq minus plus (r * L) (s * L)) atTop (𝓝 q) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hf.comp pjj) (hf.comp wrq)
    · filter_upwards [pjj.eventually_ge_atTop 1, eventually_ge_atTop (0 : ℝ)] with L hL hL0
      change bMq minus plus (max (min r s * L) 1)
        (max (min r s * L) 1) ≤ _
      rw [max_eq_left hL]
      exact lH0 minus plus mK (zero_lt_one.trans_le hL)
        (zero_lt_one.trans_le hL) (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact lH0 minus plus mK (mul_pos hr hL) (mul_pos hs hL)
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le).trans (le_max_left _ _))
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le).trans (le_max_left _ _))
  refine ⟨hcos, ?_⟩
  have hsq : Tendsto (fun L : ℝ =>
      (dist (minus (r * L)) (plus (s * L)) / L) ^ 2)
      atTop (𝓝 (r ^ 2 + s ^ 2 - 2 * r * s * q)) := by
    have h := (tendsto_const_nhds (x := r ^ 2 + s ^ 2)).sub
      ((tendsto_const_nhds (x := 2 * r * s)).mul hcos)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [bMq]
    field_simp
    ring
  apply hsq.sqrt.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact Real.sqrt_sq (div_nonneg dist_nonneg hL.le)
end Poincare.air.alU
end
section
open Filter Set
open scoped Topology
namespace Poincare.air.Splitting
noncomputable def ipv {X : Type*} [Qz X]
    (p x y : X) : ℝ :=
  (dist p x ^ 2 + dist x y ^ 2 - dist p y ^ 2) / (2 * dist p x * dist x y)
private theorem wxZ
    {a b d c q δ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (jG : b - a ≤ d) (j4 : d ≤ a + b)
    (acH : a * (1 + δ) ≤ δ * b)
    (kH : d ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b * q)
    (ae7m : a ^ 2 + d ^ 2 - 2 * a * d * c = b ^ 2) :
    c ≤ δ - (1 - δ) * q := by
  have cQ : a ≤ δ * d := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr jG)]
  have dL3 : (1 - δ) * d ≤ b := by linarith
  have hprod := mul_le_mul_of_nonneg_right dL3 hq
  have hbound : d * c ≤ a - b * q := by nlinarith
  have abK : d * c ≤ d * (δ - (1 - δ) * q) := by nlinarith
  nlinarith
theorem wxv
    {X E : Type*} [Qz X] [Qa E] [Qt ℝ E]
    (p : X) (x : ℕ → X) (v : ℕ → E) {dpu : E}
    (hx : ∀ i, 0 < dist p (x i))
    (alQ : Tendsto (fun i => dist p (x i)) atTop atTop)
    (hv : Tendsto v atTop (𝓝 dpu)) (bOj : ‖dpu‖ = 1)
    (lJa : ∀ i j, dist (x i) (x j) ^ 2 ≤
      dist p (x i) ^ 2 + dist p (x j) ^ 2 -
        2 * dist p (x i) * dist p (x j) * inner ℝ (v i) (v j)) :
    ∃ m : ℕ → ℕ,
      (∀ i, i ≤ m i) ∧
      (∀ i, dist p (x i) * ((i : ℝ) + 2) + 1 ≤ dist p (x (m i))) ∧
      Tendsto (fun i => ipv p (x i) (x (m i))) atTop (𝓝 (-1)) := by
  have hex (i : ℕ) : ∃ j, i ≤ j ∧
      dist p (x i) * ((i : ℝ) + 2) + 1 ≤ dist p (x j) :=
    ((eventually_ge_atTop i).and
      (alQ.eventually_ge_atTop (dist p (x i) * ((i : ℝ) + 2) + 1))).exists
  choose m hm acH using hex
  have wx0 : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  let q : ℕ → ℝ := fun i => inner ℝ (v i) (v (m i))
  have hq : Tendsto q atTop (𝓝 1) := by
    simpa only [q, Function.comp_def, real_inner_self_eq_norm_sq, bOj, one_pow] using
      hv.inner (𝕜 := ℝ) (hv.comp wx0)
  let δ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have mo (i : ℕ) : 0 < dist (x i) (x (m i)) := by
    have htri := dist_triangle p (x i) (x (m i))
    have hn := mul_nonneg (hx i).le (Nat.cast_nonneg i : 0 ≤ (i : ℝ))
    nlinarith [acH i, hx i]
  have jG (i : ℕ) : -1 ≤ ipv p (x i) (x (m i)) := by
    rw [ipv,
      le_div_iff₀ (mul_pos (mul_pos (by norm_num) (hx i)) (mo i))]
    have htri := dist_triangle p (x i) (x (m i))
    have hs := pow_le_pow_left₀ dist_nonneg htri 2
    nlinarith
  have j4 : ∀ᶠ i in atTop,
      ipv p (x i) (x (m i)) ≤ δ i - (1 - δ i) * q i := by
    filter_upwards [hq.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
    have hn : 0 < (i : ℝ) + 1 := by positivity
    have hδi : 0 ≤ δ i := by dsimp only [δ]; positivity
    have ht1 := dist_triangle p (x i) (x (m i))
    have ht2 := dist_triangle (x i) p (x (m i))
    rw [dist_comm (x i) p] at ht2
    apply wxZ (hx i) (mo i) hi.le hδi
      (by linarith) ht2 ?_ (lJa i (m i)) ?_
    · dsimp only [δ]
      have heq : dist p (x i) * (1 + 1 / ((i : ℝ) + 1)) =
          dist p (x i) * ((i : ℝ) + 2) / ((i : ℝ) + 1) := by
        field_simp
        ring
      rw [heq, div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right hn]
      nlinarith [acH i]
    · dsimp only [ipv]
      field_simp [(hx i).ne', (mo i).ne']
      ring
  have hbound : Tendsto (fun i => δ i - (1 - δ i) * q i) atTop (𝓝 (-1)) := by
    simpa using hδ.sub ((tendsto_const_nhds.sub hδ).mul hq)
  exact ⟨m, hm, acH, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound (Eventually.of_forall jG) j4⟩
end Poincare.air.Splitting
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory intervalIntegral
namespace Poincare.ioF
theorem woE {L scale A B : ℝ}
    (hL : 0 ≤ L) (jg : 0 < scale) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ t : ℝ in 0..L, (1 - cutoff L scale t ^ 2) *
      min (A + B * t ^ 2) (A + B * (L - t) ^ 2)) ≤
      4 * A / scale + 8 * B / scale ^ 3 := by
  let f : ℝ → ℝ := fun t => Real.exp (-scale * t) * (A + B * t ^ 2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfr : Qj (fun t => f (L - t)) := hf.comp (continuous_const.sub continuous_id)
  have hc : Qj (fun t : ℝ => (1 - cutoff L scale t ^ 2) *
      min (A + B * t ^ 2) (A + B * (L - t) ^ 2)) := by
    have j8 := (jLS L scale).continuous
    fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 L) :
      (1 - cutoff L scale t ^ 2) * min (A + B * t ^ 2) (A + B * (L - t) ^ 2) ≤
        2 * (f t + f (L - t)) := by
    let m := min (A + B * t ^ 2) (A + B * (L - t) ^ 2)
    have hm : 0 ≤ m := le_min (by positivity) (by positivity)
    have h := mul_le_mul_of_nonneg_right (ph5 jg.le ht) hm
    have hleft := mul_le_mul_of_nonneg_left (min_le_left (A + B * t ^ 2)
      (A + B * (L - t) ^ 2)) (Real.exp_nonneg (-scale * t))
    have hright := mul_le_mul_of_nonneg_left (min_le_right (A + B * t ^ 2)
      (A + B * (L - t) ^ 2)) (Real.exp_nonneg (-scale * (L - t)))
    dsimp only [f, m] at *
    nlinarith
  calc
    _ ≤ ∫ t : ℝ in 0..L, 2 * (f t + f (L - t)) :=
      intervalIntegral.integral_mono_on hL (hc.intervalIntegrable 0 L)
        (((hf.add hfr).const_mul 2).intervalIntegrable 0 L) hpoint
    _ = 4 * ∫ t : ℝ in 0..L, f t := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hf.intervalIntegrable 0 L) (hfr.intervalIntegrable 0 L),
        intervalIntegral.integral_comp_sub_left f L]
      simp only [sub_self, sub_zero]
      ring
    _ ≤ 4 * (A / scale + 2 * B / scale ^ 3) :=
      mul_le_mul_of_nonneg_left
        (Poincare.Analysis.woF hL jg hA hB) (by norm_num)
    _ = _ := by ring
end Poincare.ioF
end
section
set_option autoImplicit true
open scoped BigOperators
namespace Poincare.bY.ad8
variable {I : Type*} [Fintype I]
lemma iow (A : I → I → ℝ)
    (hA : ∀ i j, A i j = -A j i) (V W : I → ℝ) :
    (∑ i, ∑ j, A i j * ((V i * W j - W i * V j) / 2)) =
      ∑ i, ∑ j, A i j * V i * W j := by
  have hswap : (∑ i, ∑ j, A i j * W i * V j) =
      -(∑ i, ∑ j, A i j * V i * W j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    ring
  calc
    _ = ((∑ i, ∑ j, A i j * V i * W j) -
        (∑ i, ∑ j, A i j * W i * V j)) / 2 := by
      simp only [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hswap]; ring
private lemma fbj (f : I → I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  rw [Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_comm_cycle
lemma jfu (Rm : I → I → I → I → ℝ)
    (fO : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k) (V W : I → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      Rm i j k l * ((V i * W j - W i * V j) / 2) *
        ((V k * W l - W k * V l) / 2)) =
      ∑ i, ∑ j, ∑ k, ∑ l, Rm i j k l * V i * W j * V k * W l := by
  have wmr (i j : I) :
      (∑ k, ∑ l,
        Rm i j k l * ((V i * W j - W i * V j) / 2) *
          ((V k * W l - W k * V l) / 2)) =
        ∑ k, ∑ l, Rm i j k l * ((V i * W j - W i * V j) / 2) * V k * W l := by
    apply iow
    intro k l
    rw [hlast i j k l]
    ring
  have wms (k l : I) :
      (∑ i, ∑ j, Rm i j k l * ((V i * W j - W i * V j) / 2) * V k * W l) =
        ∑ i, ∑ j, Rm i j k l * V i * W j * V k * W l := by
    simpa only [Finset.sum_mul] using
      congrArg (fun z : ℝ => z * V k * W l)
        (iow (fun i j => Rm i j k l)
          (fun i j => fO i j k l) V W)
  simp_rw [wmr]
  rw [fbj]
  simp_rw [wms]
  exact (fbj _).symm
variable [DecidableEq I]
lemma szy (Rm : I → I → I → I → ℝ)
    (Ric : I → I → ℝ)
    (fO : ∀ i j k l, Rm i j k l = -Rm j i k l)
    (hlast : ∀ i j k l, Rm i j k l = -Rm i j l k)
    (m5 : ∀ k l, ∑ i, Rm k i l i = Ric k l) (V : I → ℝ) :
    (∑ a, ∑ i, ∑ j, ∑ k, ∑ l,
      Rm i j k l * ((V i * (if j = a then 1 else 0) -
        (if i = a then 1 else 0) * V j) / 2) *
        ((V k * (if l = a then 1 else 0) -
          (if k = a then 1 else 0) * V l) / 2)) =
      ∑ i, ∑ k, Ric i k * V i * V k := by
  have ate (a : I) :
      (∑ i, ∑ j, ∑ k, ∑ l,
        Rm i j k l * ((V i * (if j = a then 1 else 0) -
          (if i = a then 1 else 0) * V j) / 2) *
          ((V k * (if l = a then 1 else 0) -
            (if k = a then 1 else 0) * V l) / 2)) =
        ∑ i, ∑ k, Rm i a k a * V i * V k := by
    rw [jfu Rm fO hlast V
      (fun i => if i = a then 1 else 0)]
    simp [mul_ite, ite_mul, Finset.sum_ite_irrel]
  simp_rw [ate]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, ← Finset.sum_mul, m5]
end Poincare.bY.ad8
end
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.lzo
theorem vR2
    {X Y : Type*} [Qa X] [Qf ℝ X] [Qq X]
    [Qa Y] [Qf ℝ Y] [Qq Y]
    {k : ℕ∞} (f : X × Y → Y) (hf : Qk ℝ k f) (hk : k ≠ 0) (b : X × Y)
    (hinv : (fderiv ℝ f b ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible) :
    ∃ U : X → Y, ∃ S : Set X,
      IsOpen S ∧ b.1 ∈ S ∧ Qd ℝ k U S ∧ U b.1 = b.2 ∧
      (∀ x ∈ S, f (x, U x) = f b) ∧
      ∀ᶠ v in 𝓝 b, f v = f b → U v.1 = v.2 := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  let D : ImplicitFunctionData ℝ (X × Y) Y X :=
    (hf.contDiffAt.hasStrictFDerivAt hk').implicitFunctionDataOfProdDomain hinv
  let H := D.toOpenPartialHomeomorph
  have hD : Qk ℝ k D.prodFun := hf.prodMk contDiff_fst
  obtain ⟨e, he⟩ := D.isInvertible_fderiv_prodFun
  have heN := e.nhds
  rw [he] at heN
  have hN : {v : X × Y | (fderiv ℝ D.prodFun v).IsInvertible} ∈ 𝓝 b :=
    (hD.continuous_fderiv hk').continuousAt.preimage_mem_nhds heN
  obtain ⟨V, hV, hVo, hbV⟩ := mem_nhds_iff.mp hN
  let G := H.restrOpen V hVo
  have hbG : b ∈ G.source := ⟨D.pt_mem_toOpenPartialHomeomorph_source, hbV⟩
  let S : Set X := (fun x => (f b, x)) ⁻¹' G.target
  let U : X → Y := fun x => (G.symm (f b, x)).2
  have hSo : IsOpen S := G.open_target.preimage (continuous_const.prodMk continuous_id)
  have hbS : b.1 ∈ S := G.map_source hbG
  have hUb : U b.1 = b.2 := congrArg Prod.snd (G.left_inv hbG)
  have hU : Qd ℝ k U S := by
    intro x hx
    have wL := G.map_target hx
    obtain ⟨e', he'⟩ := hV wL.2
    have hder : Ja G (e' : (X × Y) →L[ℝ] Y × X)
        (G.symm (f b, x)) := by
      change Ja D.prodFun _ _
      rw [he']
      exact (hD.differentiable hk' _).hasFDerivAt
    have hi : Qr ℝ k G.symm (f b, x) :=
      G.contDiffAt_symm hx hder hD.contDiffAt
    exact ((hi.comp x (contDiffAt_const.prodMk contDiffAt_id)).snd).contDiffWithinAt
  refine ⟨U, S, hSo, hbS, hU, hUb, ?_, ?_⟩
  · intro x hx
    have hright := G.right_inv hx
    have fO : (G.symm (f b, x)).1 = x := congrArg Prod.snd hright
    have hvalue : f (G.symm (f b, x)) = f b := congrArg Prod.fst hright
    have hpair : (x, U x) = G.symm (f b, x) := Prod.ext fO.symm rfl
    rw [hpair]
    exact hvalue
  · filter_upwards [G.open_source.mem_nhds hbG] with v hv hval
    have hleft := congrArg Prod.snd (G.left_inv hv)
    change (G.symm (f v, v.1)).2 = v.2 at hleft
    simpa only [hval] using hleft
abbrev UnitInterval := Icc (0 : ℝ) 1
def o4N : UnitInterval := ⟨0, le_rfl, zero_le_one⟩
def gBa : UnitInterval := ⟨1, zero_le_one, le_rfl⟩
def euB : C(UnitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
def o4O : C(ℝ, UnitInterval) :=
  ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
variable {E : Type*} [Qa E] [Qf ℝ E] [Qq E]
abbrev Path (E : Type*) [Qb E] := C(UnitInterval, E)
def d9A (u : Path E) : C(ℝ, E) := u.comp o4O
@[simp] theorem o4y (u : Path E) (s : UnitInterval) :
    d9A u s = u s := by
  change u (projIcc 0 1 zero_le_one s) = u s
  congr 1
  exact Subtype.ext (by simp [projIcc, s.property.1, s.property.2])
def euC (u : Path E) : Path E :=
  ⟨fun s => ∫ r in (0 : ℝ)..(s : ℝ), d9A u r,
    (intervalIntegral.differentiable_integral_of_continuous
      (d9A u).continuous).continuous.comp continuous_subtype_val⟩
@[simp] theorem ae39 (u : Path E) (s : UnitInterval) :
    euC u s = ∫ r in (0 : ℝ)..(s : ℝ), d9A u r := rfl
@[simp] theorem ae4a (u : Path E) : euC u o4N = 0 := by
  simp [euC, o4N]
theorem vR3 (u : Path E) : ‖euC u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro s
  calc
    ‖euC u s‖ ≤ ‖u‖ * |(s : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r _ => u.norm_coe_le_norm (o4O r))
    _ ≤ ‖u‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [sub_zero, abs_of_nonneg s.property.1] using s.property.2
    _ = ‖u‖ := mul_one _
def lzx : Path E →L[ℝ] Path E :=
  LinearMap.mkContinuous
    { toFun := euC
      map_add' := by
        intro u v
        ext s
        exact intervalIntegral.integral_add
          ((d9A u).continuous.intervalIntegrable _ _)
          ((d9A v).continuous.intervalIntegrable _ _)
      map_smul' := by
        intro c u
        ext s
        exact intervalIntegral.integral_smul c (d9A u) }
    1 (fun u => by simpa using vR3 u)
@[simp] theorem ae4b (u : Path E) : lzx u = euC u := rfl
abbrev Parameters (E : Type*) := ℝ × (ℝ × E)
def epC (q : Parameters E) : Path ℝ :=
  ContinuousMap.const UnitInterval q.1 + q.2.1 • euB
def fiV (q : Parameters E × Path E) : Path (ℝ × E) :=
  (ContinuousLinearMap.inl ℝ ℝ E).compLeftContinuous ℝ UnitInterval (epC q.1) +
    (ContinuousLinearMap.inr ℝ ℝ E).compLeftContinuous ℝ UnitInterval q.2
@[simp] theorem vRo (q : Parameters E × Path E) (s : UnitInterval) :
    fiV q s = (q.1.1 + q.1.2.1 * s, q.2 s) := by
  simp [fiV, epC, euB]
theorem vR4 : Qk ℝ ∞ (epC (E := E)) := by
  exact ((ContinuousLinearMap.const ℝ UnitInterval : ℝ →L[ℝ] Path ℝ).contDiff.comp
    contDiff_fst).add
    (contDiff_snd.fst.smul contDiff_const)
theorem vR5 : Qk ℝ ∞ (fiV (E := E)) := by
  exact (((ContinuousLinearMap.inl ℝ ℝ E).compLeftContinuous ℝ UnitInterval).contDiff.comp
    (vR4.comp contDiff_fst)).add
      (((ContinuousLinearMap.inr ℝ ℝ E).compLeftContinuous ℝ UnitInterval).contDiff.comp
        contDiff_snd)
def residual (f : C(ℝ × E, E)) (q : Parameters E × Path E) : Path E :=
  q.2 - ContinuousMap.const UnitInterval q.1.2.2 -
    q.1.2.1 • euC (f.comp (fiV q))
theorem o4P {k : ℕ∞} (f : C(ℝ × E, E))
    (hf : Qk ℝ k (f : ℝ × E → E)) :
    Qk ℝ k (residual f) := by
  have hsource :=
    (dO1.h1E UnitInterval f hf).comp
      (vR5.of_le (WithTop.coe_le_coe.mpr le_top))
  exact (contDiff_snd.sub
    ((ContinuousLinearMap.const ℝ UnitInterval).contDiff.comp contDiff_fst.snd.snd)).sub
      (contDiff_fst.snd.fst.smul (lzx.contDiff.comp hsource))
@[simp] theorem lzy (f : C(ℝ × E, E)) (a : ℝ) (x : E) (u : Path E) :
    residual f ((a, (0, x)), u) = u - ContinuousMap.const UnitInterval x := by
  simp [residual]
set_option backward.isDefEq.respectTransparency false in
theorem vR6 {k : ℕ∞} (f : C(ℝ × E, E))
    (hf : Qk ℝ k (f : ℝ × E → E)) (hk : k ≠ 0) (a : ℝ) (x : E) :
    fderiv ℝ (residual f) ((a, (0, x)), ContinuousMap.const UnitInterval x) ∘L
      ContinuousLinearMap.inr ℝ (Parameters E) (Path E) =
        ContinuousLinearMap.id ℝ (Path E) := by
  have kL := ((o4P f hf).differentiable (by exact_mod_cast hk)
    ((a, (0, x)), ContinuousMap.const UnitInterval x)).hasFDerivAt
  have hpartial := kL.comp (ContinuousMap.const UnitInterval x)
    (hasFDerivAt_prodMk_right (a, (0, x)) (ContinuousMap.const UnitInterval x))
  have bFs : Ja (fun u : Path E => residual f ((a, (0, x)), u))
      (ContinuousLinearMap.id ℝ (Path E)) (ContinuousMap.const UnitInterval x) := by
    apply HasFDerivAt.of_isLittleOTVS
    exact (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun u => by
      simp only [lzy, sub_self, sub_zero, ContinuousLinearMap.id_apply,
        Pi.zero_apply]
  exact hpartial.unique bFs
theorem vRq {k : ℕ∞} (f : C(ℝ × E, E))
    (hf : Qk ℝ k (f : ℝ × E → E)) (hk : k ≠ 0) (a : ℝ) (x : E) :
    ∃ U : Parameters E → Path E, ∃ S : Set (Parameters E),
      IsOpen S ∧ (a, (0, x)) ∈ S ∧ Qd ℝ k U S ∧
      U (a, (0, x)) = ContinuousMap.const UnitInterval x ∧
      (∀ q ∈ S, U q = ContinuousMap.const UnitInterval q.2.2 +
        q.2.1 • euC (f.comp (fiV (q, U q)))) ∧
      ∀ᶠ v in 𝓝 ((a, (0, x)), ContinuousMap.const UnitInterval x),
        residual f v = 0 → U v.1 = v.2 := by
  have hinv : (fderiv ℝ (residual f)
      ((a, (0, x)), ContinuousMap.const UnitInterval x) ∘L
      ContinuousLinearMap.inr ℝ (Parameters E) (Path E)).IsInvertible := by
    rw [vR6 f hf hk a x]
    exact ⟨ContinuousLinearEquiv.refl ℝ (Path E), rfl⟩
  obtain ⟨U, S, hSo, hb, hU, hUb, hEq, fcz⟩ :=
    vR2 (residual f) (o4P f hf) hk
      ((a, (0, x)), ContinuousMap.const UnitInterval x) hinv
  refine ⟨U, S, hSo, hb, hU, hUb, ?_, ?_⟩
  · intro q hq
    have hzero : residual f (q, U q) = 0 := by
      simpa only [lzy, sub_self] using hEq q hq
    change U q - ContinuousMap.const UnitInterval q.2.2 -
      q.2.1 • euC (f.comp (fiV (q, U q))) = 0 at hzero
    simpa only [add_comm] using sub_eq_iff_eq_add.mp (sub_eq_zero.mp hzero)
  · simpa only [lzy, sub_self] using fcz
end PoincareMT.lzo
end
end
section
set_option autoImplicit true
namespace Poincare.aPh
open Set
open scoped BigOperators
noncomputable section
abbrev cvs := Matrix (Fin 3) (Fin 3) ℝ
local instance : Qa cvs := Matrix.normedAddCommGroup
local instance : Qf ℝ cvs := Matrix.normedSpace
def deb (A : cvs) : cvs :=
  2 • (A * A + Matrix.adjugate A)
theorem qa1 (A : cvs) :
    deb A =
      (4 : ℝ) • (A * A) - (2 * A.trace) • A +
        (A.trace ^ 2 - (A * A).trace) • (1 : cvs) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deb, Matrix.adjugate_fin_three, Matrix.mul_apply,
      Matrix.trace, Fin.sum_univ_succ] <;> ring
theorem p3j (d : Fin 3 → ℝ) :
    deb (Matrix.diagonal d) = Matrix.diagonal
      ![2 * (d 0 ^ 2 + d 1 * d 2), 2 * (d 1 ^ 2 + d 0 * d 2),
        2 * (d 2 ^ 2 + d 0 * d 1)] := by
  rw [qa1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Fin.sum_univ_succ] <;> ring
private def reflect (k : Fin 3) (A : cvs) : cvs :=
  fun i j => (if i = k then -1 else 1) * A i j * (if j = k then -1 else 1)
private theorem yVq (k : Fin 3) (A : cvs) :
    reflect k (deb A) = deb (reflect k A) := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [reflect, deb, Matrix.adjugate_fin_three,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
private theorem mhD : Qk ℝ 1 deb := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [deb, Matrix.adjugate_fin_three, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> fun_prop
private theorem fJR (k : Fin 3) : Qj (reflect k) := by
  unfold reflect
  fun_prop
private theorem yVr (k : Fin 3) {A : ℝ → cvs} {D : cvs}
    {t : ℝ} (hA : Qc A D t) :
    Qc (fun s => reflect k (A s)) (reflect k D) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).const_mul _).mul_const _
theorem p3i
    {a b : ℝ} {A : ℝ → cvs}
    (hA : Qh A (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qc A (deb (A t)) t)
    (oC : ∀ i j, i ≠ j → A a i j = 0) :
    ∀ t ∈ Icc a b, ∀ i j, i ≠ j → A t i j = 0 := by
  have cqI := Poincare.qa2 hA
    (mhD.continuous.comp_continuousOn hA) hd
  have bmt (k : Fin 3) : EqOn (fun t => reflect k (A t)) A (Icc a b) := by
    have hRc := (fJR k).comp_continuousOn hA
    have hRd := Poincare.qa2 hRc
      (mhD.continuous.comp_continuousOn hRc)
      (fun t ht => show HasDerivAt (reflect k ∘ A)
        (deb (reflect k (A t))) t from by
          simpa only [Function.comp_def, yVq] using yVr k (hd t ht))
    let S := A '' Icc a b ∪ (fun t => reflect k (A t)) '' Icc a b
    have hS : Jb S :=
      (isCompact_Icc.image_of_continuousOn hA).union
        (isCompact_Icc.image_of_continuousOn ((fJR k).comp_continuousOn hA))
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
      mhD.locallyLipschitz.locallyLipschitzOn
    apply ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => deb) (s := fun _ => S) (fun _ _ => hK)
      ((fJR k).comp_continuousOn hA)
      hRd (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)
      hA cqI
      (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    · ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i = k <;> simp [reflect, hi]
      · simp [reflect, oC i j hij]
  intro t ht i j hij
  have h := congrFun (congrFun (bmt i ht) i) j
  simp [reflect, hij.symm] at h
  linarith
end
end Poincare.aPh
end
section
set_option autoImplicit true
namespace Poincare
theorem yT5
    {lam mu nu : ℝ} {S X : ℝ → ℝ} {t dS dX : ℝ}
    (hmu : mu ≤ lam) (hnu : nu ≤ mu)
    (iDV : X t = -nu) (dlQ : S t = lam + mu + nu)
    (hS : Qc S dS t) (hX : Qc X dX t)
    (hdS : dS = X t ^ 2 + (-mu) ^ 2 + lam ^ 2 + X t * (-mu) -
      lam * (X t + (-mu)))
    (hdX : dX = -X t ^ 2 + (-mu) * lam)
    (cBf : 0 < X t) :
    X t ≤ deriv (fun s => S s / X s - Real.log (X s)) t := by
  have cPO : nu ≤ 0 := by
    have h : 0 ≤ -nu := by simpa [iDV] using cBf.le
    exact neg_nonneg.mp h
  have aQ9 := yT6
    (lam := lam) (X := -nu) (Y := -mu)
    (neg_nonneg.mpr cPO) (neg_le_neg hnu) (by simpa using hmu)
  have lhJ : dS = (-nu) ^ 2 + (-mu) ^ 2 + lam ^ 2 +
      (-nu) * (-mu) - lam * ((-nu) + (-mu)) := by
    simpa [iDV] using hdS
  have yT7 : dX = -(-nu) ^ 2 + (-mu) * lam := by
    simpa [iDV] using hdX
  have hineq : X t ^ 3 ≤ X t * dS - (S t + X t) * dX := by
    calc
      X t ^ 3 = (-nu) ^ 3 := by rw [iDV]
      _ ≤ (-nu) * ((-nu) ^ 2 + (-mu) ^ 2 + lam ^ 2 +
          (-nu) * (-mu) - lam * ((-nu) + (-mu))) -
          (lam - (-nu) - (-mu) + (-nu)) *
            (-(-nu) ^ 2 + (-mu) * lam) := aQ9
      _ = X t * dS - (S t + X t) * dX := by
        rw [iDV, dlQ, lhJ, yT7]
        ring
  exact yT8 hS hX cBf hineq
end Poincare
end
section
set_option autoImplicit true
namespace Poincare.aPh
open Set
open scoped BigOperators
variable {E : Type*} [Qa E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
theorem mhs {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) :
    hT.eigenvalues hn 2 ≤ inner ℝ v (T v) := by
  have hexp : inner ℝ v (T v) =
      ∑ i, hT.eigenvalues hn i * (inner ℝ (hT.eigenvectorBasis hn i) v) ^ 2 := by
    rw [← (hT.eigenvectorBasis hn).repr.inner_map_map v (T v)]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial,
      hT.eigenvectorBasis_apply_self_apply hn]
    simp only [(hT.eigenvectorBasis hn).repr_apply_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hsq : ∑ i, (inner ℝ (hT.eigenvectorBasis hn i) v) ^ 2 = 1 := by
    simpa [hv] using (hT.eigenvectorBasis hn).sum_sq_inner_right v
  rw [hexp]
  calc
    hT.eigenvalues hn 2 =
        ∑ i, hT.eigenvalues hn 2 * (inner ℝ (hT.eigenvectorBasis hn i) v) ^ 2 := by
      rw [← Finset.mul_sum, hsq, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hT.eigenvalues_antitone hn (by omega)) (sq_nonneg _)
theorem yUk (hn : Module.finrank ℝ E = 3)
    {T U : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hU : U.IsSymmetric)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : (a • T + b • U).IsSymmetric) :
    a * hT.eigenvalues hn 2 + b * hU.eigenvalues hn 2 ≤ hV.eigenvalues hn 2 := by
  let v := hV.eigenvectorBasis hn 2
  have hv : ‖v‖ = 1 := (hV.eigenvectorBasis hn).orthonormal.1 2
  have heq : inner ℝ v ((a • T + b • U) v) = hV.eigenvalues hn 2 := by
    rw [hV.apply_eigenvectorBasis hn 2, inner_smul_right]
    change hV.eigenvalues hn 2 * inner ℝ v v = hV.eigenvalues hn 2
    simp [hv]
  rw [← heq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (mhs hT hn hv) ha)
    (mul_le_mul_of_nonneg_left (mhs hU hn hv) hb)
theorem yUl (hn : Module.finrank ℝ E = 3)
    {T U : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hU : U.IsSymmetric)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : (a • T + b • U).IsSymmetric) :
    max (-(hV.eigenvalues hn 2)) 0 ≤
      a * max (-(hT.eigenvalues hn 2)) 0 + b * max (-(hU.eigenvalues hn 2)) 0 := by
  have dnI := yUk hn hT hU ha hb hV
  apply max_le
  · have hT' := mul_le_mul_of_nonneg_left (le_max_left (-(hT.eigenvalues hn 2)) 0) ha
    have hU' := mul_le_mul_of_nonneg_left (le_max_left (-(hU.eigenvalues hn 2)) 0) hb
    linarith
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _))
def region {E : Type*} [Qa E] [Qt ℝ E]
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 3) (t : ℝ) :
    Set (E →ₗ[ℝ] E) :=
  {T | ∃ hT : T.IsSymmetric,
    (LinearMap.trace ℝ E T, max (-(hT.eigenvalues hn 2)) 0) ∈ b2C t}
theorem yUm {E : Type*} [Qa E] [Qt ℝ E]
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) : Convex ℝ (region hn t) := by
  intro T hT U hU a b ha hb hab
  obtain ⟨hT, cY9⟩ := hT
  obtain ⟨hU, hUmem⟩ := hU
  have hV : (a • T + b • U).IsSymmetric :=
    (hT.smul (by simp)).add (hU.smul (by simp))
  refine ⟨hV, ?_⟩
  have hscalar := yUe ht cY9 hUmem ha hb hab
  have htrace : LinearMap.trace ℝ E (a • T + b • U) =
      a * LinearMap.trace ℝ E T + b * LinearMap.trace ℝ E U := by
    simp
  rw [htrace]
  exact qaJ ht hscalar (yUl hn hT hU ha hb hV)
end Poincare.aPh
end
section
open Set Filter Topology
namespace PoincareMT.acL
theorem yZe {a b l r s : ℝ} (hab : a < b)
    (hs : s ∈ Icc a b) (iJ : Icc l r ∈ 𝓝[Icc a b] s) : l < r := by
  obtain ⟨U, hU, hsU, hsub⟩ := mem_nhdsWithin.mp iJ
  obtain ⟨u, v, ⟨hus, hsv⟩, huv⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hsU)
  let p := max a ((u + s) / 2)
  let q := min b ((s + v) / 2)
  have j2l : u < (u + s) / 2 ∧ (u + s) / 2 < s := by constructor <;> linarith
  have j2m : s < (s + v) / 2 ∧ (s + v) / 2 < v := by constructor <;> linarith
  have hpq : p < q := max_lt
    (lt_min hab (hs.1.trans_lt j2m.1))
    (lt_min (j2l.2.trans_le hs.2) (j2l.2.trans j2m.1))
  have hps : p ≤ s := max_le hs.1 j2l.2.le
  have hsq : s ≤ q := le_min hs.2 j2m.1.le
  have hp : p ∈ Icc l r := hsub ⟨huv ⟨j2l.1.trans_le (le_max_right _ _),
    hps.trans_lt hsv⟩, ⟨le_max_left _ _, hps.trans hs.2⟩⟩
  have hq : q ∈ Icc l r := hsub ⟨huv ⟨hus.trans_le hsq,
    (min_le_right _ _).trans_lt j2m.2⟩, ⟨hs.1.trans hsq, min_le_left _ _⟩⟩
  exact (hp.1.trans_lt hpq).trans_le hq.2
structure ijb {X : Type*}
    (Sol : ℝ → ℝ → (ℝ → X) → Prop) : Prop where
  restrict : ∀ {a b c d : ℝ} {f : ℝ → X},
    a ≤ c → c < d → d ≤ b → Sol a b f → Sol c d f
  paste : ∀ {a l c r : ℝ} {f g : ℝ → X},
    a ≤ l → l < c → c < r → Sol a c f → Sol l r g → EqOn f g (Icc l c) →
      Sol a r (fun s ↦ if s ≤ c then f s else g s)
set_option maxHeartbeats 1000000 in
theorem lwa {X : Type*}
    (Sol : ℝ → ℝ → (ℝ → X) → Prop) (doB : ijb Sol)
    {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (t : Fin (m + 1) → ℝ) (l r : Fin m → ℝ)
    (ht : Monotone t) (hta : t 0 = a) (htb : t (Fin.last m) = b)
    (aiE : ∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ l i ≤ t i.castSucc ∧
      t i.succ ≤ r i ∧ ∀ s ∈ Icc (t i.castSucc) (t i.succ),
        Icc (l i) (r i) ∈ 𝓝[Icc a b] s)
    (hlocal : ∀ i s, s ∈ Icc (l i) (r i) → ∀ z : X,
      ∃ f : ℝ → X, Sol (l i) (r i) f ∧ f s = z)
    (hunique : ∀ i {c d : ℝ}, l i ≤ c → c < d → d ≤ r i →
      ∀ {f g : ℝ → X}, Sol c d f → Sol c d g →
        ∀ s ∈ Icc c d, f s = g s → EqOn f g (Icc c d))
    (z₀ : X) : ∃ f : ℝ → X, Sol a b f ∧ f a = z₀ := by
  classical
  have hstep : ∀ k (hk : k < m), ∃ c : ℝ, ∃ f : ℝ → X,
      a < c ∧ c ≤ b ∧ t ⟨k + 1, Nat.succ_lt_succ hk⟩ ≤ c ∧
        Icc a c ∈ 𝓝[Icc a b] (t ⟨k + 1, Nat.succ_lt_succ hk⟩) ∧
          Sol a c f ∧ f a = z₀ := by
    intro k
    induction k with
    | zero =>
      intro hk
      let i : Fin m := ⟨0, hk⟩
      obtain ⟨hal, hlr, hrb, hlt, htr, iJ⟩ := aiE i
      have hzero : t i.castSucc = a := hta
      have hla : l i = a := le_antisymm (hzero ▸ hlt) hal
      have ha : a ∈ Icc (l i) (r i) := ⟨hla.le, hla ▸ hlr.le⟩
      obtain ⟨f, hf, hf0⟩ := hlocal i a ha z₀
      have hnext := iJ (t i.succ) ⟨ht (show i.castSucc ≤ i.succ from Nat.le_succ i.val), le_rfl⟩
      refine ⟨r i, f, hla ▸ hlr, hrb, htr, ?_, ?_, hf0⟩
      · change Icc a (r i) ∈ 𝓝[Icc a b] (t i.succ)
        simpa only [hla] using hnext
      · simpa only [hla] using hf
    | succ k ih =>
      intro hk
      have hk' : k < m := (Nat.lt_succ_self k).trans hk
      obtain ⟨c, f, hac, hcb, htc, hprefix, hf, hf0⟩ := ih hk'
      let i : Fin m := ⟨k + 1, hk⟩
      obtain ⟨hal, hlr, hrb, hlt, htr, iJ⟩ := aiE i
      have lP : t i.castSucc ≤ t i.succ :=
        ht (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
      have hstart : t i.castSucc ∈ Icc (l i) (r i) := ⟨hlt, lP.trans htr⟩
      have yZf : t i.castSucc ∈ Icc a b :=
        ⟨hal.trans hlt, (lP.trans htr).trans hrb⟩
      have mgd : Icc a c ∈ 𝓝[Icc a b] (t i.castSucc) := hprefix
      have hover : Icc (l i) (min c (r i)) ∈ 𝓝[Icc a b] (t i.castSucc) := by
        apply mem_of_superset (inter_mem mgd (iJ _ ⟨le_rfl, lP⟩))
        intro s hs
        exact ⟨hs.2.1, le_min hs.1.2 hs.2.2⟩
      have j2o := yZe hab yZf hover
      obtain ⟨g, hg, hgf⟩ := hlocal i (t i.castSucc) hstart (f (t i.castSucc))
      have heq : EqOn f g (Icc (l i) (min c (r i))) := by
        apply hunique i le_rfl j2o (min_le_right _ _)
          (doB.restrict hal j2o (min_le_left _ _) hf)
          (doB.restrict le_rfl j2o (min_le_right _ _) hg) (t i.castSucc)
          ⟨hlt, le_min htc hstart.2⟩ hgf.symm
      have hnext := iJ (t i.succ) ⟨lP, le_rfl⟩
      by_cases hrc : r i ≤ c
      · refine ⟨c, f, hac, hcb, htr.trans hrc, ?_, hf, hf0⟩
        exact mem_of_superset hnext (Icc_subset_Icc hal hrc)
      · have hcr : c < r i := lt_of_not_ge hrc
        have hlc : l i < c := j2o.trans_le (min_le_left _ _)
        have heq' : EqOn f g (Icc (l i) c) := by
          simpa only [min_eq_left hcr.le] using heq
        refine ⟨r i, (fun s ↦ if s ≤ c then f s else g s),
          hac.trans hcr, hrb, htr, ?_, doB.paste hal hlc hcr hf hg heq', ?_⟩
        · exact mem_of_superset hnext (Icc_subset_Icc hal le_rfl)
        · simpa only [if_pos hac.le] using hf0
  have hk : m - 1 < m := by omega
  obtain ⟨c, f, hac, hcb, htc, iJ, hf, hf0⟩ := hstep (m - 1) hk
  have hlast : (⟨m - 1 + 1, Nat.succ_lt_succ hk⟩ : Fin (m + 1)) = Fin.last m := by
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  have hbc : b ≤ c := by simpa only [hlast, htb] using htc
  have bK1 : c = b := le_antisymm hcb hbc
  exact ⟨f, bK1 ▸ hf, hf0⟩
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
universe yZk
namespace PoincareMT.acL
variable {E : Type yZk} [Qa E] [Qf ℝ E]
local instance afqK : Qa (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqL : Qf ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqM : Qa (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqN : Qf ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqO : Qa (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqP : Qf ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqQ :
    Qa (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqR :
    Qf ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def yZl (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (A : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ)
    (ContinuousLinearMap.apply ℝ ℝ A)).comp (R.flip A)
def yZm (N : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (A : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  N A + N.flip A - (N.flip A).flip
def afqS
    (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (N : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (s : ℝ) (A : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  -yZl R A + (2 * s) • yZm N A +
    (2 * s ^ 2) • H - (4 * s) • N.flip A
def dSe (B : (E →L[ℝ] ℝ) →L[ℝ] E) (C : E →L[ℝ] E)
    (V H : E →L[ℝ] E →L[ℝ] ℝ) : (E × E) →L[ℝ] E × E :=
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  (snd - C.comp fst).prod (B.comp (V.comp fst - H.comp snd) - C.comp snd)
theorem qcM (B : (E →L[ℝ] ℝ) →L[ℝ] E) (C : E →L[ℝ] E)
    (V H : E →L[ℝ] E →L[ℝ] ℝ) (y p : E) :
    dSe B C V H (y, p) = (p - C y, B (V y - H p) - C p) := rfl
theorem lvP (B : (E →L[ℝ] ℝ) →L[ℝ] E)
    (G : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, B (G v) = v)
    (C : E →L[ℝ] E) (V H : E →L[ℝ] E →L[ℝ] ℝ) (y p dy dp : E)
    (hdy : dy = p - C y) (hdp : ∀ w, G (dp + C p) w = V y w - H p w) :
    (dy, dp) = dSe B C V H (y, p) := by
  have hcov : G (dp + C p) = V y - H p := by ext w; exact hdp w
  have h := congrArg B hcov
  rw [hB] at h
  rw [qcM]
  exact Prod.ext hdy (eq_sub_iff_add_eq.mpr h)
def yZn (B : (E →L[ℝ] ℝ) →L[ℝ] E)
    (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) B).comp
    ((1 / 2 : ℝ) • (DG + DG.flip -
      ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
        DG.flip))
variable [FiniteDimensional ℝ E]
theorem jFK {S : Set ℝ}
    {B : ℝ → (E →L[ℝ] ℝ) →L[ℝ] E} {C : ℝ → E →L[ℝ] E}
    {V H : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : Qd ℝ ∞ B S) (hC : Qd ℝ ∞ C S)
    (hV : Qd ℝ ∞ V S) (hH : Qd ℝ ∞ H S) :
    Qd ℝ ∞ (fun s ↦ dSe (B s) (C s) (V s) (H s)) S := by
  apply contDiffOn_clm_apply.mpr
  rintro ⟨y, p⟩
  simp only [qcM]
  exact (contDiffOn_const.sub (hC.clm_apply contDiffOn_const)).prodMk
    ((hB.clm_apply ((hV.clm_apply contDiffOn_const).sub (hH.clm_apply contDiffOn_const))).sub
      (hC.clm_apply contDiffOn_const))
variable [Qq E]
theorem yZo {a b t₀ : ℝ}
    (B : ℝ → (E →L[ℝ] ℝ) →L[ℝ] E) (C : ℝ → E →L[ℝ] E)
    (V H : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Qd ℝ ∞ B (Icc a b)) (hC : Qd ℝ ∞ C (Icc a b))
    (hV : Qd ℝ ∞ V (Icc a b)) (hH : Qd ℝ ∞ H (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (z₀ : E × E) :
    ∃ z : ℝ → E × E, z t₀ = z₀ ∧ Qd ℝ ∞ z (Icc a b) ∧
      ∀ s ∈ Icc a b, Qx z
        (dSe (B s) (C s) (V s) (H s) (z s)) (Icc a b) s := by
  let L := fun s ↦ dSe (B s) (C s) (V s) (H s)
  have hL : Qd ℝ ∞ L (Icc a b) :=
    jFK hB hC hV hH
  obtain ⟨z, hz₀, hzd⟩ := jFg L hL.continuousOn ht₀ z₀
  exact ⟨z, hz₀, jFh L hL hzd, hzd⟩
theorem yYY {a b t₀ : ℝ}
    (B : ℝ → (E →L[ℝ] ℝ) →L[ℝ] E) (C : ℝ → E →L[ℝ] E)
    (V H : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Qd ℝ ∞ B (Icc a b)) (hC : Qd ℝ ∞ C (Icc a b))
    (hV : Qd ℝ ∞ V (Icc a b)) (hH : Qd ℝ ∞ H (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) {f g : ℝ → E × E}
    (hf : ∀ s ∈ Icc a b, Qx f
      (dSe (B s) (C s) (V s) (H s) (f s)) (Icc a b) s)
    (hg : ∀ s ∈ Icc a b, Qx g
      (dSe (B s) (C s) (V s) (H s) (g s)) (Icc a b) s)
    (heq : f t₀ = g t₀) : EqOn f g (Icc a b) :=
  lvR _
    (jFK hB hC hV hH).continuousOn ht₀ hf hg heq
end PoincareMT.acL
end
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE
  (dd8 foY)
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff
namespace PoincareMT.acL
theorem iBf {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, Qa (H i)] [∀ i, Qt ℝ (H i)]
    [∀ i, Qq (H i)] [∀ i, TopologicalSpace.SeparableSpace (H i)]
    (v : ∀ i, ℕ → H i) (C : ι → ℝ) (hbound : ∀ i k, ‖v i k‖ ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ∀ i, H i,
      ∀ i, ‖w i‖ ≤ C i ∧ ∀ l : H i →L[ℝ] ℝ,
        Tendsto (fun k ↦ l (v i (φ k))) atTop (𝓝 (l (w i))) := by
  classical
  have hfinite (s : Finset ι) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∃ w : H i, ‖w‖ ≤ C i ∧ ∀ l : H i →L[ℝ] ℝ,
        Tendsto (fun k ↦ l (v i (φ k))) atTop (𝓝 (l w)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨φ, hφ, hold⟩ := ih
      obtain ⟨w, ψ, hw, hψ, aaj⟩ :=
        mi1 (fun k ↦ v i (φ k)) (C i) (fun k ↦ hbound i (φ k))
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨w, hw, aaj⟩
      · obtain ⟨z, hz, hlim⟩ := hold j hj
        exact ⟨z, hz, fun l ↦ (hlim l).comp hψ.tendsto_atTop⟩
  obtain ⟨φ, hφ, hlim⟩ := hfinite Finset.univ
  choose w hw using fun i ↦ hlim i (Finset.mem_univ i)
  exact ⟨φ, hφ, w, hw⟩
variable {E : Type*} [Qa E]
section mji
variable [Qf ℝ E] [Qq E]
theorem j2f {a b : ℝ} (hab : a < b)
    (u₀ u₁ : E) (q : ℝ → E) (hq : Qk ℝ ∞ q) :
    ∃ f : ℝ → E, Qk ℝ ∞ f ∧ f a = u₀ ∧ f b = u₁ ∧
      ∀ s, Qc f
        (q s + (b - a)⁻¹ • (u₁ - u₀ - ∫ r in a..b, q r)) s := by
  let c : E := (b - a)⁻¹ • (u₁ - u₀ - ∫ r in a..b, q r)
  let d : ℝ → E := fun s ↦ q s + c
  let f : ℝ → E := fun s ↦ u₀ + ∫ r in a..s, d r
  have hd : Qk ℝ ∞ d := hq.add contDiff_const
  have b9S : ∀ s t : ℝ, Qm d volume s t := by
    intro s t
    exact (hd.continuous.intervalIntegrable s t)
  have hfderiv (s : ℝ) : Qc f (d s) s := by
    dsimp only [f]
    exact (intervalIntegral.integral_hasDerivAt_right (b9S a s)
      hd.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hd.continuous.continuousAt).const_add u₀
  have hf : Qk ℝ ∞ f := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s ↦ (hfderiv s).differentiableAt, ?_⟩
    rw [show deriv f = d by
      funext s
      exact (hfderiv s).deriv]
    exact hd
  have hfa : f a = u₀ := by
    simp only [f, intervalIntegral.integral_same, add_zero]
  have hfb : f b = u₁ := by
    dsimp only [f, d, c]
    rw [intervalIntegral.integral_add (hq.continuous.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const,
      smul_inv_smul₀ (ne_of_gt (sub_pos.mpr hab))]
    abel
  refine ⟨f, hf, hfa, hfb, ?_⟩
  intro s
  simpa only [d, c] using hfderiv s
end mji
variable [Qt ℝ E] [Qq E]
noncomputable abbrev axc (E : Type*) [Qa E] (a b : ℝ) :=
  Lp E 2 (volume.restrict (Icc a b))
theorem yYa {a b : ℝ} (hab : a ≤ b) (v : axc E a b) :
    Qm v volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact MemLp.integrable (by norm_num) (Lp.memLp v)
theorem jYL {a b : ℝ} {u d : ℝ → E}
    (hu : Qh u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qc u (d t) t)
    (hLp : MemLp d 2 (volume.restrict (Icc a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    u t = u a + ∫ s in a..t, (hLp.toLp d) s := by
  have hint : Qm d volume a t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    exact IntegrableOn.mono_set (MemLp.integrable (by norm_num) hLp)
      (Icc_subset_Icc_right ht.2)
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hu.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hd s ⟨hs.1, hs.2.trans_le ht.2⟩) hint
  have heq : (∫ s in a..t, (hLp.toLp d) s) = ∫ s in a..t, d s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) hLp.coeFn_toLp
  rw [heq, avp, add_comm, sub_add_cancel]
private theorem yYb {a b t : ℝ} (ht : t ∈ Icc a b)
    (v : axc E a b) :
    (∫ s in Icc a t, v s ∂volume.restrict (Icc a b)) = ∫ s in a..t, v s := by
  rw [Measure.restrict_restrict_of_subset (Icc_subset_Icc_right ht.2),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
theorem l97 {a b : ℝ}
    (u : ℕ → ℝ → E) (g : ℝ → E) (v : ℕ → axc E a b) (w : axc E a b)
    (anz : ∀ k t, t ∈ Icc a b → u k t = u k a + ∫ s in a..t, v k s)
    (hpoint : ∀ t ∈ Icc a b, Tendsto (fun k ↦ u k t) atTop (𝓝 (g t)))
    (aaj : ∀ l : axc E a b →L[ℝ] ℝ,
      Tendsto (fun k ↦ l (v k)) atTop (𝓝 (l w))) {t : ℝ} (ht : t ∈ Icc a b) :
    g t = g a + ∫ s in a..t, w s := by
  apply ext_inner_left ℝ
  intro z
  let test : axc E a b :=
    indicatorConstLp 2 (s := Icc a t) measurableSet_Icc (measure_ne_top _ _) z
  have af3 (q : axc E a b) :
      inner ℝ test q = inner ℝ z (∫ s in a..t, q s) := by
    dsimp only [test]
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ]
    rw [yYb ht q]
  have hw := aaj (innerSL ℝ test)
  change Tendsto (fun k ↦ inner ℝ test (v k)) atTop (𝓝 (inner ℝ test w)) at hw
  simp only [af3] at hw
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsum := (Filter.Tendsto.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := z)) (hpoint a ha)).add hw
  have hsum' : Tendsto (fun k ↦ inner ℝ z (u k t)) atTop
      (𝓝 (inner ℝ z (g a + ∫ s in a..t, w s))) := by
    simpa only [inner_add_right, anz _ _ ht] using hsum
  exact tendsto_nhds_unique
    (Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds (hpoint t ht)) hsum'
theorem gKo {a b : ℝ} (hab : a ≤ b)
    (u : ℝ → E) (w : axc E a b)
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r) :
    ∀ᵐ s ∂volume.restrict (Icc a b), Qc u (w s) s := by
  have avp := (yYa hab w).ae_hasDerivAt_integral
  rw [uIcc_of_le hab] at avp
  have hmem : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae avp, hmem] with s hs hsI
  have hd := (hs (Ioo_subset_Icc_self hsI) a ⟨le_rfl, hab⟩).const_add (u a)
  apply hd.congr_of_eventuallyEq
  exact eventually_of_mem (Ioo_mem_nhds hsI.1 hsI.2)
    (fun r hr ↦ anz r (Ioo_subset_Icc_self hr))
end PoincareMT.acL
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.aun
  (gAe qce qcf iBl aPc aQC dbM dbN qcg qch eQV gAi iBm)
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Topology
open scoped ENNReal
namespace PoincareMT.acL
variable {A E : Type*} [MeasurableSpace A] [Qa E] [Qf ℝ E]
noncomputable def ben (μ : Measure A)
    (B : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ μ) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).lpPairing μ 2 2).comp
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).holderL μ ∞ 2 2 B)
set_option maxHeartbeats 800000 in
theorem c3n {μ : Measure A}
    (B : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ μ) (v w : Lp E 2 μ) :
    ben μ B v w = ∫ t, B t (v t) (w t) ∂μ := by
  simp only [ben, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.holderL_apply_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousLinearMap.coeFn_holder (𝕜 := ℝ)
    (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E) (G := E →L[ℝ] ℝ) (r := 2)
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)) B v]
    with t ht
  exact congrArg (fun l : E →L[ℝ] ℝ ↦ l (w t)) ht
set_option maxHeartbeats 800000 in
theorem miX (μ : Measure A)
    (B : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ μ) :
    ‖ben (E := E) μ B‖ ≤ ‖B‖ := by
  have hI : ‖(L1.integralCLM' ℝ : Lp ℝ 1 μ →L[ℝ] ℝ)‖ ≤ 1 :=
    L1.norm_Integral_le_one
  have hP : ‖(ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).lpPairing μ 2 2‖ ≤ 1 := by
    unfold ContinuousLinearMap.lpPairing
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    calc
      _ ≤ 1 * 1 := mul_le_mul
        ((ContinuousLinearMap.norm_postcomp_le (E := Lp E 2 μ)
          (L1.integralCLM' ℝ : Lp ℝ 1 μ →L[ℝ] ℝ)).trans hI)
        ((ContinuousLinearMap.norm_holderL_le (μ := μ) (p := 2) (q := 2) (r := 1)
          (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))).trans ContinuousLinearMap.norm_id_le)
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let S := ContinuousLinearMap.holderL (𝕜 := ℝ)
    (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E) (G := E →L[ℝ] ℝ)
    μ ∞ 2 2 (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have hS : ‖S B‖ ≤ ‖B‖ := by
    apply (S B).opNorm_le_bound (norm_nonneg B)
    intro v
    have h := ContinuousLinearMap.norm_holder_apply_apply_le (𝕜 := ℝ)
      (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E) (G := E →L[ℝ] ℝ) (r := 2)
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)) B v
    have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hid (norm_nonneg B)) (norm_nonneg v)
    exact h.trans (by simpa only [one_mul] using hmul)
  change ‖((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).lpPairing μ 2 2).comp
    (S B)‖ ≤ _
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  calc
    _ ≤ 1 * ‖B‖ := mul_le_mul hP hS
      (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ = ‖B‖ := one_mul _
theorem miY {F : Type*} [Qa F] {μ : Measure A}
    {f : A → F} (hf : MemLp f ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) : ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hbound)).trans_eq (ENNReal.toReal_ofReal hC)
theorem iBh {μ : Measure A}
    {B : A → E →L[ℝ] E →L[ℝ] ℝ} (hB : MemLp B ∞ μ)
    (hpos : ∀ᵐ t ∂μ, ∀ z, 0 ≤ B t z z) (v : Lp E 2 μ) :
    0 ≤ ben μ (hB.toLp B) v v := by
  rw [c3n]
  apply integral_nonneg_of_ae
  filter_upwards [MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] ℝ) hB, hpos] with t hrep ht
  rw [hrep]
  exact ht (v t)
theorem miZ {μ : Measure A}
    {B D : A → E →L[ℝ] E →L[ℝ] ℝ} (hB : MemLp B ∞ μ) (hD : MemLp D ∞ μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (yJ : ∀ᵐ t ∂μ, ‖B t - D t‖ ≤ δ) :
    ‖ben μ (hB.toLp B) - ben μ (hD.toLp D)‖ ≤ δ := by
  have heq : ben μ (hB.toLp B) - ben μ (hD.toLp D) =
      ben μ ((hB.sub hD).toLp (B - D)) := by
    rw [MemLp.toLp_sub hB hD]
    simp only [ben, map_sub, ContinuousLinearMap.comp_sub]
  rw [heq]
  exact (miX μ _).trans (miY _ hδ yJ)
theorem bJE {V : Type*} [Qa V]
    {a b : ℝ} {f : ℝ → V} (hf : Qh f (Set.Icc a b)) :
    MemLp f ∞ (volume.restrict (Set.Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hC s hs
theorem eWl {a b : ℝ}
    (B : ℕ → ℝ → E →L[ℝ] E →L[ℝ] ℝ) (D : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ k, MemLp (B k) ∞ (volume.restrict (Set.Icc a b)))
    (hD : MemLp D ∞ (volume.restrict (Set.Icc a b)))
    (hlim : Je B D atTop (Set.Icc a b)) :
    Tendsto (fun k ↦ ‖ben _ ((hB k).toLp (B k)) -
      ben _ (hD.toLp D)‖) atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpair : Je (fun k s ↦ (D s, B k s))
      (fun s ↦ (D s, D s)) atTop (Set.Icc a b) := by
    intro U hU
    obtain ⟨u, hu, v', hv', huv⟩ := entourageProd_subset hU
    filter_upwards [hlim v' hv'] with k hk
    intro s hs
    apply huv
    exact ⟨refl_mem_uniformity hu, hk s hs⟩
  have hdiff : Je (fun k s ↦ B k s - D s)
      (fun _ : ℝ ↦ (0 : E →L[ℝ] E →L[ℝ] ℝ)) atTop (Set.Icc a b) := by
    simpa only [Function.comp_def, sub_self] using
      (uniformContinuous_snd.sub uniformContinuous_fst).comp_tendstoUniformlyOn hpair
  have mi0 : Je (fun k s ↦ ‖B k s - D s‖)
      (fun _ : ℝ ↦ (0 : ℝ)) atTop (Set.Icc a b) := by
    simpa only [Function.comp_def, ContinuousLinearMap.opNorm_zero] using
      (uniformContinuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)).comp_tendstoUniformlyOn hdiff
  have hlim' : ∀ᶠ k in atTop, ∀ s ∈ Set.Icc a b,
      ‖B k s - D s‖ < ε / 2 := by
    simpa only [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] using
      (Metric.tendstoUniformlyOn_iff.mp mi0) (ε / 2) (half_pos hε)
  filter_upwards [hlim'] with k hk
  have hnorm : ‖ben _ ((hB k).toLp (B k)) -
      ben _ (hD.toLp D)‖ ≤ ε / 2 :=
    miZ (hB k) hD (half_pos hε).le (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hk s hs).le)
  simpa only [Real.dist_eq, sub_zero,
    abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] using
    (lt_of_le_of_lt hnorm (half_lt_self hε))
end PoincareMT.acL
end
section
open Set Filter Topology MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.acL
theorem yVT {X : Type*} [Qz X]
    (α : ℝ → X) (v : ℝ → ℝ) (hv : Qh v (Icc 0 1))
    (hnonneg : ∀ t ∈ Icc 0 1, 0 ≤ v t)
    (hinc : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, s ≤ t →
      dist (α s) (α t) ≤ ∫ r in s..t, v r) :
    ∃ β : Icc (0 : ℝ) 1 → X,
      β ⟨0, le_rfl, zero_le_one⟩ = α 0 ∧
      β ⟨1, zero_le_one, le_rfl⟩ = α 1 ∧
      ∀ s t, dist (β s) (β t) ≤ (1 + ∫ r in (0 : ℝ)..1, v r) * dist s t := by
  classical
  let L := ∫ r in (0 : ℝ)..1, v r
  let H := fun t : ℝ ↦ t + ∫ r in (0 : ℝ)..t, v r
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one hnonneg
  have hint (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      Qm v volume s t := by
    apply ContinuousOn.intervalIntegrable
    exact hv.mono (uIcc_subset_Icc hs ht)
  have biK : Qh H (Icc 0 1) := by
    apply continuousOn_id.add
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' (hint 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
  have gqk (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      H t - H s = t - s + ∫ r in s..t, v r := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 s ⟨le_rfl, zero_le_one⟩ hs) (hint s t hs ht)
    dsimp only [H]
    linarith
  have gL8 : StrictMonoOn H (Icc 0 1) := by
    intro s hs t ht hst
    have hnon := intervalIntegral.integral_nonneg (μ := volume) hst.le
      (fun r hr ↦ hnonneg r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
    have h := gqk s t hs ht
    linarith
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = 1 + L := rfl
  have hsurj (t : Icc (0 : ℝ) 1) : ∃ r ∈ Icc 0 1, H r = (1 + L) * t := by
    have hmem : (1 + L) * t ∈ Icc (H 0) (H 1) := by
      rw [hH0, hH1]
      exact ⟨mul_nonneg (by linarith) t.2.1,
        (mul_le_mul_of_nonneg_left t.2.2 (by linarith)).trans_eq (mul_one _)⟩
    rw [← biK.image_Icc_of_monotoneOn zero_le_one gL8.monotoneOn] at hmem
    exact hmem
  choose r hr hreq using hsurj
  have hr0 : r ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    apply gL8.injOn (hr _) ⟨le_rfl, zero_le_one⟩
    rw [hreq, hH0, mul_zero]
  have hr1 : r ⟨1, zero_le_one, le_rfl⟩ = 1 := by
    apply gL8.injOn (hr _) ⟨zero_le_one, le_rfl⟩
    rw [hreq, hH1, mul_one]
  have cOs {s t : Icc (0 : ℝ) 1} (hst : s ≤ t) : r s ≤ r t := by
    by_contra h
    have hlt := gL8 (hr t) (hr s) (lt_of_not_ge h)
    rw [hreq, hreq] at hlt
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from hst)
      (show (0 : ℝ) ≤ 1 + L by linarith))) hlt
  have hbound (s t : Icc (0 : ℝ) 1) (hst : s ≤ t) :
      dist (α (r s)) (α (r t)) ≤ (1 + L) * ((t : ℝ) - s) := by
    have hrs := cOs hst
    have hd := gqk (r s) (r t) (hr s) (hr t)
    rw [hreq, hreq] at hd
    have h := hinc (r s) (hr s) (r t) (hr t) hrs
    nlinarith
  refine ⟨fun t ↦ α (r t), congrArg α hr0, congrArg α hr1, ?_⟩
  intro s t
  rcases le_total s t with hst | hts
  · simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm (s : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))] using hbound s t hst
  · simpa only [dist_comm (α (r t)), Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hts))] using hbound t s hts
end PoincareMT.acL
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.aun
  (iEb eXd qbA qbB f1q qbC qbD qbE qbF mhY)
end PoincareMT.acL
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.aun
  (qbk dVQ mhN gMa mhO qbl qbm)
end PoincareMT.acL
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (a2O b0C czC dzE lvG)
end PoincareMT.acL
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped intervalIntegral
namespace PoincareMT.xT
theorem y9i (e e' : ℝ → ℝ) (H A : ℝ)
    (_hH : 0 ≤ H) (hA : 0 ≤ A)
    (hc : Qh e (Set.Icc 0 H))
    (he : ∀ s ∈ Set.Icc 0 H, 0 ≤ e s)
    (hd : ∀ s ∈ Set.Icc 0 H, Qc e (e' s) s)
    (hbound : ∀ s ∈ Set.Icc 0 H, |e' s| ≤ A * (e s + 1)) :
    ∀ s ∈ Set.Icc 0 H, e 0 + 1 ≤ (e s + 1) * Real.exp (A * s) := by
  intro s hs
  let er : ℝ → ℝ := fun r ↦ e (s - r)
  let er' : ℝ → ℝ := fun r ↦ -e' (s - r)
  have hmap : Set.MapsTo (fun r : ℝ ↦ s - r) (Set.Icc 0 s) (Set.Icc 0 H) := by
    intro r hr
    change 0 ≤ s - r ∧ s - r ≤ H
    constructor <;> linarith [hr.1, hr.2, hs.2]
  have hce : Qh er (Set.Icc 0 s) := by
    exact hc.comp (continuousOn_const.sub continuousOn_id) hmap
  have hee : ∀ r ∈ Set.Icc 0 s, 0 ≤ er r := fun r hr ↦ he (s - r) (hmap hr)
  have hde : ∀ r ∈ Set.Ico 0 s, Qc er (er' r) r := by
    intro r hr
    have h := (hd (s - r) (hmap ⟨hr.1, hr.2.le⟩)).comp r
      ((hasDerivAt_const r s).sub (hasDerivAt_id r))
    simpa only [Function.comp_def, er, er', zero_sub, mul_neg_one] using h
  have hbe : ∀ r ∈ Set.Ico 0 s, |er' r| ≤ A * (er r + 1) := by
    intro r hr
    simpa only [er', er, abs_neg] using hbound (s - r) (hmap ⟨hr.1, hr.2.le⟩)
  have h := qgm er er' s A hs.1 hA hce hee hde hbe s
    ⟨hs.1, le_rfl⟩
  simpa only [er, sub_self, sub_zero, mul_comm] using h
theorem y9j (e e' : ℝ → ℝ) (H A : ℝ)
    (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hc : Qh e (Set.Icc 0 H))
    (he : ∀ s ∈ Set.Icc 0 H, 0 ≤ e s)
    (hd : ∀ s ∈ Set.Icc 0 H, Qc e (e' s) s)
    (hbound : ∀ s ∈ Set.Icc 0 H, |e' s| ≤ A * (e s + 1)) :
    H * (e 0 + 1) ≤ Real.exp (A * H) *
      (∫ s in (0 : ℝ)..H, e s + 1) := by
  have hpoint : ∀ s ∈ Set.Icc 0 H, e 0 + 1 ≤
      Real.exp (A * H) * (e s + 1) := by
    intro s hs
    calc
      e 0 + 1 ≤ (e s + 1) * Real.exp (A * s) :=
        y9i e e' H A hH hA hc he hd hbound s hs
      _ ≤ (e s + 1) * Real.exp (A * H) := by
        have hexp : Real.exp (A * s) ≤ Real.exp (A * H) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hA)
        exact mul_le_mul_of_nonneg_left hexp (by linarith [he s hs])
      _ = Real.exp (A * H) * (e s + 1) := by ring
  have hi : Qm (fun s : ℝ ↦ e s + 1) MeasureTheory.volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hH] using hc.add_const 1
  have hconst : Qm (fun _ : ℝ ↦ e 0 + 1) MeasureTheory.volume 0 H :=
    continuousOn_const.intervalIntegrable
  have hm := intervalIntegral.integral_mono_on hH hconst (hi.const_mul (Real.exp (A * H)))
    (fun s hs ↦ hpoint s hs)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_smul,
    intervalIntegral.integral_const_mul] using hm
theorem y9k (e e' R : ℝ → ℝ) (H A C : ℝ)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc : Qh e (Set.Icc 0 H))
    (he : ∀ s ∈ Set.Icc 0 H, 0 ≤ e s)
    (hd : ∀ s ∈ Set.Icc 0 H, Qc e (e' s) s)
    (hbound : ∀ s ∈ Set.Icc 0 H, |e' s| ≤ A * (e s + 1))
    (hRc : Qh R (Set.Icc 0 H))
    (hR : ∀ s ∈ Set.Icc 0 H, |R s| ≤ C) :
    H * (e 0 + 1) ≤ Real.exp (A * H) *
      (2 * (∫ s in (0 : ℝ)..H, 2 * s ^ 2 * R s + (1 / 2 : ℝ) * e s) +
        4 * C * H ^ 3 + H) := by
  let L : ℝ → ℝ := fun s ↦ 2 * s ^ 2 * R s + (1 / 2 : ℝ) * e s
  have hi : Qm e MeasureTheory.volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hH] using hc
  have hLi : Qm L MeasureTheory.volume 0 H := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hH]
    exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hRc).add
      (continuousOn_const.mul hc)
  have hpoint : ∀ s ∈ Set.Icc 0 H, e s ≤ 2 * L s + 4 * C * H ^ 2 := by
    intro s hs
    have b59 := (abs_le.mp (hR s hs)).1
    have hs2 : s ^ 2 ≤ H ^ 2 := by nlinarith [hs.1, hs.2]
    have h1 := mul_le_mul_of_nonneg_left b59 (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_left hs2 hC
    dsimp [L]
    nlinarith
  have zQ := intervalIntegral.integral_mono_on hH hi
    ((hLi.const_mul 2).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hLi.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at zQ
  simp only [sub_zero, smul_eq_mul] at zQ
  have ano := y9j e e' H A hH hA hc he hd hbound
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const] at ano
  simp only [sub_zero, smul_eq_mul, mul_one] at ano
  apply ano.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  dsimp [L] at zQ
  nlinarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qf ℝ E]
theorem lwz
    (C : ℝ × E → ℝ) (a : ℝ → E) (R : ℝ → E →L[ℝ] ℝ)
    (hC : Qr ℝ ∞ C (0, 0)) (hmin : IsLocalMin C (0, 0))
    (ha : Qr ℝ ∞ a 0) (ha0 : deriv a 0 = 0)
    (hR : Qv ℝ R 0)
    (fO : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ C (t, 0) (1, 0) = R t (deriv a t))
    (kJ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, fderiv ℝ C (t, 0) (0, v) = R t v) :
    deriv R 0 = 0 := by
  have hR0 : R 0 = 0 := by
    ext v
    have h := kJ.self_of_nhds v
    rw [hmin.fderiv_eq_zero] at h
    exact h.symm
  have hDC : Qv ℝ (fderiv ℝ C) (0, (0 : E)) :=
    (hC.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hpartial (v : ℝ × E) :
      Qc (fun t ↦ fderiv ℝ C (t, 0) v)
        (fderiv ℝ (fderiv ℝ C) (0, 0) (1, 0) v) 0 := by
    simpa using (hDC.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : E)))).clm_apply
        (hasDerivAt_const (0 : ℝ) v)
  have hDa : Qv ℝ (deriv a) 0 :=
    (ha.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have ad7 : Qc (fun t ↦ R t (deriv a t)) 0 0 := by
    simpa only [ha0, hR0, map_zero, ContinuousLinearMap.zero_apply, add_zero] using
      hR.hasDerivAt.clm_apply hDa.hasDerivAt
  have hdiag : fderiv ℝ (fderiv ℝ C) (0, 0) (1, 0) (1, 0) = 0 :=
    (hpartial (1, 0)).unique (ad7.congr_of_eventuallyEq fO)
  ext v
  have aNB := y9v C (0, 0) hC hmin (1, 0) hdiag (0, v)
  have aJ1 : Qc (fun t ↦ R t v) (deriv R 0 v) 0 := by
    simpa only [map_zero, add_zero] using hR.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have heq : (fun t ↦ fderiv ℝ C (t, 0) (0, v)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ R t v :=
    kJ.mono (fun _ h ↦ h v)
  exact ((hpartial (0, v)).unique (aJ1.congr_of_eventuallyEq heq)).symm.trans aNB
end PoincareMT.xT
end
section
open scoped Topology intervalIntegral
open Set Filter
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qf ℝ E]
noncomputable def dVY (c : ℝ) (v : C(Set.Icc (-1 : ℝ) 1, E)) :
    C(Set.Icc (-1 : ℝ) 1, E) :=
  v.comp ⟨fun r ↦ bJK (c * (r : ℝ)),
    bJK.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
@[simp] theorem qfO (c : ℝ) (v : C(Set.Icc (-1 : ℝ) 1, E))
    (r : Set.Icc (-1 : ℝ) 1) :
    dVY c v r = v (bJK (c * (r : ℝ))) := rfl
theorem y7x (c : ℝ) (v : C(Set.Icc (-1 : ℝ) 1, E)) (x : E) :
    ‖dVY c v - ContinuousMap.const _ x‖ ≤ ‖v - ContinuousMap.const _ x‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro r
  exact (v - ContinuousMap.const _ x).norm_coe_le_norm
    (bJK (c * (r : ℝ)))
variable [Qq E]
theorem y7z (f : C(E, E)) (x : E) (a : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, E))
    (hv : v = ContinuousMap.const _ x + a • dVX (f.comp v))
    (r : ℝ) (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    Qc (fun s : ℝ ↦ v (bJK s))
      (a • f (v (bJK r))) r := by
  have hd : Qc
      (fun t : ℝ ↦ x + a • ∫ s in 0..t, (f.comp v) (bJK s))
      (a • f (v (bJK r))) r :=
    (HasDerivAt.const_smul a (y83 (f.comp v) r hr)).const_add x
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  have hsI : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  rw [mlM hsI]
  have h := congrArg (fun w : C(Set.Icc (-1 : ℝ) 1, E) ↦ w ⟨s, hsI⟩) hv
  exact h
theorem y7y (f : C(E, E)) (x : E) (a c : ℝ)
    (v : C(Set.Icc (-1 : ℝ) 1, E))
    (hv : v = ContinuousMap.const _ x + a • dVX (f.comp v)) (hc : |c| ≤ 1) :
    dVY c v = ContinuousMap.const _ x +
      (a * c) • dVX (f.comp (dVY c v)) := by
  ext r
  have hcr : c * (r : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_mul hc (abs_le.mpr r.property) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hInt : (∫ s in 0..(r : ℝ), f (v (bJK (c * s)))) =
      ∫ s in 0..(r : ℝ), (f.comp (dVY c v)) (bJK s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hsI : s ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.uIcc_subset_Icc (by norm_num) r.property hs
    change f (v (bJK (c * s))) =
      (f.comp (dVY c v)) (bJK s)
    rw [mlM hsI]
    rfl
  have h := congrArg (fun w : C(Set.Icc (-1 : ℝ) 1, E) ↦
    w ⟨c * (r : ℝ), hcr⟩) hv
  change v ⟨c * (r : ℝ), hcr⟩ =
    x + a • ∫ s in 0..c * (r : ℝ), f (v (bJK s)) at h
  rw [qfO, mlM hcr, h]
  change x + a • (∫ s in 0..c * (r : ℝ), f (v (bJK s))) =
    x + (a * c) • ∫ s in 0..(r : ℝ),
      (f.comp (dVY c v)) (bJK s)
  rw [← hInt, mul_smul]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (fun s ↦ f (v (bJK s))) (a := 0) (b := (r : ℝ)) c
  rw [mul_zero] at hsub
  rw [hsub]
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qi (Qe ℝ (Fin n)) M] [Qo (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def eer (α β : ℝ → M) (p : M) (c r d s : ℝ) : M := by
  classical
  let e := chartAt E p
  exact if s < c - r then α s else if c + r < s then β s else
    e.symm (bAF (fun t ↦ e (α t)) (fun t ↦ e (β t)) c d s)
theorem j3i (α β : ℝ → M) (p : M) (c r d s : ℝ)
    (hs : s ∈ Set.Icc (c - r) (c + r)) :
    eer (n := n) α β p c r d s = (chartAt E p).symm
      (bAF (fun t ↦ (chartAt E p) (α t)) (fun t ↦ (chartAt E p) (β t)) c d s) := by
  simp only [eer, if_neg (not_lt.mpr hs.1), if_neg (not_lt.mpr hs.2)]
theorem qf4 (α β : ℝ → M) (p : M) (c r d : ℝ)
    (hr : 0 < r) (hd : 0 < d)
    (hα : ∀ s ∈ Set.Icc (c - r) (c + r), α s ∈ (chartAt E p).source)
    (s : ℝ) (hs : s ≤ c - d) : eer (n := n) α β p c r d s = α s := by
  by_cases hsr : s < c - r
  · simp only [eer, if_pos hsr]
  · have hsr' : s ≤ c + r := by linarith
    rw [j3i (n := n) α β p c r d s ⟨le_of_not_gt hsr, hsr'⟩,
      y7V _ _ c hd hs]
    exact (chartAt E p).left_inv (hα s ⟨le_of_not_gt hsr, hsr'⟩)
theorem qf5 (α β : ℝ → M) (p : M) (c r d : ℝ)
    (hr : 0 < r) (hd : 0 < d)
    (hβ : ∀ s ∈ Set.Icc (c - r) (c + r), β s ∈ (chartAt E p).source)
    (s : ℝ) (hs : c + d ≤ s) : eer (n := n) α β p c r d s = β s := by
  have hsr : ¬s < c - r := by linarith
  by_cases hrs : c + r < s
  · simp only [eer, if_neg hsr, if_pos hrs]
  · rw [j3i (n := n) α β p c r d s ⟨le_of_not_gt hsr, le_of_not_gt hrs⟩,
      y7W _ _ c hd hs]
    exact (chartAt E p).left_inv (hβ s ⟨le_of_not_gt hsr, le_of_not_gt hrs⟩)
theorem y8e (α β : ℝ → M) (p : M) (c r d : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hdr : d < r) (D : Set ℝ) (hD : IsOpen D)
    (hI : Set.Icc (c - r) (c + r) ⊆ D)
    (hα : Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D)
    (hβ : Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β D)
    (hαs : ∀ s ∈ Set.Icc (c - r) (c + r), α s ∈ (chartAt E p).source)
    (hβs : ∀ s ∈ Set.Icc (c - r) (c + r), β s ∈ (chartAt E p).source)
    (bVT : ∀ s ∈ Set.Ioo (c - r) (c + r),
      bAF (fun t ↦ (chartAt E p) (α t)) (fun t ↦ (chartAt E p) (β t)) c d s ∈
        (chartAt E p).target) :
    Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (eer (n := n) α β p c r d) D := by
  have hac : Qd ℝ ∞ (fun t ↦ (chartAt E p) (α t)) (Set.Ioo (c - r) (c + r)) :=
    (contMDiffOn_chart.comp (hα.mono (Set.Ioo_subset_Icc_self.trans hI))
      (fun s hs ↦ hαs s (Set.Ioo_subset_Icc_self hs))).contDiffOn
  have hbc : Qd ℝ ∞ (fun t ↦ (chartAt E p) (β t)) (Set.Ioo (c - r) (c + r)) :=
    (contMDiffOn_chart.comp (hβ.mono (Set.Ioo_subset_Icc_self.trans hI))
      (fun s hs ↦ hβs s (Set.Ioo_subset_Icc_self hs))).contDiffOn
  have hmid := (contMDiffOn_chart_symm (I := 𝓡 n) (x := p)).comp
    (qfU _ _ c d _ hac hbc).contMDiffOn bVT
  intro s hs
  by_cases hl : s < c - d
  · have heq : eer (n := n) α β p c r d =ᶠ[𝓝 s] α := by
      filter_upwards [gt_mem_nhds hl] with t ht
      exact qf4 (n := n) α β p c r d hr hd hαs t ht.le
    exact ((hα.contMDiffAt (hD.mem_nhds hs)).congr_of_eventuallyEq heq).contMDiffWithinAt
  by_cases hh : c + d < s
  · have heq : eer (n := n) α β p c r d =ᶠ[𝓝 s] β := by
      filter_upwards [lt_mem_nhds hh] with t ht
      exact qf5 (n := n) α β p c r d hr hd hβs t ht.le
    exact ((hβ.contMDiffAt (hD.mem_nhds hs)).congr_of_eventuallyEq heq).contMDiffWithinAt
  have hsI : s ∈ Set.Ioo (c - r) (c + r) := ⟨by linarith, by linarith⟩
  have heq : eer (n := n) α β p c r d =ᶠ[𝓝 s]
      (fun t ↦ (chartAt E p).symm
        (bAF (fun t ↦ (chartAt E p) (α t)) (fun t ↦ (chartAt E p) (β t)) c d t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht
    exact j3i (n := n) α β p c r d t (Set.Ioo_subset_Icc_self ht)
  exact ((hmid.contMDiffAt (isOpen_Ioo.mem_nhds hsI)).congr_of_eventuallyEq heq).contMDiffWithinAt
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff
namespace PoincareMT.xT
variable {E F N : Type*} [Qa E] [Qf ℝ E]
  [Qa F] [Qf ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [Qb N] [Qi F N] [Qo (𝓘(ℝ, F)) ∞ N]
set_option backward.isDefEq.respectTransparency false in
theorem fiE (f : E → N) (S : Set E) (hS : IsOpen S)
    (hf : Ql (𝓘(ℝ, E)) (𝓘(ℝ, F)) ∞ f S) (x : E) (hx : x ∈ S)
    (hbij : Function.Bijective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f x)) :
    ∃ e : Qp E N, x ∈ e.source ∧ e.source ⊆ S ∧
      Set.EqOn (e : E → N) f e.source ∧
      Ql (𝓘(ℝ, F)) (𝓘(ℝ, E)) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, Function.Bijective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f y) := by
  let c := chartAt F (f x)
  let D := S ∩ f ⁻¹' c.source
  let g : E → F := fun y ↦ c (f y)
  have hD : IsOpen D := hf.continuousOn.isOpen_inter_preimage hS c.open_source
  have hxD : x ∈ D := ⟨hx, mem_chart_source F (f x)⟩
  have hg : Qd ℝ ∞ g D :=
    (contMDiffOn_chart.comp (hf.mono Set.inter_subset_left) (fun y hy ↦ hy.2)).contDiffOn
  have hchain (y : E) (hy : y ∈ D) : fderiv ℝ g y =
      (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, F)) c (f y)).comp
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f y) := by
    have hc := (mdifferentiable_chart (I := 𝓘(ℝ, F)) (f x)).mdifferentiableAt hy.2
    have hfy := (hf.contMDiffAt (hS.mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hcomp : Ja g
        ((mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, F)) c (f y)).comp
          (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) f y)) y :=
      (hc.hasMFDerivAt.comp y hfy.hasMFDerivAt).hasFDerivAt
    exact hcomp.fderiv
  have lC (y : E) (hy : y ∈ D) :
      Function.Bijective (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, F)) c (f y)) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, F)) (f x)).mfderiv_bijective hy.2
  have hgx : Function.Bijective (fderiv ℝ g x) := by
    rw [hchain x hxD]
    exact (lC x hxD).comp hbij
  obtain ⟨e0, hx0, h0D, he0, hinv, hderiv⟩ := ijc g D hD hg x hxD hgx
  let e := e0.trans c.symm
  have f0H : x ∈ e.source := by
    refine ⟨hx0, ?_⟩
    change e0 x ∈ c.target
    rw [he0]
    exact c.map_source hxD.2
  have j3o : e.source ⊆ D := fun y hy ↦ h0D hy.1
  refine ⟨e, f0H, (fun y hy ↦ (j3o hy).1), ?_, ?_, ?_⟩
  · intro y hy
    change c.symm (e0 y) = f y
    rw [he0]
    exact c.left_inv (j3o hy).2
  · have hc : Ql (𝓘(ℝ, F)) (𝓘(ℝ, F)) ∞ c e.target :=
      contMDiffOn_chart.mono (fun y hy ↦ hy.1)
    exact hinv.contMDiffOn.comp hc (fun y hy ↦ hy.2)
  · intro y hy
    have hb := hderiv y hy.1
    rw [hchain y (j3o hy)] at hb
    constructor
    · intro v w hvw
      apply hb.1
      exact congrArg (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, F)) c (f y)) hvw
    · intro v
      obtain ⟨w, hw⟩ := hb.2 (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, F)) c (f y) v)
      exact ⟨w, (lC y (j3o hy)).1 hw⟩
end PoincareMT.xT
end
section
open scoped ContDiff Topology intervalIntegral
open Set
namespace PoincareMT.xT
noncomputable def f2a : C(ℝ, Set.Icc (0 : ℝ) 1) :=
  ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
@[simp] theorem y8C {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    f2a r = ⟨r, hr⟩ :=
  Set.projIcc_of_mem zero_le_one hr
noncomputable def gMP : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ := by
  let L : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun v ↦ ∫ r in (0 : ℝ)..1, v (f2a r)
    map_add' := by
      intro v w
      exact intervalIntegral.integral_add
        ((v.continuous.comp f2a.continuous).intervalIntegrable _ _)
        ((w.continuous.comp f2a.continuous).intervalIntegrable _ _)
    map_smul' := by
      intro c v
      exact intervalIntegral.integral_smul c _
  }
  refine L.mkContinuous 1 ?_
  intro v
  change ‖∫ r in (0 : ℝ)..1, v (f2a r)‖ ≤ 1 * ‖v‖
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (fun r _ ↦ v.norm_coe_le_norm (f2a r))
@[simp] theorem y8D (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    gMP v = ∫ r in (0 : ℝ)..1, v (f2a r) := rfl
variable {E : Type} [Qa E] [Qf ℝ E]
noncomputable def gMQ : (E × ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, E × ℝ) := by
  let L : (E × ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) 1, E × ℝ) := {
    toFun := fun z ↦ ⟨fun r ↦ (z.1, z.2 * (r : ℝ)),
      continuous_const.prodMk (continuous_const.mul continuous_subtype_val)⟩
    map_add' := by
      intro z w
      apply ContinuousMap.ext
      intro r
      change (z.1 + w.1, (z.2 + w.2) * (r : ℝ)) =
        (z.1 + w.1, z.2 * (r : ℝ) + w.2 * (r : ℝ))
      rw [add_mul]
    map_smul' := by
      intro c z
      apply ContinuousMap.ext
      intro r
      change (c • z.1, (c * z.2) * (r : ℝ)) =
        (c • z.1, c * (z.2 * (r : ℝ)))
      rw [mul_assoc]
  }
  refine L.mkContinuous 1 ?_
  intro z
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg z)).2
  intro r
  change ‖(z.1, z.2 * (r : ℝ))‖ ≤ ‖z‖
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le (le_max_left _ _)
  calc
    ‖z.2 * (r : ℝ)‖ = ‖z.2‖ * |(r : ℝ)| := by simp only [norm_mul, Real.norm_eq_abs]
    _ ≤ ‖z.2‖ * 1 := mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg r.property.1]; exact r.property.2) (norm_nonneg _)
    _ ≤ max ‖z.1‖ ‖z.2‖ := by rw [mul_one]; exact le_max_right _ _
@[simp] theorem y8E (z : E × ℝ) (r : Set.Icc (0 : ℝ) 1) :
    gMQ z r = (z.1, z.2 * (r : ℝ)) := rfl
theorem mlH (f : ℝ → ℝ) (a : ℝ) :
    (∫ s in 0..a, f s) = a * ∫ r in (0 : ℝ)..1, f (a * r) := by
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f a).symm
theorem y8F [FiniteDimensional ℝ E]
    (g : E × ℝ → ℝ) (hg : Qk ℝ ∞ g) :
    Qk ℝ ∞ (fun z : E × ℝ ↦ ∫ s in 0..z.2, g (z.1, s)) := by
  let gC : C(E × ℝ, ℝ) := ⟨g, hg.continuous⟩
  have hsub := (qfQ (K := Set.Icc (0 : ℝ) 1) gC hg).comp
    (gMQ (E := E)).contDiff
  have havg : Qk ℝ ∞
      (fun z : E × ℝ ↦ gMP (gC.comp (gMQ z))) :=
    gMP.contDiff.comp hsub
  have heq (z : E × ℝ) :
      gMP (gC.comp (gMQ z)) =
        ∫ r in (0 : ℝ)..1, g (z.1, z.2 * r) := by
    rw [y8D]
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le zero_le_one] using hr
    simp only [ContinuousMap.comp_apply, y8C hr',
      y8E, gC, ContinuousMap.coe_mk]
  have akj : Qk ℝ ∞ (fun z : E × ℝ ↦
      z.2 * gMP (gC.comp (gMQ z))) := contDiff_snd.mul havg
  have hfun : (fun z : E × ℝ ↦ ∫ s in 0..z.2, g (z.1, s)) =
      (fun z : E × ℝ ↦ z.2 * gMP (gC.comp (gMQ z))) := by
    funext z
    rw [heq, mlH]
  rw [hfun]
  exact akj
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qf ℝ E]
theorem qgg (f : ℝ × ℝ → E) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qd ℝ ∞ f U) :
    Qd ℝ ∞ (fun z : ℝ × ℝ ↦ deriv (fun r ↦ f (r, z.2)) z.1) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  apply (hD.clm_apply (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).congr
  intro z hz
  exact (fHb f z.1 z.2
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).deriv
theorem y4U (f : ℝ × ℝ → E) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qd ℝ ∞ f U) :
    Qd ℝ ∞ (fun z : ℝ × ℝ ↦ deriv (fun r ↦ f (z.1, r)) z.2) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  apply (hD.clm_apply (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).congr
  intro z hz
  exact (d4W f z.1 z.2
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).deriv
theorem y81 (f : ℝ × ℝ → E) (s : ℝ)
    (hf : Qr ℝ ∞ f (s, 0)) (k : ℝ → E) (w : E)
    (hk : Qc k w 0)
    (nQ : ∀ᶠ u in 𝓝 (0 : ℝ), Qc (fun r ↦ f (r, u)) (k u) s) :
    Qc (fun r ↦ deriv (fun u ↦ f (r, u)) 0) w s := by
  let Y : ℝ → E := fun r ↦ deriv (fun u ↦ f (r, u)) 0
  have adx : Qr ℝ ∞ (fun z : ℝ × ℝ ↦ (s + z.1, z.2)) (0, 0) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd |>.contDiffAt
  have hF : Qr ℝ ∞ (fun z : ℝ × ℝ ↦ f (s + z.1, z.2)) (0, 0) := by
    have hf' : ContDiffAt ℝ ∞ f (s + 0, 0) := by simpa only [add_zero] using hf
    exact hf'.comp (0, 0) adx
  have fkr : ∀ᶠ u in 𝓝 (0 : ℝ), Qc (fun r ↦ f (s + r, u)) (k u) 0 := by
    filter_upwards [nQ] with u hu
    simpa only [Function.comp_def, id_eq, one_smul] using hu.scomp_of_eq 0
      ((hasDerivAt_id 0).const_add s) (add_zero s).symm
  have hY : Qc (fun r ↦ Y (s + r)) w 0 :=
    mkp (fun z : ℝ × ℝ ↦ f (s + z.1, z.2))
      hF k w hk fkr
  have wL := hY.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
  have hcancel (r : ℝ) : s + (r - s) = r := by ring
  simpa only [Function.comp_def, id_eq, one_smul, hcancel, Y] using wL
noncomputable def cmB (f : ℝ × ℝ → E) (z : ℝ × ℝ) : E × E :=
  (f z, deriv (fun r ↦ f (r, z.2)) z.1)
theorem qe5 (f : ℝ × ℝ → E) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : Qd ℝ ∞ f U) :
    Qd ℝ ∞ (cmB f) U :=
  hf.prodMk (qgg f U hU hf)
theorem y5O (f : ℝ × ℝ → E) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : Qd ℝ ∞ f U) (s : ℝ) (hs : (s, 0) ∈ U) :
    deriv (fun u ↦ cmB f (s, u)) 0 =
      (deriv (fun u ↦ f (s, u)) 0, deriv (fun r ↦ deriv (fun u ↦ f (r, u)) 0) s) := by
  let k : ℝ → E := fun u ↦ deriv (fun r ↦ f (r, u)) s
  have hk : Qv ℝ k 0 := by
    have hpartial := (qgg f U hU hf).contDiffAt (hU.mem_nhds hs)
    exact ((d4W _ s 0 (hpartial.differentiableAt (by simp))).differentiableAt)
  have nQ : ∀ᶠ u in 𝓝 (0 : ℝ), Qc (fun r ↦ f (r, u)) (k u) s := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hs)] with u hu
    exact (fHb f s u
      ((hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp))).differentiableAt.hasDerivAt
  have aIE := y81 f s (hf.contDiffAt (hU.mem_nhds hs))
    k (deriv k 0) hk.hasDerivAt nQ
  have hu := (d4W f s 0
    ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp))).differentiableAt.hasDerivAt
  exact (hu.prodMk (hk.hasDerivAt.congr_deriv aIE.deriv.symm)).deriv
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E V : Type*} [Qa E] [Qf ℝ E]
  [Qa V] [Qf ℝ V]
theorem b4S (f : ℝ × E → V) (s : ℝ) (y : E)
    (hf : Qv ℝ f (s, y)) :
    fderiv ℝ (fun x : E ↦ f (s, x)) y =
      (fderiv ℝ f (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h := hf.hasFDerivAt.comp y
    ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
  convert h.fderiv using 1 <;> ext u <;> rfl
set_option backward.isDefEq.respectTransparency false in
theorem qe8 (f : ℝ × E → E →L[ℝ] E →L[ℝ] V)
    (s : ℝ) (y u v w : E) (hf : Qv ℝ f (s, y)) :
    fderiv ℝ (fun x : E ↦ f (s, x) v w) y u = fderiv ℝ f (s, y) (0, u) v w := by
  have hi : Qv ℝ (fun x : E ↦ (s, x)) y :=
    (differentiableAt_const s).prodMk differentiableAt_id
  have hf' : Qv ℝ (fun x : E ↦ f (s, x)) y := hf.comp y hi
  have fO := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  have kJ := fO.clm_apply (hasFDerivAt_const w y)
  have h := congrArg (fun L : E →L[ℝ] V ↦ L u) kJ.fderiv
  rw [b4S f s y hf] at h
  simpa using h
theorem y5U (R : ℝ × E → ℝ) (U : Set (ℝ × E))
    (hU : IsOpen U) (hR : Qd ℝ ∞ R U) (s : ℝ) (y : E) (hz : (s, y) ∈ U)
    (v W : E) :
    let P : E → E →L[ℝ] ℝ := fun x ↦
      (fderiv ℝ R (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
    fderiv ℝ P y v W = fderiv ℝ (fun x ↦ fderiv ℝ (fun q : E ↦ R (s, q)) x W) y v := by
  let P : E → E →L[ℝ] ℝ := fun x ↦
    (fderiv ℝ R (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hRa := hR.contDiffAt (hU.mem_nhds hz)
  have hi : Qr ℝ ∞ (fun x : E ↦ (s, x)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have hP : Qv ℝ P y :=
    ((((hRa.fderiv_right (m := ∞) (by simp)).comp y hi).clm_comp
      contDiffAt_const).differentiableAt (by simp))
  have heq : (fun x ↦ P x W) =ᶠ[𝓝 y]
      (fun x ↦ fderiv ℝ (fun q : E ↦ R (s, q)) x W) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hz)] with x hx
    rw [b4S R s x
      ((hR.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  have h := (hP.hasFDerivAt.clm_apply (hasFDerivAt_const W y)).congr_of_eventuallyEq heq.symm
  simpa using (congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h.fderiv).symm
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def deL (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (v w : E) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((fderiv ℝ G z (0, v)) w + (fderiv ℝ G z (0, w)) v -
    (((ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).comp
        ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ E))))
noncomputable def a9u (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (v w : E) : E :=
  (G z).inverse (deL G z v w)
theorem fQg (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v) (v w u : E) :
    G z (a9u G z v w) u =
      (1 / 2 : ℝ) * (fderiv ℝ G z (0, v) w u +
        fderiv ℝ G z (0, w) v u - fderiv ℝ G z (0, u) v w) := by
  unfold a9u
  rw [(f14 (G z) hpos).self_apply_inverse]
  rfl
theorem mla (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set (ℝ × E)) (hU : IsOpen U) (hG : Qd ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v) :
    Qd ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦
      a9u G q.1 q.2.1 q.2.2) {q | q.1 ∈ U} := by
  let S : Set ((ℝ × E) × (E × E)) := {q | q.1 ∈ U}
  have hDG : Qd ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦ fderiv ℝ G q.1) S :=
    (hG.fderiv_of_isOpen hU (by simp)).comp contDiffOn_fst (fun q hq ↦ hq)
  have hv : Qd ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦ q.2.1) S :=
    contDiffOn_fst.comp contDiffOn_snd (fun _ _ ↦ Set.mem_univ _)
  have hw : Qd ℝ ∞ (fun q : (ℝ × E) × (E × E) ↦ q.2.2) S :=
    contDiffOn_snd.comp contDiffOn_snd (fun _ _ ↦ Set.mem_univ _)
  have fO := (hDG.clm_apply ((contDiffOn_const (c := (0 : ℝ))).prodMk hv)).clm_apply hw
  have kJ := (hDG.clm_apply ((contDiffOn_const (c := (0 : ℝ))).prodMk hw)).clm_apply hv
  have heval : Qd ℝ ∞
      (fun q : (ℝ × E) × (E × E) ↦ (ContinuousLinearMap.apply ℝ ℝ q.2.2).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) q.2.1)) S :=
    ((ContinuousLinearMap.apply ℝ ℝ).contDiff.contDiffOn.comp hw (fun _ _ ↦ Set.mem_univ _)).clm_comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)).contDiff.contDiffOn.comp hv
        (fun _ _ ↦ Set.mem_univ _))
  have hlast := heval.clm_comp (hDG.clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E)))
  have hC : Qd ℝ ∞
      (fun q : (ℝ × E) × (E × E) ↦ deL G q.1 q.2.1 q.2.2) S :=
    (contDiffOn_const (c := (1 / 2 : ℝ))).smul ((fO.add kJ).sub hlast)
  have hInv : Qd ℝ ∞ (fun z ↦ (G z).inverse) U := by
    intro z hz
    exact (f14 (G z) (hpos z hz)).contDiffAt_map_inverse
      |>.comp_contDiffWithinAt z (hG z hz)
  exact (hInv.comp contDiffOn_fst (fun _ h ↦ h)).clm_apply hC
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def mlh (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (R : ℝ × E → ℝ) (z : ℝ × E) (v : E) : E →L[ℝ] ℝ :=
  (2 * z.1 ^ 2) • (fderiv ℝ R z).comp (ContinuousLinearMap.inr ℝ ℝ E) -
    (fderiv ℝ G z (1, 0)) v - (fderiv ℝ G z (0, v)) v +
    (1 / 2 : ℝ) •
      (((ContinuousLinearMap.apply ℝ ℝ v).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).comp
        ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ E)))
noncomputable def aWu (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (R : ℝ × E → ℝ) (q : ℝ × (E × E)) : E × E :=
  (q.2.2, (G (q.1, q.2.1)).inverse (mlh G R (q.1, q.2.1) q.2.2))
theorem euj (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (R : ℝ × E → ℝ) (U : Set (ℝ × E)) (hU : IsOpen U)
    (hG : Qd ℝ ∞ G U) (hR : Qd ℝ ∞ R U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v) :
    Qd ℝ ∞ (aWu G R)
      {q : ℝ × (E × E) | (q.1, q.2.1) ∈ U} := by
  let W : Set (ℝ × (E × E)) := {q | (q.1, q.2.1) ∈ U}
  let P : ℝ × (E × E) → ℝ × E := fun q ↦ (q.1, q.2.1)
  let V : ℝ × (E × E) → E := fun q ↦ q.2.2
  have hP : Qk ℝ ∞ P := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hV : Qk ℝ ∞ V := contDiff_snd.comp contDiff_snd
  have hDG : Qd ℝ ∞ (fun q ↦ fderiv ℝ G (P q)) W :=
    (hG.fderiv_of_isOpen hU (by simp)).comp hP.contDiffOn (fun _ h ↦ h)
  have hDR : Qd ℝ ∞ (fun q ↦ fderiv ℝ R (P q)) W :=
    (hR.fderiv_of_isOpen hU (by simp)).comp hP.contDiffOn (fun _ h ↦ h)
  have hInv : Qd ℝ ∞ (fun z ↦ (G z).inverse) U := by
    intro z hz
    exact (f14 (G z) (hpos z hz)).contDiffAt_map_inverse
      |>.comp_contDiffWithinAt z (hG z hz)
  have mli : Qd ℝ ∞
      (fun q ↦ (fderiv ℝ R (P q)).comp (ContinuousLinearMap.inr ℝ ℝ E)) W :=
    hDR.clm_comp contDiffOn_const
  have aLS : Qd ℝ ∞ (fun q ↦ (fderiv ℝ G (P q) (1, 0)) (V q)) W :=
    (hDG.clm_apply contDiffOn_const).clm_apply hV.contDiffOn
  have hSpace : Qd ℝ ∞
      (fun q ↦ (fderiv ℝ G (P q) (0, V q)) (V q)) W :=
    (hDG.clm_apply (contDiffOn_const.prodMk hV.contDiffOn)).clm_apply hV.contDiffOn
  have aZA : Qd ℝ ∞
      (fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (V q)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (V q))) W :=
    ((ContinuousLinearMap.apply ℝ ℝ).contDiff.comp hV).contDiffOn.clm_comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)).contDiff.comp hV).contDiffOn
  have y63 : Qd ℝ ∞
      (fun q ↦ ((ContinuousLinearMap.apply ℝ ℝ (V q)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (V q))).comp
        ((fderiv ℝ G (P q)).comp (ContinuousLinearMap.inr ℝ ℝ E))) W :=
    aZA.clm_comp (hDG.clm_comp contDiffOn_const)
  have hC : Qd ℝ ∞ (fun q ↦ mlh G R (P q) (V q)) W :=
    ((((contDiffOn_const.mul (contDiffOn_fst.pow 2)).smul mli).sub aLS).sub hSpace).add
      ((contDiffOn_const (c := (1 / 2 : ℝ))).smul y63)
  exact hV.contDiffOn.prodMk
    ((hInv.comp hP.contDiffOn (fun _ h ↦ h)).clm_apply hC)
theorem mkr (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (R : ℝ × E → ℝ) (z : ℝ × E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v) (v w : E) :
    G z (aWu G R (z.1, (z.2, v))).2 w =
      2 * z.1 ^ 2 * fderiv ℝ R z (0, w) - fderiv ℝ G z (1, 0) v w -
        fderiv ℝ G z (0, v) v w + (1 / 2 : ℝ) * fderiv ℝ G z (0, w) v v := by
  change G z ((G z).inverse (mlh G R z v)) w = _
  rw [(f14 (G z) hpos).self_apply_inverse]
  rfl
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi (Qe ℝ (Fin n)) M]
  [Qo (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem qfy (p : M) (v : E) :
    Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : E ↦ Bundle.TotalSpace.mk' E ((chartAt E p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v))
      (chartAt E p).target := by
  have hc : Ql (𝓡 n) (𝓡 n) ∞ (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm
  have ht := hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (chartAt E p).open_target.uniqueMDiffOn
  have hv : Qs (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : E ↦ (⟨y, v⟩ : Jc (𝓡 n) E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : E ↦ v)).mpr contDiff_const
  have h := ht.comp hv.contMDiffOn (fun y hy ↦ hy)
  apply h.congr
  intro y hy
  change Bundle.TotalSpace.mk' E ((chartAt E p).symm y)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v) =
    Bundle.TotalSpace.mk' E ((chartAt E p).symm y)
      (mfderivWithin (𝓡 n) (𝓡 n) (chartAt E p).symm (chartAt E p).target y v)
  rw [mfderivWithin_of_isOpen (chartAt E p).open_target hy]
theorem epy (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y) :=
  (mdifferentiable_chart (I := 𝓡 n) p).symm.mfderiv_bijective hy
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Topology
open Set Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi (Qe ℝ (Fin n)) M]
  [Qo (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem qf7 (γ : ℝ → M) (D : Set ℝ)
    (hD : IsOpen D) (hI : Set.Icc (0 : ℝ) 1 ⊆ D)
    (hγ : Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ D) :
    ∃ (f : E × ℝ → M) (U : Set (E × ℝ)) (V : Set E),
      IsOpen U ∧ IsOpen V ∧ (chartAt E (γ 1)) (γ 1) ∈ V ∧
      V ⊆ (chartAt E (γ 1)).target ∧ V ×ˢ Set.Icc (0 : ℝ) 1 ⊆ U ∧
      Ql (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U ∧
      (∀ y, f (y, 0) = γ 0) ∧
      (∀ y, f (y, 1) = (chartAt E (γ 1)).symm y) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, f ((chartAt E (γ 1)) (γ 1), r) = γ r := by
  classical
  let e := chartAt E (γ 1)
  let y0 : E := e (γ 1)
  let D0 := D ∩ γ ⁻¹' e.source
  have hD0 : IsOpen D0 := hγ.continuousOn.isOpen_inter_preimage hD e.open_source
  have h1 : (1 : ℝ) ∈ D0 := ⟨hI ⟨zero_le_one, le_rfl⟩, mem_chart_source E (γ 1)⟩
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD0.mem_nhds h1)
  obtain ⟨a, hla, ha1⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) hlu.1)
  have ha0 : 0 < a := (le_max_left 0 l).trans_lt hla
  have jF9 : l < a := (le_max_right 0 l).trans_lt hla
  have htail : Set.Icc a 1 ⊆ D0 := by
    intro r hr
    exact hsub ⟨jF9.trans_le hr.1, hr.2.trans_lt hlu.2⟩
  have hdisjoint : Disjoint (Set.Iic a) ({1} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro r hr hr1
    have hr' : r = 1 := Set.mem_singleton_iff.mp hr1
    exact (not_le_of_gt ha1) (hr' ▸ hr)
  obtain ⟨χ, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, ℝ))
      isClosed_Iic isClosed_singleton hdisjoint (n := ⊤)
  have bsI (r : ℝ) (hr : r ≤ a) : χ r = 0 := by
    have h : ∀ᶠ t in 𝓝 r, χ t = 0 :=
      (nhds_le_nhdsSet (show r ∈ Set.Iic a from hr)) hzero
    exact h.self_of_nhds
  have awy : χ (1 : ℝ) = 1 := by
    have h : ∀ᶠ t in 𝓝 (1 : ℝ), χ t = 1 :=
      (nhds_le_nhdsSet (show (1 : ℝ) ∈ ({1} : Set ℝ) from Set.mem_singleton 1)) hone
    exact h.self_of_nhds
  let k : E × ℝ → E := fun z ↦ e (γ z.2) + χ z.2 • (z.1 - y0)
  let f : E × ℝ → M := fun z ↦ if a < z.2 then e.symm (k z) else γ z.2
  let W0 : Set (E × ℝ) := Prod.snd ⁻¹' D0
  let W : Set (E × ℝ) := W0 ∩ k ⁻¹' e.target
  let L : Set (E × ℝ) := Set.univ ×ˢ (D ∩ Set.Iio a)
  let U := L ∪ W
  have hW0 : IsOpen W0 := hD0.preimage continuous_snd
  have hbase : Ql (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ (fun z ↦ γ z.2) W0 :=
    hγ.comp contDiff_snd.contMDiff.contMDiffOn (fun z hz ↦ hz.1)
  have jU : Qd ℝ ∞ (fun z : E × ℝ ↦ e (γ z.2)) W0 :=
    (contMDiffOn_chart.comp hbase (fun z hz ↦ hz.2)).contDiffOn
  have hχ : Qk ℝ ∞ (fun z : E × ℝ ↦ χ z.2) :=
    χ.contMDiff.contDiff.comp contDiff_snd
  have hk : Qd ℝ ∞ k W0 :=
    jU.add (hχ.smul (contDiff_fst.sub contDiff_const)).contDiffOn
  have hW : IsOpen W := hk.continuousOn.isOpen_inter_preimage hW0 e.open_target
  have hL : IsOpen L := isOpen_univ.prod (hD.inter isOpen_Iio)
  have hfL : Ql (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f L := by
    apply (hγ.comp contDiff_snd.contMDiff.contMDiffOn (fun z hz ↦ hz.2.1)).congr
    intro z hz
    have b93 : z.2 < a := hz.2.2
    simp only [f, if_neg (not_lt.mpr b93.le), Function.comp_apply]
  have hfW : Ql (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f W := by
    have hcomp := (contMDiffOn_chart_symm (I := 𝓡 n) (x := γ 1)).comp
      (hk.mono Set.inter_subset_left).contMDiffOn (fun z hz ↦ hz.2)
    apply hcomp.congr
    intro z hz
    change f z = e.symm (k z)
    by_cases hr : a < z.2
    · simp only [f, if_pos hr]
    · simp only [f, if_neg hr, k, bsI z.2 (le_of_not_gt hr), zero_smul, add_zero]
      exact (e.left_inv hz.1.2).symm
  have hU : IsOpen U := hL.union hW
  have hf : Ql (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U :=
    hfL.union_of_isOpen hfW hL hW
  have ahG : ∀ r ∈ Set.Icc (0 : ℝ) 1, (y0, r) ∈ U := by
    intro r hr
    by_cases hra : r < a
    · exact Or.inl ⟨Set.mem_univ _, hI hr, hra⟩
    · apply Or.inr
      have hr0 := htail ⟨le_of_not_gt hra, hr.2⟩
      refine ⟨hr0, ?_⟩
      change k (y0, r) ∈ e.target
      simpa only [k, sub_self, smul_zero, add_zero] using e.map_source hr0.2
  have iJ : ∀ᶠ y : E in 𝓝 y0, ∀ r ∈ Set.Icc (0 : ℝ) 1, (y, r) ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    exact hU.mem_nhds (ahG r hr)
  obtain ⟨V0, asj, hVopen, hyV⟩ := mem_nhds_iff.mp iJ
  let V := V0 ∩ e.target
  have fTI : y0 ∈ e.target := e.map_source (mem_chart_source E (γ 1))
  refine ⟨f, U, V, hU, hVopen.inter e.open_target, ⟨hyV, fTI⟩,
    Set.inter_subset_right, ?_, hf, ?_, ?_, ?_⟩
  · intro z hz
    exact asj hz.1.1 z.2 hz.2
  · intro y
    simp only [f, if_neg (not_lt.mpr ha0.le)]
  · intro y
    change f (y, 1) = e.symm y
    simp only [f, if_pos ha1, k, awy, one_smul, y0, add_sub_cancel]
  · intro r hr
    change f (y0, r) = γ r
    by_cases hra : a < r
    · simp only [f, if_pos hra, k, sub_self, smul_zero, add_zero]
      exact e.left_inv (htail ⟨hra.le, hr.2⟩).2
    · simp only [f, if_neg hra]
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PoincareMT.aaE.Variation.Geometry
variable {E : Type*} [Qa E] [Qf ℝ E]
local instance afsa : Qa (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsb : Qf ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afsc : Qa (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsd : Qf ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afse : Qa (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsf : Qf ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance afsg : Qa (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsh : Qf ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
def aue (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ f p (1, 0)
def apJ (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E := fderiv ℝ f p (0, 1)
theorem b48 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (f : ℝ × ℝ → E) (hf : Qd ℝ ∞ f Ω) :
    Qd ℝ ∞ (aue f) Ω :=
  (hf.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const
theorem b5a {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (f : ℝ × ℝ → E) (hf : Qd ℝ ∞ f Ω) :
    Qd ℝ ∞ (apJ f) Ω :=
  (hf.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const
theorem iDR (f : ℝ × ℝ → E) {p : ℝ × ℝ}
    (hf : Qr ℝ ∞ f p) :
    apJ (aue f) p =
      aue (apJ f) p := by
  have hD := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hS := (hD.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)).fderiv
  have hU := (hD.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)).fderiv
  change fderiv ℝ (aue f) p = _ at hS
  change fderiv ℝ (apJ f) p = _ at hU
  change fderiv ℝ (aue f) p (0, 1) =
    fderiv ℝ (apJ f) p (1, 0)
  rw [hS, hU]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply]
  have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  exact (hf.isSymmSndFDerivAt htwo) (0, 1) (1, 0)
def bcu (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  aue W p + Γ (p.1, q p) (aue q p) (W p)
def a71 (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  apJ W p + Γ (p.1, q p) (apJ q p) (W p)
theorem miv (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q : ℝ × ℝ → E) {p : ℝ × ℝ} (hq : Qr ℝ ∞ q p)
    (hΓ : ∀ v w : E, Γ (p.1, q p) v w = Γ (p.1, q p) w v) :
    a71 Γ q (aue q) p =
      bcu Γ q (apJ q) p := by
  unfold a71 bcu
  rw [iDR q hq, hΓ]
set_option maxHeartbeats 1200000 in
theorem mhc (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) {p : ℝ × ℝ}
    (hq : Qr ℝ ∞ q p) (hW : Qr ℝ ∞ W p)
    (hΓ : Qv ℝ Γ (p.1, q p)) :
    a71 Γ q (bcu Γ q W) p -
        bcu Γ q (a71 Γ q W) p =
      fderiv ℝ Γ (p.1, q p) (0, apJ q p) (aue q p) (W p) -
      fderiv ℝ Γ (p.1, q p) (0, aue q p) (apJ q p) (W p) +
      Γ (p.1, q p) (apJ q p)
        (Γ (p.1, q p) (aue q p) (W p)) -
      Γ (p.1, q p) (aue q p)
        (Γ (p.1, q p) (apJ q p) (W p)) -
      fderiv ℝ Γ (p.1, q p) (1, 0) (apJ q p) (W p) := by
  have hdq := (hq.differentiableAt (by simp)).hasFDerivAt
  have hdW := (hW.differentiableAt (by simp)).hasFDerivAt
  have qgU := ((hq.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have qgV := ((hW.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hA := qgU.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)
  have hY := qgU.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
  have hSW := qgV.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)
  have hUW := qgV.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
  have hk : Ja (fun z : ℝ × ℝ ↦ (z.1, q z))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ q p)) p :=
    hasFDerivAt_fst.prodMk hdq
  have hL : Ja (fun z : ℝ × ℝ ↦ Γ (z.1, q z))
      ((fderiv ℝ Γ (p.1, q p)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ q p))) p :=
    hΓ.hasFDerivAt.comp (f := fun z : ℝ × ℝ ↦ (z.1, q z)) p hk
  have hS := (hSW.add ((hL.clm_apply hA).clm_apply hdW)).fderiv
  have hU := (hUW.add ((hL.clm_apply hY).clm_apply hdW)).fderiv
  change fderiv ℝ (bcu Γ q W) p = _ at hS
  change fderiv ℝ (a71 Γ q W) p = _ at hU
  have afsi := iDR q hq
  have afsj := iDR W hW
  have heq : ((1 : ℝ), aue q p) =
      (1, (0 : E)) + (0, aue q p) := by simp
  change fderiv ℝ (bcu Γ q W) p (0, 1) +
      Γ (p.1, q p) (apJ q p) (bcu Γ q W p) -
    (fderiv ℝ (a71 Γ q W) p (1, 0) +
      Γ (p.1, q p) (aue q p) (a71 Γ q W p)) = _
  rw [hS, hU]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.prod_apply,
    map_zero, zero_add, add_zero]
  change fderiv ℝ (fderiv ℝ W) p (0, 1) (1, 0) +
      (Γ (p.1, q p) (aue q p) (apJ W p) +
        (Γ (p.1, q p) (fderiv ℝ (fderiv ℝ q) p (0, 1) (1, 0)) +
          fderiv ℝ Γ (p.1, q p) (0, apJ q p) (aue q p)) (W p)) +
      Γ (p.1, q p) (apJ q p) (bcu Γ q W p) -
    (fderiv ℝ (fderiv ℝ W) p (1, 0) (0, 1) +
      (Γ (p.1, q p) (apJ q p) (aue W p) +
        (Γ (p.1, q p) (fderiv ℝ (fderiv ℝ q) p (1, 0) (0, 1)) +
          fderiv ℝ Γ (p.1, q p) (1, aue q p) (apJ q p)) (W p)) +
      Γ (p.1, q p) (aue q p) (a71 Γ q W p)) = _
  have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  rw [(hW.isSymmSndFDerivAt htwo) (0, 1) (1, 0),
    (hq.isSymmSndFDerivAt htwo) (0, 1) (1, 0), heq]
  simp only [bcu, a71, map_add, add_apply]
  abel
theorem qbY
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E)
    (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    {q A B : ℝ → E} {u : ℝ} {y a b : E}
    (hG : Ja G DG (q u)) (hq : Qc q y u)
    (hA : Qc A a u) (hB : Qc B b u)
    (lV : DG y (A u) (B u) =
      G (q u) (Γ y (A u)) (B u) + G (q u) (A u) (Γ y (B u))) :
    Qc (fun r ↦ G (q r) (A r) (B r))
      (G (q u) (a + Γ y (A u)) (B u) + G (q u) (A u) (b + Γ y (B u))) u := by
  have h := ((hG.comp_hasDerivAt u hq).clm_apply hA).clm_apply hB
  convert h using 1 <;> try rfl
  simp only [map_add, add_apply, Function.comp_def]
  linarith
theorem miw
    (G : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E)
    (H DG : E →L[ℝ] E →L[ℝ] ℝ)
    {Y Z : ℝ → E} {s : ℝ} {a y z : E}
    (hG : Qc G DG s) (hY : Qc Y y s) (hZ : Qc Z z s)
    (lV : DG (Y s) (Z s) =
      G s (Γ a (Y s)) (Z s) + G s (Y s) (Γ a (Z s)) + H (Y s) (Z s)) :
    Qc (fun r ↦ G r (Y r) (Z r))
      (G s (y + Γ a (Y s)) (Z s) + G s (Y s) (z + Γ a (Z s)) + H (Y s) (Z s)) s := by
  have h := (hG.clm_apply hY).clm_apply hZ
  convert h using 1 <;> try rfl
  simp only [map_add, add_apply]
  linarith
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace PoincareMT.aaE
theorem zbD {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht : Monotone t) (hab : t 0 < t (Fin.last m)) :
    ∃ j : Fin m, t j.castSucc = t 0 ∧ t 0 < t j.succ := by
  by_contra! h
  have heq : ∀ i : Fin (m + 1), t i = t 0 :=
    Fin.induction rfl (fun j hj => le_antisymm (h j hj) (ht (Fin.zero_le _)))
  exact hab.ne (heq (Fin.last m)).symm
theorem zbE {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht : Monotone t) (hab : t 0 < t (Fin.last m)) :
    ∃ j : Fin m, t j.succ = t (Fin.last m) ∧ t j.castSucc < t (Fin.last m) := by
  by_contra! h
  have heq : ∀ i : Fin (m + 1), t i = t (Fin.last m) :=
    Fin.reverseInduction rfl (fun j hj => le_antisymm (ht (Fin.le_last _)) (h j hj))
  exact hab.ne (heq 0)
theorem f0h {X ι : Type*}
    [Qz X] [LocallyCompactSpace X] (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    {A B s : ℝ} (hs : s ∈ Ioo A B) (γ : ℝ → X) (hγ : Qj γ) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (c : Fin m → ι) (K : Fin m → Set X)
      (j : Fin m), Monotone t ∧ t 0 = A ∧ t (Fin.last m) = B ∧
      (∀ i, Jb (K i) ∧
        γ '' Icc (t i.castSucc) (t i.succ) ⊆ interior (K i) ∧ K i ⊆ U (c i)) ∧
      A < t j.castSucc ∧ t j.castSucc < s ∧ s < t j.succ ∧ t j.succ < B := by
  classical
  let R : Set (ℝ × ℝ) := {z | z.1 ≤ z.2 ∧ ∃ i K, Jb K ∧
    γ '' Icc z.1 z.2 ⊆ interior K ∧ K ⊆ U i}
  have partition (a b : ℝ) (hab : a ≤ b) :
      ∃ p : RelSeries R, p.head = a ∧ p.last = b := by
    have hlim : Je (fun _ : ℕ ↦ γ) γ atTop (Icc a b) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall (fun _ _ _ ↦ by simpa only [dist_self] using hε)
    obtain ⟨m, t, c, K, _, ht, hta, htb, hK, _⟩ :=
      foY U hU hcover hab γ hγ (fun _ ↦ γ) hlim
    let p : RelSeries R := ⟨m, t, fun i ↦ ⟨ht (Fin.castSucc_le_succ i),
      c i, K i, hK i⟩⟩
    exact ⟨p, hta, htb⟩
  obtain ⟨i, hi⟩ := hcover (γ s)
  obtain ⟨K, hK, hγK, hKU⟩ := exists_compact_between isCompact_singleton (hU i)
    (singleton_subset_iff.mpr hi)
  have hS : Ioo A B ∩ γ ⁻¹' interior K ∈ 𝓝 s :=
    (isOpen_Ioo.inter (isOpen_interior.preimage hγ)).mem_nhds
      ⟨hs, hγK (mem_singleton _)⟩
  obtain ⟨a, b, _, iEE, f1B⟩ := exists_Icc_mem_subset_of_mem_nhds hS
  have hsab : s ∈ Ioo a b := by
    simpa only [interior_Icc] using (mem_interior_iff_mem_nhds.mpr iEE)
  have hab : a < b := hsab.1.trans hsab.2
  have hAa : A < a := (f1B ⟨le_rfl, hab.le⟩).1.1
  have hbB : b < B := (f1B ⟨hab.le, le_rfl⟩).1.2
  have miW : γ '' Icc a b ⊆ interior K := by
    rintro _ ⟨z, hz, rfl⟩
    exact (f1B hz).2
  obtain ⟨p, hpA, hpa⟩ := partition A a hAa.le
  obtain ⟨q, hqb, hqB⟩ := partition b B hbB.le
  have hstep : (p.last, b) ∈ R := by
    change p.last ≤ b ∧ ∃ c C, Jb C ∧
      γ '' Icc p.last b ⊆ interior C ∧ C ⊆ U c
    rw [hpa]
    exact ⟨hab.le, i, K, hK, miW, hKU⟩
  let p' := p.snoc b hstep
  have eN4 : p'.last = q.head := by
    rw [show p'.last = b from RelSeries.last_snoc p b hstep, hqb]
  let r := p'.smash q eN4
  let j : Fin r.length := (Fin.last p.length).castAdd q.length
  have hja : r j.castSucc = a := by
    rw [show r j.castSucc = p' (Fin.last p.length).castSucc from
      RelSeries.smash_castAdd eN4 (Fin.last p.length)]
    exact (RelSeries.snoc_castSucc p b hstep (Fin.last p.length)).trans hpa
  have hjb : r j.succ = b := by
    rw [show r j.succ = p' (Fin.last p.length).succ from
      RelSeries.smash_succ_castAdd eN4 (Fin.last p.length)]
    simpa [p', RelSeries.last] using (RelSeries.last_snoc p b hstep)
  choose c C hC using fun i : Fin r.length ↦ (r.step i).2
  refine ⟨r.length, r, c, C, j, ?_, ?_, ?_, hC, ?_⟩
  · exact Fin.monotone_iff_le_succ.mpr (fun i ↦ (r.step i).1)
  · change r.head = A
    simpa only [r, RelSeries.head_smash, p', RelSeries.head_snoc] using hpA
  · change r.last = B
    simpa only [r, RelSeries.last_smash] using hqB
  · simpa only [hja, hjb] using And.intro hAa (And.intro hsab.1 (And.intro hsab.2 hbB))
end PoincareMT.aaE
end
section
open Set
open scoped ContDiff
namespace PoincareMT.aaE.aun
variable {E : Type*} [Qa E] [Qf ℝ E] [FiniteDimensional ℝ E]
theorem fic {a b : ℝ} (hab : a < b)
    (f : ℝ → E) (hf : Qd ℝ ∞ f (Icc a b)) :
    ∃ g : ℝ → E, Qk ℝ ∞ g ∧ EqOn g f (Icc a b) := by
  obtain ⟨L, hL, hLa⟩ := mhY
    (fun k ↦ iteratedDerivWithin k f (Icc a b) a)
  obtain ⟨R, hR, hRb⟩ := mhY
    (fun k ↦ iteratedDerivWithin k f (Icc a b) b)
  apply qbm hab f
    (fun x ↦ L (x - a)) (fun x ↦ R (x - b)) hf
    (hL.comp (contDiff_id.sub contDiff_const)) (hR.comp (contDiff_id.sub contDiff_const))
  · intro k
    simpa only [iteratedDeriv_comp_sub_const, sub_self] using hLa k
  · intro k
    simpa only [iteratedDeriv_comp_sub_const, sub_self] using hRb k
end PoincareMT.aaE.aun
end
section
open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff
namespace PoincareMT.aaE.aun
variable {E : Type*} [Qa E]
section mji
variable [Qf ℝ E] [Qq E]
theorem j2f {a b : ℝ} (hab : a < b)
    (u₀ u₁ : E) (q : ℝ → E) (hq : Qk ℝ ∞ q) :
    ∃ f : ℝ → E, Qk ℝ ∞ f ∧ f a = u₀ ∧ f b = u₁ ∧
      ∀ s, Qc f
        (q s + (b - a)⁻¹ • (u₁ - u₀ - ∫ r in a..b, q r)) s := by
  let c : E := (b - a)⁻¹ • (u₁ - u₀ - ∫ r in a..b, q r)
  let d : ℝ → E := fun s => q s + c
  let f : ℝ → E := fun s => u₀ + ∫ r in a..s, d r
  have hd : Qk ℝ ∞ d := hq.add contDiff_const
  have b9S : ∀ s t : ℝ, Qm d volume s t := by
    intro s t
    exact (hd.continuous.intervalIntegrable s t)
  have hfderiv (s : ℝ) : Qc f (d s) s := by
    dsimp only [f]
    exact (intervalIntegral.integral_hasDerivAt_right (b9S a s)
      hd.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hd.continuous.continuousAt).const_add u₀
  have hf : Qk ℝ ∞ f := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hfderiv s).differentiableAt, ?_⟩
    rw [show deriv f = d by
      funext s
      exact (hfderiv s).deriv]
    exact hd
  have hfa : f a = u₀ := by
    simp only [f, intervalIntegral.integral_same, add_zero]
  have hfb : f b = u₁ := by
    dsimp only [f, d, c]
    rw [intervalIntegral.integral_add (hq.continuous.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const,
      smul_inv_smul₀ (ne_of_gt (sub_pos.mpr hab))]
    abel
  refine ⟨f, hf, hfa, hfb, ?_⟩
  intro s
  simpa only [d, c] using hfderiv s
end mji
variable [Qt ℝ E] [Qq E]
noncomputable abbrev aKq (E : Type*) [Qa E] (a b : ℝ) :=
  Lp E 2 (volume.restrict (Icc a b))
omit [Qt ℝ E] [Qq E] in
theorem zbz {a b : ℝ} (hab : a ≤ b) (v : aKq E a b) :
    Qm v volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact MemLp.integrable (by norm_num) (Lp.memLp v)
theorem qg5 {a b : ℝ} {u d : ℝ → E}
    (hu : Qh u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qc u (d t) t)
    (hLp : MemLp d 2 (volume.restrict (Icc a b))) {t : ℝ} (ht : t ∈ Icc a b) :
    u t = u a + ∫ s in a..t, (hLp.toLp d) s := by
  have hint : Qm d volume a t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    exact IntegrableOn.mono_set (MemLp.integrable (by norm_num) hLp)
      (Icc_subset_Icc_right ht.2)
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hu.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hd s ⟨hs.1, hs.2.trans_le ht.2⟩) hint
  have heq : (∫ s in a..t, (hLp.toLp d) s) = ∫ s in a..t, d s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) hLp.coeFn_toLp
  rw [heq, avp, add_comm, sub_add_cancel]
omit [Qq E] in
private theorem zbA {a b t : ℝ} (ht : t ∈ Icc a b)
    (v : aKq E a b) :
    (∫ s in Icc a t, v s ∂volume.restrict (Icc a b)) = ∫ s in a..t, v s := by
  rw [Measure.restrict_restrict_of_subset (Icc_subset_Icc_right ht.2),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
theorem zby {a b : ℝ}
    (u : ℕ → ℝ → E) (g : ℝ → E) (v : ℕ → aKq E a b) (w : aKq E a b)
    (anz : ∀ k t, t ∈ Icc a b → u k t = u k a + ∫ s in a..t, v k s)
    (hpoint : ∀ t ∈ Icc a b, Tendsto (fun k => u k t) atTop (𝓝 (g t)))
    (aaj : ∀ l : aKq E a b →L[ℝ] ℝ,
      Tendsto (fun k => l (v k)) atTop (𝓝 (l w))) {t : ℝ} (ht : t ∈ Icc a b) :
    g t = g a + ∫ s in a..t, w s := by
  apply ext_inner_left ℝ
  intro z
  let test : aKq E a b :=
    indicatorConstLp 2 (s := Icc a t) measurableSet_Icc (measure_ne_top _ _) z
  have af3 (q : aKq E a b) :
      inner ℝ test q = inner ℝ z (∫ s in a..t, q s) := by
    dsimp only [test]
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ]
    rw [zbA ht q]
  have hw := aaj (innerSL ℝ test)
  change Tendsto (fun k => inner ℝ test (v k)) atTop (𝓝 (inner ℝ test w)) at hw
  simp only [af3] at hw
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsum := (Filter.Tendsto.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := z)) (hpoint a ha)).add hw
  have hsum' : Tendsto (fun k => inner ℝ z (u k t)) atTop
      (𝓝 (inner ℝ z (g a + ∫ s in a..t, w s))) := by
    simpa only [inner_add_right, anz _ _ ht] using hsum
  exact tendsto_nhds_unique
    (Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds (hpoint t ht)) hsum'
theorem mb7 {a b : ℝ} (hab : a ≤ b)
    (u : ℝ → E) (w : aKq E a b)
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r) :
    ∀ᵐ s ∂volume.restrict (Icc a b), Qc u (w s) s := by
  have avp := (zbz hab w).ae_hasDerivAt_integral
  rw [uIcc_of_le hab] at avp
  have hmem : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae avp, hmem] with s hs hsI
  have hd := (hs (Ioo_subset_Icc_self hsI) a ⟨le_rfl, hab⟩).const_add (u a)
  apply hd.congr_of_eventuallyEq
  exact eventually_of_mem (Ioo_mem_nhds hsI.1 hsI.2)
    (fun r hr => anz r (Ioo_subset_Icc_self hr))
end PoincareMT.aaE.aun
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qf ℝ E]
theorem qe0 (f : ℝ × ℝ → E) (B : ℝ × E → E) (s : ℝ)
    (hf : Qr ℝ ∞ f (s, 0))
    (hB : Qv ℝ B (s, f (s, 0)))
    (azn : ∀ᶠ u in 𝓝 (0 : ℝ),
      Qc (fun r ↦ f (r, u)) (B (s, f (s, u))) s) :
    Qc (fun r ↦ deriv (fun u ↦ f (r, u)) 0)
      (fderiv ℝ B (s, f (s, 0)) (0, deriv (fun u ↦ f (s, u)) 0)) s := by
  let Y : ℝ → E := fun r ↦ deriv (fun u ↦ f (r, u)) 0
  let w := fderiv ℝ B (s, f (s, 0)) (0, Y s)
  have hu : Qc (fun u ↦ f (s, u)) (Y s) 0 :=
    (d4W f s 0 (hf.differentiableAt (by simp))).differentiableAt.hasDerivAt
  have hk : Qc (fun u ↦ B (s, f (s, u))) w 0 :=
    hB.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 s).prodMk hu)
  have adx : Qr ℝ ∞ (fun z : ℝ × ℝ ↦ (s + z.1, z.2)) (0, 0) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd |>.contDiffAt
  have hF : Qr ℝ ∞ (fun z : ℝ × ℝ ↦ f (s + z.1, z.2)) (0, 0) := by
    have hf' : ContDiffAt ℝ ∞ f (s + 0, 0) := by simpa only [add_zero] using hf
    exact hf'.comp (0, 0) adx
  have nQ : ∀ᶠ u in 𝓝 (0 : ℝ),
      Qc (fun r ↦ f (s + r, u)) (B (s, f (s, u))) 0 := by
    filter_upwards [azn] with u hu
    simpa only [Function.comp_def, id_eq, one_smul] using hu.scomp_of_eq 0
      ((hasDerivAt_id 0).const_add s) (add_zero s).symm
  have hY : Qc (fun r ↦ Y (s + r)) w 0 :=
    mkp (fun z : ℝ × ℝ ↦ f (s + z.1, z.2))
      hF (fun u ↦ B (s, f (s, u))) w hk nQ
  have wL := hY.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
  have hcancel (r : ℝ) : s + (r - s) = r := by ring
  simpa only [Function.comp_def, id_eq, one_smul, hcancel, Y, w] using wL
end PoincareMT.xT
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (ljB)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (ebz)
end PoincareMT.M10
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (dbT)
end PoincareMT.M10
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety (dkP)
end PoincareMT.M13
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M11
export Poincare.l9.Realization (gxt)
end PoincareMT.Proofs.M11
end
