/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.QuadraticDiscriminant
import PoincareCore.Part151
import PoincareCore.Part153
import PoincareCore.Part152
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ContMDiff
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => ContMDiffAt
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => TangentBundle
local notation:max "Qp" => DifferentiableAt
local notation:max "Qq" => IsCompact
local notation:max "Qr" => IsMIntegralCurveOn
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => Continuous
local notation:max "Qu" => HasDerivWithinAt
local notation:max "Qv" => PreconnectedSpace
local notation:max "Qw" => ContDiffAt
local notation:max "Qx" => OrthonormalBasis
local notation:max "Qy" => MDifferentiableAt
local notation:max "Qz" => ContinuousAt
local notation:max "Ja" => IsContinuousRiemannianBundle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.Proofs.M59
variable {E H X F K M : Type*}
  [Qk E] [Qs ℝ E] [FiniteDimensional ℝ E]
  [Qb H] (I : ModelWithCorners ℝ E H)
  [Qb X] [Qd H X] [Qe I ∞ X]
  [T2Space X] [NormalSpace X] [SigmaCompactSpace X]
  [Qk F] [Qs ℝ F] [Qb K]
  (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  [MetricSpace M] [Qd K M] [Qe J ∞ M]
omit [Qe I ∞ X] [NormalSpace X] [SigmaCompactSpace X]
  [J.Boundaryless] [Qe J ∞ M] in
theorem aePm
    (L : List ((Σ x : X, SmoothBumpFunction I x) × M)) (f : X → M) (hf : Qt f)
    (hL : ∀ a ∈ L, ∀ x ∈ tsupport a.1.2, f x ∈ (extChartAt J a.2).source) :
    ∃ delta > 0, ∀ g : X → M, (∀ x, dist (g x) (f x) < delta) →
      ∀ a ∈ L, ∀ x ∈ tsupport a.1.2, g x ∈ (extChartAt J a.2).source := by
  induction L with
  | nil => exact ⟨1, zero_lt_one, fun _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    obtain ⟨d, hd, hrest⟩ := ih (fun c hc => hL c (List.mem_cons_of_mem _ hc))
    have hcompact := a.1.2.hasCompactSupport.image hf
    have hsubset : f '' tsupport a.1.2 ⊆ (extChartAt J a.2).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact hL a (List.mem_cons_self) x hx
    obtain ⟨e, he, iJ⟩ := hcompact.exists_thickening_subset_open
      (isOpen_extChartAt_source a.2) hsubset
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro g hg c hc x hx
    rcases List.mem_cons.mp hc with rfl | hc
    · exact iJ (Metric.mem_thickening_iff.mpr
        ⟨f x, ⟨x, hx, rfl⟩, (hg x).trans_le (min_le_right _ _)⟩)
    · exact hrest g (fun x => (hg x).trans_le (min_le_left _ _)) c hc x hx
theorem aePn
    (L : List ((Σ x : X, SmoothBumpFunction I x) × M))
    (f : X → M) (hf : Qt f)
    (hL : ∀ a ∈ L, ∀ x ∈ tsupport a.1.2, f x ∈ (extChartAt J a.2).source)
    (p : M) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ g : X → M, Qt g ∧ (∀ x, dist (g x) (f x) < epsilon) ∧
      (∀ x, f x = p → g x = p) ∧
      (∀ x, Ql I J ∞ f x → Ql I J ∞ g x) ∧
      ∀ a ∈ L, ∀ x, (a.1.2 : X → ℝ) =ᶠ[𝓝 x] 1 → Ql I J ∞ g x := by
  induction L generalizing f epsilon with
  | nil =>
    exact ⟨f, hf, fun x => by simpa only [dist_self] using he,
      fun _ h => h, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    obtain ⟨delta, hd, a2B⟩ := aePm I J L f hf
      (fun c hc => hL c (List.mem_cons_of_mem _ hc))
    obtain ⟨g, hg, hgf, hgp, hgs, hga⟩ := aeOW I J a.2 a.1.2
      a.1.2.contMDiff a.1.2.hasCompactSupport (fun _ => a.1.2.mem_Icc) f hf
      (hL a List.mem_cons_self) p (lt_min (half_pos he) hd)
    have hgL : ∀ c ∈ L, ∀ x ∈ tsupport c.1.2, g x ∈ (extChartAt J c.2).source :=
      a2B g (fun x => (hgf x).trans_le (min_le_right _ _))
    obtain ⟨k, hk, hkg, hkp, hks, hkL⟩ := ih g hg hgL (half_pos he)
    refine ⟨k, hk, ?_, fun x hx => hkp x (hgp x hx),
      fun x hx => hks x (hgs x hx), ?_⟩
    · intro x
      have hsum := add_lt_add (hkg x) ((hgf x).trans_le (min_le_left _ _))
      have hdist := (dist_triangle (k x) (g x) (f x)).trans_lt hsum
      simpa only [add_halves] using hdist
    · intro c hc x hx
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hks x (hga x hx)
      · exact hkL c hc x hx
theorem aeNK
    (f : X → M) (hf : Qt f) {S : Set X} (hS : Qq S)
    (p : M) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ g : X → M, Qt g ∧ (∀ x, dist (g x) (f x) < epsilon) ∧
      (∀ x, f x = p → g x = p) ∧ ∀ x ∈ S, Ql I J ∞ g x := by
  classical
  have hb : ∀ x : X, ∃ b : SmoothBumpFunction I x,
      ∀ y ∈ tsupport b, f y ∈ (extChartAt J (f x)).source := by
    intro x
    have hsource : f ⁻¹' (extChartAt J (f x)).source ∈ 𝓝 x :=
      hf.continuousAt ((isOpen_extChartAt_source (f x)).mem_nhds (mem_extChartAt_source (f x)))
    obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hsource
    exact ⟨b, hb⟩
  choose b hb using hb
  let U : X → Set X := fun x => interior {y | b x y = 1}
  have hcover : S ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (b x).eventuallyEq_one⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U (fun _ => isOpen_interior) hcover
  let L : List ((Σ x : X, SmoothBumpFunction I x) × M) :=
    s.toList.map (fun x => (⟨x, b x⟩, f x))
  have hL : ∀ a ∈ L, ∀ x ∈ tsupport a.1.2, f x ∈ (extChartAt J a.2).source := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact hb x
  obtain ⟨g, hg, zL, hfix, _, hsmooth⟩ := aePn I J L f hf hL p he
  refine ⟨g, hg, zL, hfix, ?_⟩
  intro x hx
  obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp (hs hx)
  exact hsmooth (⟨c, b c⟩, f c)
    (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩) x
    (mem_interior_iff_mem_nhds.mp hcx)
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.Proofs.M02
export Poincare.Topology (d2a aTK g2W gbc frJ edG eyu fAw g2V d7O e7a e67 fwJ gjE g4C gfL g4D fzy eyw g2X gbb g2Y faB g20 cFz eWu aJm a3o f4o c33 eZj bQB b34 g2P bzB fAs cFA g2O eyv beL g2K fgc bX4 edF fAt f0t g2R fpd aPl e70 aCU b7J zY aju g4E akY g4F eGw fBJ bRE ayQ ggY cjH f4h bjZ dLJ eGv gjF g4G aCF fBK c6Q cEg g4H eE7 ekC g4I jcK dgs dH5 ftq bjL g4J fBL cNk e6M bwN egw gjG dLK e71 d2b g4K cNL gjH fBM cdV g4L fBN dwG g4M g4N gjI gjJ gjK dLL g4O g4P b39 gjL eGx djg cqA bKC e72 djh bKD e73 dji eme bbD fBO gjM bRv cqf bRw eGy fBP g4Q cdW e74 cdX cxw ahz a2o aqg bjA fBQ g4R agk eWv aAK bnO c6t ekT anC bN2 ako dLM ekU bYM a8l e6L awu ahU g4S cNN gjN fBR cdY gjO djj g4T fBS g4U bZo g4V c6R gjP cxO d2c bpK b4a gjQ gjR gjS g4W dLN aiG ahH bVv dwH fpc fzz g4X cdZ g4Y eGz g4Z aP0 dwI bBa b8H gjT g40 gjU edE a9o gjV g41 d2d g42 gjW g43 eGA cjU g44 g45 cFP cJA fzA cd0 ghO g2U a2q e66 gO7 eya fAu ghU dwJ gjX g46 g47 fAv bRy ghM g48 g2Q g2S fos ghP g2Z b8J)
end PoincareMT.Proofs.M02
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (d2a aTK g2W gbc frJ edG eyu fAw g2V d7O e7a e67 fwJ gjE g4C gfL g4D fzy eyw g2X gbb g2Y faB g20 cFz eWu aJm a3o f4o c33 eZj bQB b34 g2P bzB fAs cFA g2O eyv beL g2K fgc bX4 edF fAt f0t g2R fpd aPl e70 aCU b7J zY aju g4E akY g4F eGw fBJ bRE ayQ ggY cjH f4h bjZ dLJ eGv gjF g4G aCF fBK c6Q cEg g4H eE7 ekC g4I jcK dgs dH5 ftq bjL g4J fBL cNk e6M bwN egw gjG dLK e71 d2b g4K cNL gjH fBM cdV g4L fBN dwG g4M g4N gjI gjJ gjK dLL g4O g4P b39 gjL eGx djg cqA bKC e72 djh bKD e73 dji eme bbD fBO gjM bRv cqf bRw eGy fBP g4Q cdW e74 cdX cxw ahz a2o aqg bjA fBQ g4R agk eWv aAK bnO c6t ekT anC bN2 ako dLM ekU bYM a8l e6L awu ahU g4S cNN gjN fBR cdY gjO djj g4T fBS g4U bZo g4V c6R gjP cxO d2c bpK b4a gjQ gjR gjS g4W dLN aiG ahH bVv dwH fpc fzz g4X cdZ g4Y eGz g4Z aP0 dwI bBa b8H gjT g40 gjU edE a9o gjV g41 d2d g42 gjW g43 eGA cjU g44 g45 cFP cJA fzA cd0 ghO g2U a2q e66 gO7 eya fAu ghU dwJ gjX g46 g47 fAv bRy ghM g48 g2Q g2S fos ghP g2Z b8J)
end PoincareMT.Proofs.M02.Topology
namespace PoincareMT.M02
export Poincare.Topology (d2a aTK g2W gbc frJ edG eyu fAw g2V d7O e7a e67 fwJ gjE g4C gfL g4D fzy eyw g2X gbb g2Y faB g20 cFz eWu aJm a3o f4o c33 eZj bQB b34 g2P bzB fAs cFA g2O eyv beL g2K fgc bX4 edF fAt f0t g2R fpd aPl e70 aCU b7J zY aju g4E akY g4F eGw fBJ bRE ayQ ggY cjH f4h bjZ dLJ eGv gjF g4G aCF fBK c6Q cEg g4H eE7 ekC g4I jcK dgs dH5 ftq bjL g4J fBL cNk e6M bwN egw gjG dLK e71 d2b g4K cNL gjH fBM cdV g4L fBN dwG g4M g4N gjI gjJ gjK dLL g4O g4P b39 gjL eGx djg cqA bKC e72 djh bKD e73 dji eme bbD fBO gjM bRv cqf bRw eGy fBP g4Q cdW e74 cdX cxw ahz a2o aqg bjA fBQ g4R agk eWv aAK bnO c6t ekT anC bN2 ako dLM ekU bYM a8l e6L awu ahU g4S cNN gjN fBR cdY gjO djj g4T fBS g4U bZo g4V c6R gjP cxO d2c bpK b4a gjQ gjR gjS g4W dLN aiG ahH bVv dwH fpc fzz g4X cdZ g4Y eGz g4Z aP0 dwI bBa b8H gjT g40 gjU edE a9o gjV g41 d2d g42 gjW g43 eGA cjU g44 g45 cFP cJA fzA cd0 ghO g2U a2q e66 gO7 eya fAu ghU dwJ gjX g46 g47 fAv bRy ghM g48 g2Q g2S fos ghP g2Z b8J)
end PoincareMT.M02
namespace PoincareMT.M02.Topology
export Poincare.Topology (d2a aTK g2W gbc frJ edG eyu fAw g2V d7O e7a e67 fwJ gjE g4C gfL g4D fzy eyw g2X gbb g2Y faB g20 cFz eWu aJm a3o f4o c33 eZj bQB b34 g2P bzB fAs cFA g2O eyv beL g2K fgc bX4 edF fAt f0t g2R fpd aPl e70 aCU b7J zY aju g4E akY g4F eGw fBJ bRE ayQ ggY cjH f4h bjZ dLJ eGv gjF g4G aCF fBK c6Q cEg g4H eE7 ekC g4I jcK dgs dH5 ftq bjL g4J fBL cNk e6M bwN egw gjG dLK e71 d2b g4K cNL gjH fBM cdV g4L fBN dwG g4M g4N gjI gjJ gjK dLL g4O g4P b39 gjL eGx djg cqA bKC e72 djh bKD e73 dji eme bbD fBO gjM bRv cqf bRw eGy fBP g4Q cdW e74 cdX cxw ahz a2o aqg bjA fBQ g4R agk eWv aAK bnO c6t ekT anC bN2 ako dLM ekU bYM a8l e6L awu ahU g4S cNN gjN fBR cdY gjO djj g4T fBS g4U bZo g4V c6R gjP cxO d2c bpK b4a gjQ gjR gjS g4W dLN aiG ahH bVv dwH fpc fzz g4X cdZ g4Y eGz g4Z aP0 dwI bBa b8H gjT g40 gjU edE a9o gjV g41 d2d g42 gjW g43 eGA cjU g44 g45 cFP cJA fzA cd0 ghO g2U a2q e66 gO7 eya fAu ghU dwJ gjX g46 g47 fAv bRy ghM g48 g2Q g2S fos ghP g2Z b8J)
end PoincareMT.M02.Topology
namespace M02.Topology
export Poincare.Topology (d2a aTK g2W gbc frJ edG eyu fAw g2V d7O e7a e67 fwJ gjE g4C gfL g4D fzy eyw g2X gbb g2Y faB g20 cFz eWu aJm a3o f4o c33 eZj bQB b34 g2P bzB fAs cFA g2O eyv beL g2K fgc bX4 edF fAt f0t g2R fpd aPl e70 aCU b7J zY aju g4E akY g4F eGw fBJ bRE ayQ ggY cjH f4h bjZ dLJ eGv gjF g4G aCF fBK c6Q cEg g4H eE7 ekC g4I jcK dgs dH5 ftq bjL g4J fBL cNk e6M bwN egw gjG dLK e71 d2b g4K cNL gjH fBM cdV g4L fBN dwG g4M g4N gjI gjJ gjK dLL g4O g4P b39 gjL eGx djg cqA bKC e72 djh bKD e73 dji eme bbD fBO gjM bRv cqf bRw eGy fBP g4Q cdW e74 cdX cxw ahz a2o aqg bjA fBQ g4R agk eWv aAK bnO c6t ekT anC bN2 ako dLM ekU bYM a8l e6L awu ahU g4S cNN gjN fBR cdY gjO djj g4T fBS g4U bZo g4V c6R gjP cxO d2c bpK b4a gjQ gjR gjS g4W dLN aiG ahH bVv dwH fpc fzz g4X cdZ g4Y eGz g4Z aP0 dwI bBa b8H gjT g40 gjU edE a9o gjV g41 d2d g42 gjW g43 eGA cjU g44 g45 cFP cJA fzA cd0 ghO g2U a2q e66 gO7 eya fAu ghU dwJ gjX g46 g47 fAv bRy ghM g48 g2Q g2S fos ghP g2Z b8J)
end M02.Topology
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem aeME
    {gamma delta : yW (M := M)} (h : ∀ z, gamma z = delta z)
    (z : q9) : aSw gamma z = aSw delta z := by
  rw [← jcC gamma z, ← jcC delta z]
  apply TotalSpace.ext
  · exact (fBE gamma z).trans ((h z).trans (fBE delta z).symm)
  · apply heq_of_eq
    have hext : (gamma.extension ∘ Proofs.lT.aCW) =ᶠ[𝓝 z.val]
        (delta.extension ∘ Proofs.lT.aCW) := by
      filter_upwards [fEm.mem_nhds (g9q z)] with w hw
      have hw0 : w ≠ 0 := by
        intro hzero
        have hp := hw.1
        norm_num [hzero] at hp
      let w' : q9 :=
        ⟨Proofs.lT.aCW w, Proofs.lT.dj2 hw0⟩
      exact (gamma.boundary w').trans ((h w').trans (delta.boundary w').symm)
    exact congrArg (fun L : aW →L[ℝ] lQ => L (bdp z))
      (hext.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 3))
theorem sjH {X : Type v} [Qb X]
    {f g : X → yW (M := M)} (hg : Qt g)
    (ae5 : ∀ x z, f x z = g x z) : Qt f :=
  kEe hg ae5
    (fun x z => aeME (ae5 x) z)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
def kD9 : C(yW (M := M), yW (M := M)) :=
  ⟨dje, sjJ⟩
def kEi :
    (ContinuousMap.id (yW (M := M))).Homotopy kD9 := by
  classical
  exact {
    toFun := fun p => if p.1 = 0 then p.2 else dje p.2
    continuous_toFun := kEe continuous_snd
      (fun p z => by split_ifs <;> first | rfl | exact fBE p.2 z)
      (fun p z => by split_ifs <;> first | rfl | exact jcC p.2 z)
    map_zero_left := fun _ => if_pos rfl
    map_one_left := fun _ => if_neg one_ne_zero }
theorem aeMW (t : I) (x : M) :
    kEi (t, aky x) = aky x := by
  classical
  change (if t = 0 then aky x else dje (aky x)) = _
  split_ifs
  · rfl
  · exact kEa x
theorem aeMy (n : Nat) (x : M)
    (gamma : GenLoop (Fin n) (yW (M := M)) (aky x)) :
    GenLoop.Homotopic gamma
      (fNk kD9 (kEa x) gamma) := by
  refine ⟨{
    toHomotopy := kEi.compContinuousMap gamma.val
    prop' := fun t z hz => ?_ }⟩
  change kEi (t, gamma z) = gamma z
  rw [GenLoop.boundary gamma z hz, aeMW]
end PoincareMT
end
end
section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology Bundle SchwartzMap LineDeriv
universe u
namespace PoincareMT.byw
open aw8 aUD c1P
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M]
structure Data (g : RiemannianMetric n M) where
  ai1 : ℕ
  fields : Fin ai1 → akQ (n := n) (M := M)
  bXm : ∀ (x : M) (v : Qc (𝓡 n) x),
    (∑ i, g.inner x (fields i x) v • fields i x) = v
  charts : a6P (n := n) (M := M)
theorem v2x (g : RiemannianMetric n M) : Nonempty (Data g) := by
  obtain ⟨k, F, hF⟩ := fjv.adYA g
  obtain ⟨d⟩ := ad07 (n := n) (M := M)
  exact ⟨⟨k, F, hF, d⟩⟩
namespace Data
variable {g : RiemannianMetric n M} (d : Data g)
  [Qf M] [Qi M]
abbrev Value := bjm d.fields d.charts.measure
abbrev Form := bsf d.fields d.charts.measure
def inclusion : d.Form →L[ℝ] d.Value := b8z d.fields d.charts.measure
theorem inclusion_injective : Function.Injective d.inclusion :=
  ad1o d.fields (fun i : d.charts.centers => i.val) d.charts.weight
    d.charts.measure rfl
theorem ad2h : IsCompactOperator d.inclusion :=
  r9e d.fields g d.bXm d.charts
theorem ad2j : DenseRange d.inclusion :=
  ad2p d.fields d.charts.measure
private theorem ad2r : IsCompactOperator
    (fun x : bsf d.fields d.charts.measure =>
      (WithLp.ofLp (x : b8A d.fields d.charts.measure)).1) := by
  have h := r9e d.fields g d.bXm d.charts
  change IsCompactOperator (fun x : bsf d.fields d.charts.measure =>
    (WithLp.ofLp (x : b8A d.fields d.charts.measure)).1) at h
  exact h
def resolvent : d.Value →L[ℝ] d.Value :=
  operator (V := bsf d.fields d.charts.measure)
    (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure)
abbrev Index := a5g (V := bsf d.fields d.charts.measure)
  (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure)
def euM (v a : d.Value) : Prop :=
  fSb (V := bsf d.fields d.charts.measure)
    (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure) v a
theorem adYa (v a : d.Value) :
    d.euM v a ↔
      ∃ w : d.Form, d.inclusion w = v ∧
        ∀ z : d.Form, inner ℝ z w = inner ℝ (d.inclusion z) (v + a) := by
  simpa only [euM, inclusion] using
    r8N (V := bsf d.fields d.charts.measure)
      (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure) v a
variable [SecondCountableTopology M]
instance afF8 : TopologicalSpace.SeparableSpace d.Value := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology
      (Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) := inferInstance
  infer_instance
instance index_countable : Countable d.Index := by
  apply r8X (V := bsf d.fields d.charts.measure)
    (H := bjm d.fields d.charts.measure) (b8z d.fields d.charts.measure)
  change IsCompactOperator (fun x : bsf d.fields d.charts.measure =>
    (WithLp.ofLp (x : b8A d.fields d.charts.measure)).1)
  exact d.ad2r
end Data
section ad2s
variable [Qf M] [Qi M]
  {E V : Type*} [Qk E] [Qs ℝ E]
  [Qk V] [Qs ℝ V]
  (μ : Measure M) (A : C(M, E →L[ℝ] V))
theorem r9f {f : M → E} (hf : MemLp f 2 μ) :
    MemLp (fun x => A x (f x)) 2 μ := by
  have hcont : Qt (fun p : (E →L[ℝ] V) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hA : AEStronglyMeasurable A μ :=
    (A.continuous.stronglyMeasurable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact).aestronglyMeasurable
  apply hf.of_le_mul
    (hcont.comp_aestronglyMeasurable (hA.prodMk hf.aestronglyMeasurable))
  exact Eventually.of_forall (fun x =>
    ((A x).le_opNorm (f x)).trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg (f x))))
def g3q (f : Lp E 2 μ) : Lp V 2 μ :=
  (r9f μ A (Lp.memLp f)).toLp (fun x => A x (f x))
theorem gic (f : Lp E 2 μ) :
    g3q μ A f =ᵐ[μ] (fun x => A x (f x)) :=
  (r9f μ A (Lp.memLp f)).coeFn_toLp
theorem ad2t (f : Lp E 2 μ) :
    ‖g3q μ A f‖ ≤ ‖A‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [gic μ A f] with x hx
  rw [hx]
  exact ((A x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg (f x)))
def ad2u : Lp E 2 μ →ₗ[ℝ] Lp V 2 μ where
  toFun := g3q μ A
  map_add' f h := by
    apply Lp.ext
    filter_upwards [gic μ A (f + h),
      gic μ A f, gic μ A h,
      Lp.coeFn_add f h,
      Lp.coeFn_add (g3q μ A f) (g3q μ A h)]
      with x hsum hf hh hin hout
    simp only [hsum, hout, Pi.add_apply, hf, hh, hin, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [gic μ A (c • f),
      gic μ A f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (g3q μ A f)] with x hcf hf hin hout
    simp only [RingHom.id_apply, hcf, hout, Pi.smul_apply, hf, hin, map_smul]
def gie : Lp E 2 μ →L[ℝ] Lp V 2 μ :=
  (ad2u μ A).mkContinuous ‖A‖ (ad2t μ A)
theorem r9g (f : Lp E 2 μ) :
    gie μ A f =ᵐ[μ] (fun x => A x (f x)) :=
  gic μ A f
end ad2s
namespace Data
open cgR
variable {g : RiemannianMetric n M} (d : Data g)
  [Qf M] [Qi M]
abbrev agP := Fin d.ai1 × Fin d.ai1
def derivative : d.Form →L[ℝ] Lp (bZk (Fin d.ai1)) 2 d.charts.measure :=
  (WithLp.sndL 2 ℝ d.Value
    (Lp (bZk (Fin d.ai1)) 2 d.charts.measure)).comp
      (bsf d.fields d.charts.measure).subtypeL
@[simp] theorem afF9 (h : alv (n := n) (M := M)) :
    d.derivative (bkY d.fields d.charts.measure h) =
      b8y d.fields d.charts.measure h := rfl
def aTD (ab : d.agP) : d.Value →L[ℝ] Lp ℝ 2 d.charts.measure :=
  (bs1 d.charts.measure ab).comp (bjm d.fields d.charts.measure).subtypeL
def dC3 (i : Fin d.ai1) (ab : d.agP) :
    d.Form →L[ℝ] Lp ℝ 2 d.charts.measure :=
  (bs1 d.charts.measure (i, ab)).comp d.derivative
def g3r (ab : d.agP) :
    C(M, Coefficients (Fin d.ai1) →L[ℝ] ℝ) where
  toFun x := ∑ cd : d.agP,
    a3c d.fields d.charts (fun y => cus g d.fields y ab cd) x •
      EuclideanSpace.proj cd
  continuous_toFun := by
    apply continuous_finset_sum
    intro cd _
    exact ((ilz d.fields d.charts
      (fRG d.fields g ab cd)).continuous).smul continuous_const
def g3s (ab : d.agP) :
    C(M, bZk (Fin d.ai1) →L[ℝ] ℝ) where
  toFun x := (-2 : ℝ) • ∑ cd : d.agP, ∑ i : Fin d.ai1,
    ae1 (d.fields i) (fun y => cus g d.fields y ab cd) x •
      EuclideanSpace.proj (i, cd)
  continuous_toFun := by
    have hsum : Qt (fun x : M => ∑ cd : d.agP, ∑ i : Fin d.ai1,
        ae1 (d.fields i) (fun y => cus g d.fields y ab cd) x •
          (EuclideanSpace.proj (i, cd) : bZk (Fin d.ai1) →L[ℝ] ℝ)) := by
      apply continuous_finset_sum
      intro cd _
      apply continuous_finset_sum
      intro i _
      exact ((bPK (fRG d.fields g ab cd)
        (d.fields i)).continuous).smul continuous_const
    exact hsum.const_smul (-2 : ℝ)
theorem ad2v (ab : d.agP) (x : M)
    (q : Coefficients (Fin d.ai1)) (dq : bZk (Fin d.ai1)) :
    d.g3r ab x q + d.g3s ab x dq =
      d9O d.fields d.charts g x q dq ab := by
  simp only [g3r, g3s,
    ContinuousMap.coe_mk, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    d9O]
  have hval :
      (∑ cd : d.agP, a3c d.fields d.charts
        (fun y => cus g d.fields y ab cd) x * q cd) =
      ∑ cd : d.agP, q cd * a3c d.fields d.charts
        (fun y => cus g d.fields y ab cd) x :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hval]
  ring
def bvV (ab : d.agP) : d.Form →L[ℝ] Lp ℝ 2 d.charts.measure :=
  (gie d.charts.measure (d.g3r ab)).comp
      ((bjm d.fields d.charts.measure).subtypeL.comp d.inclusion) +
    (gie d.charts.measure (d.g3s ab)).comp d.derivative
theorem ad2w (ab : d.agP) (z : d.Form) :
    d.bvV ab z =ᵐ[d.charts.measure] (fun x =>
      d9O d.fields d.charts g x
        ((d.inclusion z : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) x)
        (d.derivative z x) ab) := by
  filter_upwards [r9g d.charts.measure (d.g3r ab)
      (d.inclusion z : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure),
    r9g d.charts.measure (d.g3s ab) (d.derivative z),
    Lp.coeFn_add
      (gie d.charts.measure (d.g3r ab)
        (d.inclusion z : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure))
      (gie d.charts.measure (d.g3s ab) (d.derivative z))]
    with x hval hderiv hadd
  change (gie d.charts.measure (d.g3r ab)
      (d.inclusion z : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) +
    gie d.charts.measure (d.g3s ab) (d.derivative z)) x = _
  rw [hadd, Pi.add_apply, hval, hderiv]
  exact d.ad2v ab x _ _
theorem gBM (ab : d.agP) (h : alv (n := n) (M := M)) :
    d.bvV ab (bkY d.fields d.charts.measure h) =ᵐ[d.charts.measure]
      (fun x => d9O d.fields d.charts g x
        (probes d.fields h x) (cSd d.fields h x) ab) := by
  filter_upwards [d.ad2w ab (bkY d.fields d.charts.measure h),
    dSS d.fields d.charts.measure h,
    fAK d.fields d.charts.measure h] with x hx hval hderiv
  rw [hx]
  change d9O d.fields d.charts g x
    (bjl d.fields d.charts.measure h x) (b8y d.fields d.charts.measure h x) ab = _
  rw [hval, hderiv]
def i9n (f : M → ℝ) (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Lp ℝ 2 d.charts.measure :=
  ContinuousMap.toLp 2 d.charts.measure ℝ ⟨f, hf.continuous⟩
theorem r7D (f : M → ℝ) (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    d.i9n f hf =ᵐ[d.charts.measure] f :=
  ContinuousMap.coeFn_toLp (p := (2 : ENNReal)) (𝕜 := ℝ) d.charts.measure ⟨f, hf.continuous⟩
theorem jJl (ab : d.agP) (v : d.Value) :
    d.aTD ab v =ᵐ[d.charts.measure] fun x =>
      (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) x ab :=
  d9M d.charts.measure ab _
theorem jJm (ab : d.agP)
    (h : alv (n := n) (M := M)) :
    d.aTD ab (a9c d.fields d.charts.measure h) =ᵐ[d.charts.measure]
      aps d.fields h ab := by
  filter_upwards [d.jJl ab (a9c d.fields d.charts.measure h),
    dSS d.fields d.charts.measure h] with x hx hh
  rw [hx]
  change bjl d.fields d.charts.measure h x ab = _
  rw [hh]
  rfl
def i9o (ab : d.agP) (η : M → ℝ)
    (hη : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) : alv (n := n) (M := M) :=
  fi0 g d.fields (fun x => η x • EuclideanSpace.basisFun d.agP ℝ ab)
    (fun cd => by
      change ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun x => η x * EuclideanSpace.basisFun d.agP ℝ ab cd)
      exact hη.mul contMDiff_const)
theorem ad2x (ab : d.agP) (η : M → ℝ)
    (hη : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (x : M) :
    probes d.fields (d.i9o ab η hη) x =
      cNw g d.fields x (η x • EuclideanSpace.basisFun d.agP ℝ ab) :=
  jI6 g d.fields _ _ x
theorem adXS (ab : d.agP) (η : M → ℝ)
    (hη : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (v : d.Value) :
    inner ℝ (a9c d.fields d.charts.measure (d.i9o ab η hη)) v =
      inner ℝ (d.i9n η hη) (d.aTD ab v) := by
  have r8 := il2 g d.fields d.bXm d.charts.measure
    (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure)
  rw [o7Y g d.fields d.bXm d.charts.measure v.property]
    at r8
  change inner ℝ (bjl d.fields d.charts.measure (d.i9o ab η hη))
    (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) = _
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [dSS d.fields d.charts.measure (d.i9o ab η hη),
    d.r7D η hη, d.jJl ab v, r8] with x af3 jh hval hp
  rw [af3, d.ad2x ab η hη x, nzp, ← hp,
    jh, hval, real_inner_smul_left, EuclideanSpace.basisFun_inner, Real.inner_apply]
theorem ad2y (i : Fin d.ai1) (ab : d.agP) (z : d.Form) :
    d.dC3 i ab z =ᵐ[d.charts.measure] fun x => d.derivative z x (i, ab) :=
  d9M d.charts.measure (i, ab) _
theorem adX0 (i : Fin d.ai1) (ab : d.agP)
    (h : alv (n := n) (M := M)) :
    d.dC3 i ab (bkY d.fields d.charts.measure h)
      =ᵐ[d.charts.measure] ae1 (d.fields i) (aps d.fields h ab) := by
  filter_upwards [d.ad2y i ab (bkY d.fields d.charts.measure h),
    fAK d.fields d.charts.measure h] with x hx hh
  rw [hx]
  change b8y d.fields d.charts.measure h x (i, ab) = _
  rw [hh]
  rfl
theorem adYb {u a : d.Value} {z : d.Form}
    (hz : d.inclusion z = u)
    (zF : ∀ w : d.Form, inner ℝ w z = inner ℝ (d.inclusion w) (u + a)) :
    ‖z‖ ≤ ‖u‖ + ‖a‖ := by
  have bZG := zF z
  rw [hz, real_inner_self_eq_norm_sq] at bZG
  have hb : ‖z‖ ^ 2 ≤ (‖u‖ + ‖a‖) ^ 2 := by
    calc
      _ = inner ℝ u (u + a) := bZG
      _ ≤ ‖u‖ * ‖u + a‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖u‖ + ‖a‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le u a) (norm_nonneg u)
      _ ≤ (‖u‖ + ‖a‖) ^ 2 := by
        nlinarith [norm_nonneg u, norm_nonneg a]
  exact (sq_le_sq₀ (norm_nonneg z) (add_nonneg (norm_nonneg u) (norm_nonneg a))).mp hb
section ad2z
open c1L nzv
  b99 caw LineDeriv
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
variable (L : aXl d.charts) (a : L.patches) (ab : d.agP)
def byx : alv (n := n) (M := M) →ₗ[ℝ] 𝓢(ModelE, ℝ) where
  toFun h :=
    (gh3 a.val.1.val (L.bI7 a)
      (L.bvT a) (L.gh8 a (aps d.fields h ab))).toSchwartzMap
        (gh7 a.val.1.val
          ((L.b1L a).mul (bC3 d.fields h ab))
          (L.bI7 a) (L.bvT a)
          (L.gh8 a (aps d.fields h ab)))
  map_add' h k := by
    ext z
    change bse a.val.1.val
        (fun x => L.weight a x * aps d.fields (h + k) ab x) z =
      bse a.val.1.val (fun x => L.weight a x * aps d.fields h ab x) z +
        bse a.val.1.val (fun x => L.weight a x * aps d.fields k ab x) z
    by_cases hz : z ∈ (chartAt ModelE a.val.1.val).target
    · simp only [cI1 _ _ hz]
      change L.weight a _ * (aps d.fields h ab _ + aps d.fields k ab _) = _
      exact mul_add _ _ _
    · simp only [elo _ _ hz, zero_add]
  map_smul' c h := by
    ext z
    change bse a.val.1.val
        (fun x => L.weight a x * aps d.fields (c • h) ab x) z =
      c * bse a.val.1.val (fun x => L.weight a x * aps d.fields h ab x) z
    by_cases hz : z ∈ (chartAt ModelE a.val.1.val).target
    · simp only [cI1 _ _ hz]
      change L.weight a _ * (c * aps d.fields h ab _) = _
      ring
    · simp only [elo _ _ hz, mul_zero]
@[simp] theorem lAy (h : alv (n := n) (M := M)) (x : ModelE) :
    d.byx L a ab h x =
      bse a.val.1.val (fun y => L.weight a y * aps d.fields h ab y) x := rfl
def i9F (j : Fin n) :
    alv (n := n) (M := M) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ModelE) :=
  (SchwartzMap.toLpCLM ℝ ℝ 2 volume).toLinearMap.comp
    ((lineDerivOpCLM ℝ 𝓢(ModelE, ℝ) (EuclideanSpace.single j (1 : ℝ))).toLinearMap.comp
      (d.byx L a ab))
theorem ad2A (j : Fin n) (h : alv (n := n) (M := M)) :
    ‖d.i9F L a ab j h‖ ^ 2 =
      ∫ x, (fderiv ℝ (d.byx L a ab h) x (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
  rw [eqZ]
  apply integral_congr_ae
  filter_upwards [(∂_{EuclideanSpace.single j (1 : ℝ)} (d.byx L a ab h)).coeFn_toLp
    2 volume] with x hx
  change ‖(∂_{EuclideanSpace.single j (1 : ℝ)} (d.byx L a ab h)).toLp 2 volume x‖ ^ 2 = _
  rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv, Real.norm_eq_abs, sq_abs]
theorem ad2B (j : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : alv (n := n) (M := M),
      ‖d.i9F L a ab j h‖ ≤
        C * ‖bkY d.fields d.charts.measure h‖ := by
  obtain ⟨C, hC, awQ⟩ := r72 g d.fields d.bXm
    a.val.1.val (L.b1L a)
    (fun x => by rw [abs_of_nonneg (L.weight_nonneg a x)]; exact L.i9t a x)
    (L.bI7 a) (L.bvT a)
    (L.eRG a) (L.aKS a).measurableSet
    (L.db3 a) (L.ilc a)
    (L.doQ a) (L.d9F a)
  refine ⟨C + 1, by linarith, ?_⟩
  intro h
  let hf := kAX d.fields d.charts.measure h ab.1 ab.2
  let hDf := fun i => nzj d.fields d.charts.measure h i ab.1 ab.2
  have jU : ‖d.i9F L a ab j h‖ ^ 2 ≤
      aIA (d.byx L a ab h) := by
    rw [d.ad2A]
    unfold aIA
    exact Finset.single_le_sum
      (f := fun i : Fin n => ∫ x : ModelE,
        (fderiv ℝ (d.byx L a ab h) x (EuclideanSpace.single i (1 : ℝ))) ^ 2)
      (a := j)
      (fun i _ => integral_nonneg (fun x => sq_nonneg
        (fderiv ℝ (d.byx L a ab h) x (EuclideanSpace.single i (1 : ℝ)))))
      (Finset.mem_univ j)
  have oR := awQ (aps d.fields h ab)
    (bC3 d.fields h ab) hf hDf
  have zQ := r9h d.fields d.charts.measure h ab.1 ab.2 hf hDf
  have hbound : ‖d.i9F L a ab j h‖ ^ 2 ≤
      C * ‖bkY d.fields d.charts.measure h‖ ^ 2 :=
    jU.trans (oR.trans (mul_le_mul_of_nonneg_left zQ hC))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
  have bpU : C ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
  have hsq := mul_le_mul_of_nonneg_right bpU
    (sq_nonneg ‖bkY d.fields d.charts.measure h‖)
  simpa only [mul_pow] using hbound.trans hsq
def bOG (j : Fin n) : d.Form →L[ℝ] Lp ℝ 2 (volume : Measure ModelE) :=
  (d.i9F L a ab j).extendOfNorm
    (bkY d.fields d.charts.measure)
theorem o6I (j : Fin n) (h : alv (n := n) (M := M)) :
    d.bOG L a ab j (bkY d.fields d.charts.measure h) =
      (∂_{EuclideanSpace.single j (1 : ℝ)} (d.byx L a ab h)).toLp 2 volume := by
  obtain ⟨C, _, hC⟩ := d.ad2B L a ab j
  exact LinearMap.extendOfNorm_eq (fRE d.fields d.charts.measure) ⟨C, hC⟩ h
def bOF : d.Form →L[ℝ] Lp ℝ 2 (volume : Measure ModelE) :=
  (L.aVO a).comp ((d.aTD ab).comp d.inclusion)
theorem jIh (h : alv (n := n) (M := M)) :
    d.bOF L a ab (bkY d.fields d.charts.measure h) =
      (d.byx L a ab h).toLp 2 volume := by
  let hf := kAX d.fields d.charts.measure h ab.1 ab.2
  have hcoeff : d.aTD ab (a9c d.fields d.charts.measure h) =
      hf.toLp (aps d.fields h ab) := by
    apply Lp.ext
    exact (d.jJm ab h).trans hf.coeFn_toLp.symm
  change L.aVO a (d.aTD ab (a9c d.fields d.charts.measure h)) = _
  rw [hcoeff, L.nzu a (bC3 d.fields h ab) hf]
  apply Lp.ext
  exact (L.kA1 a (bC3 d.fields h ab)).coeFn_toLp.trans
    ((d.byx L a ab h).coeFn_toLp 2 volume).symm
end ad2z
end Data
section ad2C
variable {n : ℕ}
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
def aTt : Lp ℝ 2 (volume : Measure ModelE) →L[ℝ]
    Lp ℂ 2 (volume : Measure ModelE) :=
  Complex.ofRealCLM.compLpL 2 volume
theorem vW4 (f : 𝓢(ModelE, ℝ)) :
    aTt (f.toLp 2 volume) =
      (f.postcompCLM Complex.ofRealCLM).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (f.toLp 2 volume), f.coeFn_toLp 2 volume,
    (f.postcompCLM Complex.ofRealCLM).coeFn_toLp 2 volume] with x hc hf hg
  change Complex.ofRealCLM.compLpL 2 volume (f.toLp 2 volume) x = _
  rw [hc, hf, hg, SchwartzMap.postcompCLM_apply]
theorem vW5 (f : 𝓢(ModelE, ℝ)) (v : ModelE) :
    ∂_{v} (f.postcompCLM Complex.ofRealCLM) =
      (∂_{v} f).postcompCLM Complex.ofRealCLM := by
  ext x
  change fderiv ℝ (fun y => Complex.ofRealCLM (f y)) x v =
    Complex.ofRealCLM (fderiv ℝ f x v)
  exact congrArg (fun A : ModelE →L[ℝ] ℂ => A v)
    (Complex.ofRealCLM.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
end ad2C
namespace Data
variable {g : RiemannianMetric n M} (d : Data g)
  [Qf M] [Qi M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
end Data
end PoincareMT.byw
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem sAI (g : RiemannianMetric n M)
    (p : M) (v : Qa ℝ (Fin n)) (c : ℝ) :
    g.cV p (c • v) = |c| * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
theorem cGa
    [T3Space M] [Qv M]
    (g : RiemannianMetric n M) (hc : mC g) (p q : M)
    (hd : 0 < (g.edist p q).toReal) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ (g.edist p q).toReal = q ∧
      g.og γ (Icc (0 : ℝ) (g.edist p q).toReal) ∧
      (∀ t ∈ Icc (0 : ℝ) (g.edist p q).toReal,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) (g.edist p q).toReal,
        ∀ t ∈ Icc (0 : ℝ) (g.edist p q).toReal,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) := by
  let d := (g.edist p q).toReal
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.bzJ hc p q
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by
    constructor <;> linarith
  let v := deriv (fun t => extChartAt (𝓡 n) p (γ t)) 0
  have hv : Qn (fun t => extChartAt (𝓡 n) p (γ t)) v 0 :=
    (hγ.aQV h0 p
      (by simpa only [hγ0] using mem_extChartAt_source p)).1
  have oM : g.cV p v = d := by
    have h := hγ.bxn hε hγ0 hv hmin
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ g.cV p v from
      Real.sqrt_nonneg _)] using congrArg ENNReal.toReal h
  let η := fun t : ℝ => γ (t / d)
  have hη0 : η 0 = p := by simpa only [η, zero_div] using hγ0
  have g7v : g.og η (Ioo (-ε * d) ((1 + ε) * d)) := by
    intro t ht
    have htd : t / d ∈ Ioo (-ε) (1 + ε) :=
      ⟨(lt_div_iff₀ hd).2 ht.1, (div_lt_iff₀ hd).2 ht.2⟩
    have sAJ : d⁻¹ * t ∈ Ioo (-ε) (1 + ε) := by
      simpa only [div_eq_mul_inv, mul_comm] using htd
    simpa only [η, div_eq_mul_inv, mul_comm] using hγ.comp_mul d⁻¹ t sAJ
  have hI : Icc (0 : ℝ) d ⊆ Ioo (-ε * d) ((1 + ε) * d) := by
    intro t ht
    have hεδ : 0 < ε * d := mul_pos hε hd
    constructor <;> nlinarith [ht.1, ht.2]
  have hηv : Qn (fun t => extChartAt (𝓡 n) p (η t)) (d⁻¹ • v) 0 := by
    have hv' : Qn (fun t => extChartAt (𝓡 n) p (γ t)) v (d⁻¹ * 0) := by
      simpa only [mul_zero] using hv
    simpa only [η, Function.comp_def, mul_one, one_mul, div_eq_mul_inv, mul_comm] using
      hv'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul d⁻¹)
  have cGc : (0 : ℝ) ∈ Ioo (-ε * d) ((1 + ε) * d) :=
    hI ⟨le_rfl, hd.le⟩
  obtain ⟨C, hC⟩ := g7v.bxo
    (cGc.1.trans cGc.2)
  have hC0 : g.cV p (d⁻¹ • v) = C := by
    simpa only [bHH, cV] using
      (g7v.bVJ cGc hη0 hηv).symm.trans (hC 0 cGc)
  have eHE : (C : ℝ) = 1 := by
    rw [← hC0, sAI, abs_of_pos (inv_pos.mpr hd), oM,
      inv_mul_cancel₀ hd.ne']
  refine ⟨η, hη0, ?_, (fun t ht => g7v t (hI ht)), ?_, ?_⟩
  · change γ (d / d) = q
    rw [div_self (show d ≠ 0 from hd.ne')]
    exact hγ1
  · intro t ht
    exact (hC t (hI ht)).trans eHE
  · intro s hs t ht
    have hunit {u : ℝ} (hu : u ∈ Icc (0 : ℝ) d) : u / d ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 hd.le, (div_le_one hd).mpr hu.2⟩
    have hdist : g.edist p q = ENNReal.ofReal d :=
      (ENNReal.ofReal_toReal (g.edist_ne_top p q)).symm
    change g.edist (γ (s / d)) (γ (t / d)) = _
    rw [hmin _ (hunit hs) _ (hunit ht), hdist,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hd,
      div_mul_cancel₀ _ hd.ne']
end PoincareMT.RiemannianMetric
end
section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle BigOperators
namespace Poincare.apI
theorem nNY (k : ℕ) {δ C : ℝ}
    (hδ : 0 ≤ δ) (cQ : δ ≤ 1 / (8 * ((k : ℝ) + 1))) (hC : 0 ≤ C) :
    C + C * (k : ℝ) * δ / ((1 - 2 * δ) ^ 2 - (k : ℝ) * δ) ≤ 2 * C := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmul := (le_div_iff₀ (by positivity : 0 < 8 * ((k : ℝ) + 1))).mp cQ
  have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg hk hδ
  have hδ8 : δ ≤ 1 / 8 := by nlinarith
  have hkδ8 : (k : ℝ) * δ ≤ 1 / 8 := by nlinarith
  have hden : 1 / 4 ≤ (1 - 2 * δ) ^ 2 - (k : ℝ) * δ := by
    nlinarith [sq_nonneg δ]
  have cyh : 0 < (1 - 2 * δ) ^ 2 - (k : ℝ) * δ := by linarith
  have hterm : C * (k : ℝ) * δ / ((1 - 2 * δ) ^ 2 - (k : ℝ) * δ) ≤ C := by
    apply (div_le_iff₀ cyh).mpr
    have h := mul_le_mul_of_nonneg_left
      (show (k : ℝ) * δ ≤ (1 - 2 * δ) ^ 2 - (k : ℝ) * δ by linarith) hC
    nlinarith only [h]
  linarith only [hterm]
end Poincare.apI
theorem PoincareMT.RiemannianMetric.nOq
    {m k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M] [IsManifold (𝓡 (m+k)) ∞ M]
    (g : PoincareMT.RiemannianMetric (m+k) M) (D : PoincareMT.aO g)
    (f : Fin (k+1) → M → ℝ)
    (w : ∀ x : M, Fin (k+1) → TangentSpace (𝓡 (m+k)) x)
    (hf : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (f i))
    (U : Opens M) {δ C : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (8 * ((k : ℝ)+1))) (hC : 0 ≤ C)
    (hunit : ∀ x ∈ U, ∀ i, g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (w x i) ≤ 1)
    (atY : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (w x i) ≤ -1+2*δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0)
    (hH : ∀ x ∈ U, ∀ i v, D.k8 (f i) x v v ≤ C * g.inner x v v) :
    let F := fun x (i : Fin k) => f i.castSucc x
    ∃ hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F,
      ∃ hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F x),
        ∀ c : Fin k → ℝ,
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
            ⟨finrank_euclideanSpace_fin⟩
          letI := ajb (m := m) hF U hreg c
          letI := akU (m := m) hF U hreg c
          let gL := PoincareMT.RiemannianMetric.aoz hF U hreg c g
          let φ := f (Fin.last k) ∘ abe F U c
          ContMDiff (𝓡 m) 𝓘(ℝ,ℝ) ∞ φ ∧
            ∀ x : afj F U c,
              (1/2 ≤ gL.cV x (gL.gradient φ x) ∧
                gL.cV x (gL.gradient φ x) ≤ 1) ∧
              ∀ v : TangentSpace (𝓡 m) x,
                gL.abj.k8 φ x v v ≤ (2*C) * gL.inner x v v := by
  let F := fun x (i : Fin k) => f i.castSucc x
  have hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F :=
    contMDiff_pi_space.mpr (fun i => hf i.castSucc)
  have hb := Poincare.apI.g6R k hδ cQ
  have kHw (x : M) (hx : x ∈ U) (i j : Fin k) (hij : i ≠ j) :
      |g.inner x (g.gradient (f i.castSucc) x) (g.gradient (f j.castSucc) x)| ≤ δ :=
    mD x hx _ _ (fun he => hij (Fin.castSucc_inj.mp he))
  let hreg := g.kHh (fun i : Fin k => f i.castSucc)
    (fun i => hf i.castSucc) U (fun x i => w x i.castSucc) hδ hb.1 hb.2
    (fun x hx i => (hunit x hx i.castSucc).2)
    (fun x hx i => atY x hx i.castSucc) kHw
  refine ⟨hF,hreg,?_⟩
  intro c
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg c
  let := akU (m := m) hF U hreg c
  let gL := PoincareMT.RiemannianMetric.aoz hF U hreg c g
  let φ := f (Fin.last k) ∘ abe F U c
  refine ⟨(hf (Fin.last k)).comp (aF1 (m := m) hF U hreg c),?_⟩
  intro x
  let p := abe F U c x
  have hp : p ∈ U := (x : U).2
  have jG := PoincareMT.RiemannianMetric.kHm
    hF U hreg c g (hf (Fin.last k)) x
    (fun i => w p i.castSucc) (w p (Fin.last k)) hδ cQ
    (fun i => (hunit p hp i.castSucc).2)
    (fun i => atY p hp i.castSucc) (kHw p hp)
    (hunit p hp (Fin.last k)).2 (atY p hp (Fin.last k))
    (fun i => mD p hp _ _ (Fin.castSucc_ne_last i).symm)
  have j4 := PoincareMT.RiemannianMetric.kHn
    hF U hreg c g (hf (Fin.last k)) x
  refine ⟨⟨jG,j4.trans (hunit p hp (Fin.last k)).1⟩,?_⟩
  have agQ := PoincareMT.RiemannianMetric.nNX
    hF U hreg c D (hf (Fin.last k)) x (fun i => w p i.castSucc)
    hδ hb.1 hb.2 hδ hC
    (fun i => (hunit p hp i.castSucc).2)
    (fun i => atY p hp i.castSucc) (kHw p hp)
    (fun i j hij => aJw p hp _ _ (fun he => hij (Fin.castSucc_inj.mp he)))
    (fun i => ⟨(abs_le.mp (mD p hp _ _ (Fin.castSucc_ne_last i).symm)).1,
      aJw p hp _ _ (Fin.castSucc_ne_last i).symm⟩)
    (fun i v => hH p hp i.castSucc v) (fun v => hH p hp (Fin.last k) v)
  intro v
  have hv : 0 ≤ gL.inner x v v := by
    by_cases hz : v = 0
    · simp [hz]
    · exact (gL.pos x v hz).le
  exact (agQ v).trans (mul_le_mul_of_nonneg_right
    (Poincare.apI.nNY k hδ cQ hC) hv)
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.aO.suW
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M]
    [IsManifold (𝓡 (m + 2)) ∞ M]
    {g : PoincareMT.RiemannianMetric (m + 2) M} (D : PoincareMT.aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} (hab : a < b) (hc : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x ∈ f ⁻¹' Icc a b,
      mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {K : M → ℝ} (hKc : ContinuousOn K (f ⁻¹' Icc a b))
    (hK : ∀ x ∈ f ⁻¹' Icc a b, 0 ≤ K x)
    (hsec : ∀ x ∈ f ⁻¹' Icc a b, ∀ v w : TangentSpace (𝓡 (m + 2)) x,
      -K x ≤ D.oH x v w) :
    let U := g.ahS hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI (c : ℝ) := ahu hf U (g.atu hf) (m + 1) c
    letI (c : ℝ) := alx hf U (g.atu hf) (m + 1) c
    let DL := fun c => (PoincareMT.RiemannianMetric.arI
      hf U (g.atu hf) c g).abj
    (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
      2 * (∫ c in Icc a b, ∫ z,
        max 0 ((DL c).aF z) /
          g.cV (aai f U c z)
            (g.gradient f (aai f U c z))
        ∂g.awL hf U (g.atu hf) c) +
      2 * ((m + 2 : ℕ) : ℝ) ^ 2 * (∫ x in f ⁻¹' Icc a b, K x ∂g.e6) +
      2 * (∫ z, D.a3M f (aai f U a z)
        ∂g.awL hf U (g.atu hf) a) -
      2 * (∫ z, D.a3M f (aai f U b z)
        ∂g.awL hf U (g.atu hf) b) := by
  let U := g.ahS hf
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  let (c : ℝ) := ahu hf U (g.atu hf) (m + 1) c
  let (c : ℝ) := alx hf U (g.atu hf) (m + 1) c
  let DL := fun c => (PoincareMT.RiemannianMetric.arI
    hf U (g.atu hf) c g).abj
  let L := fun x => D.aF x -
    2 * D.e4 x (D.aGW f x) (D.aGW f x) +
    D.cFX f x
  have hUq : (U : Set M) ⊆ {x | 0 < D.aiZ f x} := by
    intro x hx
    change 0 < Real.sqrt (D.aiZ f x) at hx
    exact Real.sqrt_pos.mp hx
  have hKU : f ⁻¹' Icc a b ⊆ U :=
    fun x hx => (g.cx4 hf x).mpr (hreg x hx)
  have hLc : ContinuousOn L U :=
    (D.ayr.continuousOn.sub
      ((D.g6I hf).mono hUq |>.const_mul 2)).add
      ((D.jeQ hf).mono hUq)
  have alq : ContinuousOn (fun x => max 0 (L x)) U :=
    fun x hx => continuousWithinAt_const.max (hLc x hx)
  have heq := g.kG4 hf U (g.atu hf) hc hKU alq
  have oW (c : ℝ) (z : akZ f U c) :
      (DL c).aF z = L (aai f U c z) :=
    D.jer g hf U (g.atu hf) c (DL c) z
  have hinner (c : ℝ) :
      (∫ z, max 0 (L (aai f U c z)) /
          g.cV (aai f U c z) (g.gradient f (aai f U c z))
          ∂g.awL hf U (g.atu hf) c) =
        ∫ z, max 0 ((DL c).aF z) /
          g.cV (aai f U c z) (g.gradient f (aai f U c z))
          ∂g.awL hf U (g.atu hf) c := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [oW]
  simp_rw [hinner] at heq
  have hbound := D.su3 hf hab hc hreg hKc hK hsec
  dsimp only at hbound
  dsimp only [L] at heq
  rw [heq] at hbound
  exact hbound
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.avP.aIX
open scoped Manifold ContDiff Bundle Topology InnerProductSpace BigOperators
namespace PoincareMT.aO
private theorem kHa
    {V W : Type*} [Qk V] [InnerProductSpace ℝ V]
    [Qk W] [InnerProductSpace ℝ W]
    {ι : Type*} [Fintype ι] (b : Qx ι ℝ V)
    (L : V →ₗ[ℝ] W) (hL : ∀ u v, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ)
    (N : W) (hN : ⟪N, N⟫_ℝ = 1) (hNT : ∀ u, ⟪N, L u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ W = Fintype.card ι + 1) :
    ∃ B : Qx (Option ι) ℝ W,
      B none = N ∧ ∀ i, B (some i) = L (b i) := by
  classical
  let v : Option ι → W := fun i => i.elim N (fun j => L (b j))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact hN
      | some j => exact hNT (b j)
    | some i =>
      cases j with
      | none => exact (real_inner_comm _ _).trans (hNT (b i))
      | some j => simpa only [v, Option.elim_some, hL, Option.some.injEq]
          using b.inner_eq_ite i j
  have hcard : Fintype.card (Option ι) = Module.finrank ℝ W := by
    simpa using hdim.symm
  let a := basisOfOrthonormalOfCardEqFinrank hv hcard
  have ha : Orthonormal ℝ a := by simpa [a] using hv
  refine ⟨a.toOrthonormalBasis ha, ?_, ?_⟩ <;> simp [a, v]
variable {m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin (m + 2))) M]
  [Qe (𝓡 (m + 2)) ∞ M]
  {g : RiemannianMetric (m + 2) M}
theorem nNG
    (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (U : Opens M)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (c K β : ℝ) (hβ : 0 ≤ β) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg (m + 1) c
    letI := alx hf U hreg (m + 1) c
    ∀ (D' : aO (RiemannianMetric.arI hf U hreg c g))
      (z : akZ f U c),
      (∀ a b : TangentSpace (𝓡 (m + 2)) (aai f U c z),
        g.inner (aai f U c z) a a = 1 →
        g.inner (aai f U c z) b b = 1 →
        g.inner (aai f U c z) a b = 0 →
        -K ≤ D.oH (aai f U c z) a b) →
      (∀ w : TangentSpace (𝓡 (m + 1)) z,
        D.k8 f (aai f U c z)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z w)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z w) /
          Real.sqrt (D.aiZ f (aai f U c z)) ≤
        β * (RiemannianMetric.arI hf U hreg c g).inner z w w) →
      ∀ u v : TangentSpace (𝓡 (m + 1)) z,
        (RiemannianMetric.arI hf U hreg c g).inner z u u = 1 →
        (RiemannianMetric.arI hf U hreg c g).inner z v v = 1 →
        (RiemannianMetric.arI hf U hreg c g).inner z u v = 0 →
        -K - (max 0 (-D.a3M f (aai f U c z)) +
          ((m + 1 : ℕ) : ℝ) * β) * β ≤ D'.oH z u v := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ahu hf U hreg (m + 1) c
  letI := alx hf U hreg (m + 1) c
  intro D' z aEL agQ u v hu hv huv
  let h := RiemannianMetric.arI hf U hreg c g
  let x := aai f U c z
  let N := D.aGW f x
  let S := D.jem hf U hreg c z
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 2)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 (m + 1)) : akZ f U c → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hdf : mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0 :=
    hreg x (z.1 : U).property
  have oR : D.gradient f x ≠ 0 := by
    intro hz
    exact hdf ((g.dw2 f x).mp hz)
  have hQ : 0 < D.aiZ f x := real_inner_self_pos.mpr oR
  have hN : g.inner x N N = 1 := by
    have hs := Real.sq_sqrt hQ.le
    have hr := (Real.sqrt_pos.2 hQ).ne'
    change g.inner x ((Real.sqrt (D.aiZ f x))⁻¹ • D.gradient f x)
      ((Real.sqrt (D.aiZ f x))⁻¹ • D.gradient f x) = 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (D.aiZ f x))⁻¹ *
      ((Real.sqrt (D.aiZ f x))⁻¹ * D.aiZ f x) = 1
    field_simp
    exact hs.symm
  let L : TangentSpace (𝓡 (m + 1)) z →ₗ[ℝ] TangentSpace (𝓡 (m + 2)) x :=
    (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z).toLinearMap
  have hnormal (w : TangentSpace (𝓡 (m + 1)) z) : g.inner x N (L w) = 0 := by
    have hrange := e8w hf U hreg (m + 1) c z
    have hw : L w ∈ (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x).ker := by
      rw [← hrange]
      exact ⟨w, rfl⟩
    change mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x (L w) = 0 at hw
    have hi : g.inner x (D.gradient f x) (L w) = 0 := by
      rw [D.aha]
      have hw' := congrArg (fun q => NormedSpace.fromTangentSpace (f x) q) hw
      convert hw' using 1 <;>
        simp only [mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
          map_zero] <;> rfl
    change g.inner x ((Real.sqrt (D.aiZ f x))⁻¹ • D.gradient f x) (L w) = 0
    simp only [map_smul, smul_apply, smul_eq_mul, hi, mul_zero]
  have hpair (a b : TangentSpace (𝓡 (m + 1)) z) :
      h.inner z (S a) b = D.k8 f x (L a) (L b) / Real.sqrt (D.aiZ f x) :=
    D.srD hf U hreg c D' z a b
  have j4 : ∀ κ, Module.End.HasEigenvalue S κ → κ ≤ β := by
    intro κ hκ
    obtain ⟨w, hw⟩ := hκ.exists_hasEigenvector
    have ar3 : 0 < h.inner z w w := real_inner_self_pos.mpr hw.2
    have hbound := agQ w
    change D.k8 f x (L w) (L w) / Real.sqrt (D.aiZ f x) ≤
      β * h.inner z w w at hbound
    rw [← hpair w w, hw.apply_eq_smul] at hbound
    simp only [map_smul, smul_apply, smul_eq_mul] at hbound
    exact (mul_le_mul_iff_left₀ ar3).mp hbound
  let b := h.orthonormalBasis z
  have hL (a b : TangentSpace (𝓡 (m + 1)) z) : ⟪L a, L b⟫_ℝ = ⟪a, b⟫_ℝ :=
    (RiemannianMetric.d2y hf U hreg c g z a b).symm
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (m + 2)) x) =
      Fintype.card (Fin (Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) z))) + 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) =
      Fintype.card (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) ) + 1
    simp
  obtain ⟨B, hB0, hBi⟩ := kHa b L hL N hN hnormal hdim
  let A := D.connection (D.gradient f) x
  let traceForm : TangentSpace (𝓡 (m + 2)) x →ₗ[ℝ]
      TangentSpace (𝓡 (m + 2)) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => ⟪A a, b⟫_ℝ)
      (by intros; simp only [map_add, inner_add_left])
      (by intros; simp only [map_smul, real_inner_smul_left, smul_eq_mul])
      (by intros; exact inner_add_right ..)
      (by intros; exact real_inner_smul_right ..)
  have ab7 : D.laplacian f x = D.k8 f x N N +
      ∑ i, D.k8 f x (L (b i)) (L (b i)) := by
    have hinner (a b : TangentSpace (𝓡 (m + 2)) x) :
        ⟪a, b⟫_ℝ = g.inner x a b := rfl
    have ht := bRM traceForm (g.orthonormalBasis x) B
    rw [D.g6h (hf x)]
    simpa only [traceForm, LinearMap.mk₂_apply, Fintype.sum_option, hB0, hBi,
      D.aHf (hf x), hinner, A] using ht
  have aJx : D.a3M f x =
      ∑ i, D.k8 f x (L (b i)) (L (b i)) / Real.sqrt (D.aiZ f x) := by
    have ht := D.jej hf x hQ
    change D.a3M f x =
      (D.laplacian f x - D.k8 f x N N) / Real.sqrt (D.aiZ f x) at ht
    rw [ab7, add_sub_cancel_left, Finset.sum_div] at ht
    exact ht
  have htrace : S.trace ℝ (TangentSpace (𝓡 (m + 1)) z) =
      D.a3M f x := by
    rw [LinearMap.trace_eq_sum_inner S b, aJx]
    apply Finset.sum_congr rfl
    intro i _
    exact (real_inner_comm _ _).trans (hpair (b i) (b i))
  have hb := su5 g h D D'
    (aTb hf U hreg (m + 1) c) z
    (Filter.Eventually.of_forall (RiemannianMetric.d2y hf U hreg c g))
    N hN hnormal K β hβ aEL j4 u v hu hv huv
  change -K - (bRO (S.trace ℝ (TangentSpace (𝓡 (m + 1)) z)) +
    ((m + 1 : ℕ) : ℝ) * β) * β ≤ D'.oH z u v at hb
  rw [htrace] at hb
  exact hb
end PoincareMT.aO
end
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem uAN (D : aO g)
    (e1 e2 T V : (x : S) → Qc (𝓡 2) x) (x : S)
    (he1 : g.inner x (e1 x) (e1 x) = 1)
    (he2 : g.inner x (e2 x) (e2 x) = 1)
    (horth : g.inner x (e1 x) (e2 x) = 0)
    (hT : g.inner x (T x) (T x) = 1) :
    |D.aLc e1 e2 T V x| ≤
      g.cV x (D.connection T x (V x)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let N := -g.inner x (T x) (e2 x) • e1 x + g.inner x (T x) (e1 x) • e2 x
  have cyR : g.inner x (e2 x) (e1 x) = 0 := by
    rw [g.symm]
    exact horth
  have hcoeff := (g.goV x he1 he2 horth (T x)).symm.trans hT
  have hN : g.inner x N N = 1 := by
    simp only [N, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      he1, he2, horth, cyR, mul_one, mul_zero, add_zero, zero_add]
    nlinarith only [hcoeff]
  have fI6 : g.cV x N = 1 := by
    rw [RiemannianMetric.cV, hN, Real.sqrt_one]
  have hbound : |g.inner x (D.connection T x (V x)) N| ≤
      g.cV x (D.connection T x (V x)) * g.cV x N := by
    have h := abs_real_inner_le_norm (D.connection T x (V x)) N
    simpa only [norm_eq_sqrt_real_inner, RiemannianMetric.cV] using! h
  change |g.inner x (D.connection T x (V x)) N| ≤
    g.cV x (D.connection T x (V x))
  simpa only [fI6, mul_one] using hbound
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
def anB (P : oY.ac5 F circumference)
    (q : P.circle.Point) : M → P.charts.Point := fun x => (x, q)
theorem csI
    (P : oY.ac5 F circumference) (q : P.circle.Point) :
    Qg (𝓡 n) (𝓡 (n + 1)) ∞ (anB P q) := by
  let := P.charts.chartedSpace
  exact P.charts.bvg.comp (contMDiff_id.prodMk contMDiff_const)
theorem juG
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    (x : M) (v : Qc (𝓡 n) x) :
    P.charts.split (x, q)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (anB P q) x v) =
        (v, 0) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have hi := (csI P q).mdifferentiable (by simp)
  have hf : MDifferentiable (𝓡 (n + 1)) (𝓡 n) (Prod.fst : P.charts.Point → M) :=
    (contMDiff_fst.comp P.charts.aI7).mdifferentiable (by simp)
  have hs : MDifferentiable (𝓡 (n + 1)) (𝓡 1)
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    (contMDiff_snd.comp P.charts.aI7).mdifferentiable (by simp)
  apply Prod.ext
  · rw [P.charts.bmo]
    have h := mfderiv_comp_apply (f := anB P q)
      (g := (Prod.fst : P.charts.Point → M)) x (hf (x, q)) (hi x) v
    have hid : (Prod.fst : P.charts.Point → M) ∘ anB P q = id := rfl
    rw [hid, mfderiv_id] at h
    exact h.symm
  · rw [P.charts.cG2]
    have h := mfderiv_comp_apply (f := anB P q)
      (g := (Prod.snd : P.charts.Point → P.circle.Point)) x (hs (x, q)) (hi x) v
    have hc : (Prod.snd : P.charts.Point → P.circle.Point) ∘
        anB P q = fun _ => q := rfl
    rw [hc, mfderiv_const] at h
    exact h.symm
theorem k7J
    (P : oY.ac5 F circumference) (t : ℝ) (q : P.circle.Point)
    (x : M) (v w : Qc (𝓡 n) x) :
    (P.flow.metric t).inner (x, q)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (anB P q) x v)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (anB P q) x w) =
        (F.metric t).inner x v w := by
  rw [P.ahN, juG,
    juG]
  simp
theorem ugN
    (P : oY.ac5 F circumference) (t : ℝ) (q : P.circle.Point)
    (x y : M) :
    (P.flow.metric t).edist (x, q) (y, q) = (F.metric t).edist x y := by
  apply le_antisymm
  · have hnorm (z : M) (v : Qc (𝓡 n) z) :
        (P.flow.metric t).cV (z, q)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (anB P q) z v) ≤
            1 * (F.metric t).cV z v := by
      unfold RiemannianMetric.cV
      rw [k7J, one_mul]
    have h := RiemannianMetric.d36
      (F.metric t) (P.flow.metric t) ((csI P q).of_le (by simp))
      (by norm_num : (0 : ℝ) < 1) hnorm x y
    simpa only [anB, ENNReal.ofReal_one, one_mul] using h
  · simpa using otM P t (x, q) (y, q)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold
namespace PoincareMT
noncomputable def bg4 : aW ≃ₜ aW :=
  aPu.toHomeomorph.trans (Homeomorph.addRight (g8 0 1))
theorem otH (p : aW) :
    bg4 p = aPu p + g8 0 1 := rfl
theorem k6D (p : aW) : bg4 p 0 = p 0 := by
  simp [otH, cOz, g8]
theorem k6E (p : aW) : bg4 p 1 = 1 - p 1 := by
  simp [otH, cOz, g8]
  ring
theorem k6F (x s : ℝ) :
    bg4 (g8 x s) = g8 x (1 - s) := by
  ext i
  fin_cases i <;>
    simp [k6D, k6E, g8]
theorem otI : Function.Involutive bg4 := by
  intro p
  ext i
  fin_cases i <;> simp [k6D, k6E]
theorem ucV : Isometry bg4 :=
  (isometry_add_right (g8 0 1)).comp aPu.isometry
theorem k6G :
    MeasurePreserving bg4 (volume : Measure aW) volume :=
  (measurePreserving_add_right volume (g8 0 1)).comp
    aPu.measurePreserving
theorem h6I (p : aW) :
    bg4 p ∈ pJ ↔ p ∈ pJ := by
  change (0 ≤ bg4 p 0 ∧ bg4 p 0 ≤ c9 ∧
    0 ≤ bg4 p 1 ∧ bg4 p 1 ≤ 1) ↔ _
  rw [k6D, k6E]
  change (0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ 1 - p 1 ∧ 1 - p 1 ≤ 1) ↔
    (0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1)
  constructor <;> intro h <;> refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> linarith [h.2.2.1, h.2.2.2]
theorem otJ :
    bg4 ⁻¹' pJ = pJ :=
  Set.ext h6I
theorem k6H (p : aW) :
    HasFDerivAt bg4
      aPu.toContinuousLinearEquiv.toContinuousLinearMap p := by
  exact aPu.toContinuousLinearEquiv.hasFDerivAt.add_const
    (g8 0 1)
theorem ucW
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M]
    (f : aW → M) (p : aW) :
    mfderiv (𝓡 2) (𝓡 n) (fun z => f (bg4 z)) p =
      (mfderiv (𝓡 2) (𝓡 n) f (bg4 p)).comp
        aPu.toContinuousLinearEquiv.toContinuousLinearMap := by
  have he := (k6H p).hasMFDerivAt
  by_cases hf : Qy (𝓡 2) (𝓡 n) f (bg4 p)
  · change mfderiv (𝓡 2) (𝓡 n) (f ∘ bg4) p = _
    erw [mfderiv_comp p hf he.mdifferentiableAt, he.mfderiv]
  · have hcomp : ¬Qy (𝓡 2) (𝓡 n)
        (fun z => f (bg4 z)) p := by
      intro h
      have wL := h.comp_of_eq (bg4 p)
        (k6H (bg4 p)).hasMFDerivAt.mdifferentiableAt
        (otI p)
      apply hf
      have hfun : (fun x => f (bg4 (bg4 x))) = f :=
        funext (fun x => congrArg f (otI x))
      simpa only [Function.comp_def, hfun] using wL
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp,
      mfderiv_zero_of_not_mdifferentiableAt hf, ContinuousLinearMap.zero_comp]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem ubN
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Set.Icc a b)}
    (G : bbY F) :
    ∀ circumference (h : 0 < circumference), ∀ t ∈ Set.Icc a b,
      h5d (G.product circumference h) t := by
  intro circumference h t ht c0 c1 A
  exact gtV (G.product circumference h) t c0 c1 A
def ubK
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Set.Icc a b)}
    (G : bbY F)
    (evolution : h6q G)
    (ckY_comparison : k6p G)
    (projection : ∀ circumference (h : 0 < circumference), ∀ t ∈ Set.Icc a b,
      h5d (G.product circumference h) t) :
    gtS F := by
  exact { geometry := G
          evolution := evolution
          ckY_comparison := ckY_comparison
          projection := projection }
theorem ub9
    {M : Type u} [Qb M] [Qd lQ M]
    [Qe (𝓡 3) ∞ M]
    {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
    (flow : gtS F)
    (approximation : jul F flow.geometry)
    (disks : ∀ circumference (h : 0 < circumference), ∀ t ∈ Set.Icc a b,
      d51 (flow.geometry.product circumference h) t)
    (gtH : k6r flow.geometry) :
    Nonempty (cln F) := by
  exact ⟨{ flow := flow
           approximation := approximation
           disks := disks
           gtH := gtH }⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem oHh
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (das : κ * R < Real.pi)
    {J J' J'' k : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) R, Qn J (J' t) t)
    (hJ' : Qj J' (Icc (0 : ℝ) R))
    (hJ'' : ∀ t ∈ Ioo (0 : ℝ) R, Qn J' (J'' t) t)
    (hzero : J 0 = 0) (z5 : 0 < J' 0)
    (hjac : ∀ t ∈ Ioo (0 : ℝ) R, J'' t + k t * J t = 0)
    (hk : ∀ t ∈ Ioo (0 : ℝ) R, k t ≤ κ ^ 2) :
    ∀ t ∈ Ioc (0 : ℝ) R, 0 < J t := by
  have hJc : Qj J (Icc (0 : ℝ) R) :=
    fun t ht => (hJ t ht).continuousAt.continuousWithinAt
  have hslope : Tendsto (fun t => J t / t) (𝓝[>] 0) (𝓝 (J' 0)) := by
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using (hJ 0 ⟨le_rfl, hR.le⟩).tendsto_slope_zero_right
  have hlocal : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < J t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds z5),
      self_mem_nhdsWithin] with t ht hpos
    exact (div_pos_iff_of_pos_right (show 0 < t from hpos)).mp ht
  obtain ⟨a, ha, hapos⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hlocal
  change 0 < a at ha
  intro t ht
  by_contra hnot
  have dPe : J t ≤ 0 := le_of_not_gt hnot
  let d : ℝ := min a t / 2
  have hd : 0 < d := half_pos (lt_min ha ht.1)
  have hda : d ≤ a := (half_le_self (lt_min ha ht.1).le).trans (min_le_left a t)
  have hdt : d < t := (half_lt_self (lt_min ha ht.1)).trans_le (min_le_right a t)
  have hdJ : 0 < J d := hapos ⟨hd, hda⟩
  let S : Set ℝ := Icc d t ∩ J ⁻¹' Iic 0
  have hSc : Qq S := by
    apply (isCompact_Icc : Qq (Icc d t)).of_isClosed_subset
    · exact (hJc.mono (Icc_subset_Icc hd.le ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    · exact inter_subset_left
  have hSne : S.Nonempty := ⟨t, ⟨⟨hdt.le, le_rfl⟩, dPe⟩⟩
  obtain ⟨c, hc, hmin⟩ := hSc.exists_isLeast hSne
  have hdc : d < c := by
    refine lt_of_le_of_ne hc.1.1 ?_
    intro heq
    exact (not_le_of_gt hdJ) (heq ▸ hc.2)
  have hcpos : 0 < c := hd.trans hdc
  have hcR : c ≤ R := hc.1.2.trans ht.2
  have aeP (s : ℝ) (hs : s ∈ Ioo 0 c) : 0 < J s := by
    by_cases hsd : s ≤ d
    · exact hapos ⟨hs.1, hsd.trans hda⟩
    · by_contra hsJ
      have hsS : s ∈ S := ⟨⟨(lt_of_not_ge hsd).le,
        hs.2.le.trans hc.1.2⟩, le_of_not_gt hsJ⟩
      exact (not_le_of_gt hs.2) (hmin hsS)
  have hW := oFN
    hcpos hκ.le ((mul_le_mul_of_nonneg_left hcR hκ.le).trans das.le)
    (fun s hs => hJ s ⟨hs.1, hs.2.trans hcR⟩)
    (hJ'.mono (Icc_subset_Icc le_rfl hcR))
    (fun s hs => hJ'' s ⟨hs.1, hs.2.trans_le hcR⟩) hzero
    (fun s hs => (aeP s hs).le)
    (fun s hs => hjac s ⟨hs.1, hs.2.trans_le hcR⟩)
    (fun s hs => hk s ⟨hs.1, hs.2.trans_le hcR⟩)
  have hsin (s : ℝ) (hs : s ∈ Icc d c) : 0 < Real.sin (κ * s) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hκ (hd.trans_le hs.1)
    · exact (mul_le_mul_of_nonneg_left (hs.2.trans hcR) hκ.le).trans_lt das
  have uMk (s : ℝ) : Qn (fun u => Real.sin (κ * u))
      (κ * Real.cos (κ * s)) s := by
    simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using
      (Real.hasDerivAt_sin (κ * s)).comp s ((hasDerivAt_id s).const_mul κ)
  have hmono : MonotoneOn (fun s => J s / Real.sin (κ * s)) (Icc d c) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((hJc.mono (Icc_subset_Icc hd.le hcR)).div
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
        (fun s hs => (hsin s hs).ne'))
      (fun s hs => ((hJ s (by
        have hs' : s ∈ Ioo d c := by simpa only [interior_Icc] using hs
        exact ⟨hd.le.trans hs'.1.le, hs'.2.le.trans hcR⟩)).div (uMk s)
        ((hsin s (by simpa only [interior_Icc] using interior_subset hs)).ne')).hasDerivWithinAt)
    intro s hs
    have hs' : s ∈ Ioo d c := by simpa only [interior_Icc] using hs
    apply div_nonneg _ (sq_nonneg _)
    have hws := hW s ⟨hd.le.trans hs'.1.le, hs'.2.le⟩
    nlinarith
  have hquot : J d / Real.sin (κ * d) ≤ J c / Real.sin (κ * c) :=
    hmono ⟨le_rfl, hdc.le⟩ ⟨hdc.le, le_rfl⟩ hdc.le
  have hleft : 0 < J d / Real.sin (κ * d) := div_pos hdJ (hsin d ⟨le_rfl, hdc.le⟩)
  have hright : J c / Real.sin (κ * c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hc.2 (hsin c ⟨hdc.le, le_rfl⟩).le
  linarith
theorem uMl
    {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (das : κ * R < Real.pi)
    {J J' J'' k : ℝ → ℝ}
    (hJ : ∀ t ∈ Icc (0 : ℝ) R, Qn J (J' t) t)
    (hJ' : Qj J' (Icc (0 : ℝ) R))
    (hJ'' : ∀ t ∈ Ioo (0 : ℝ) R, Qn J' (J'' t) t)
    (hzero : J 0 = 0) (z5 : J' 0 ≠ 0)
    (hjac : ∀ t ∈ Ioo (0 : ℝ) R, J'' t + k t * J t = 0)
    (hk : ∀ t ∈ Ioo (0 : ℝ) R, k t ≤ κ ^ 2) :
    ∀ t ∈ Ioc (0 : ℝ) R, J t ≠ 0 := by
  rcases lt_or_gt_of_ne z5 with hneg | hpos
  · have hp := oHh hR hκ das
      (J := -J) (J' := -J') (J'' := -J'') (k := k)
      (fun t ht => (hJ t ht).neg) hJ'.neg (fun t ht => (hJ'' t ht).neg)
      (by simp only [Pi.neg_apply, hzero, neg_zero]) (neg_pos.mpr hneg)
      (fun t ht => by
        simp only [Pi.neg_apply]
        nlinarith [hjac t ht]) hk
    intro t ht
    exact (neg_pos.mp (hp t ht)).ne
  · exact fun t ht => (oHh hR hκ das
      hJ hJ' hJ'' hzero hpos hjac hk t ht).ne'
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oFU
    (N : ajz) {e : d6 → d6}
    {x : d6} (he : Ql (𝓡 2) (𝓡 2) ∞ e x)
    (hp : 0 < N.metric.zR e x) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) e x) := by
  have hdensity := N.metric.ocs (f := id)
    mdifferentiableAt_id ((contMDiffAt_iff_contDiffAt.mp he).differentiableAt (by simp))
  have hdet : (fderiv ℝ e x).det ≠ 0 := by
    intro hzero
    simp only [Function.id_comp, hzero, abs_zero, zero_mul] at hdensity
    exact hp.ne' hdensity
  rw [mfderiv_eq_fderiv]
  apply LinearMap.ker_eq_bot.mp
  by_contra hker
  exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker)
theorem jxw
    (N : ajz) (K κ : ℝ) (hK : N.aW9 K)
    (hκ : 0 < κ) (hKκ : K ≤ κ ^ 2)
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (h0 : (0 : d6) ∈ U)
    (he : Qh (𝓡 2) (𝓡 2) ∞ e U)
    (ow : ∀ v ∈ U,
      N.metric.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 v) = inner ℝ u v)
    (theta : d6) (lX : ‖theta‖ = 1)
    {b : ℝ} (hb : 0 < b) (ffn : κ * b < Real.pi)
    (hsub : ∀ s ∈ Icc 0 b, s • theta ∈ U)
    (hmap : ∀ s ∈ Ioo 0 b, e (s • theta) ∈ ap4) :
    ∀ s ∈ Icc 0 b,
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (s • theta)) := by
  obtain ⟨j, v, cQ3, hj, hv, _hjc, hdensity⟩ :=
    oFQ N hU h0 he ow d7 theta lX hb hsub
  let y : ℝ → ℝ := fun s => s * N.metric.zR e (s • theta)
  have hyd : Qn y 1 0 := by
    simpa only [Nat.cast_one, div_one, Real.rpow_one] using
      N.metric.tvo
        (he.contMDiffAt (hU.mem_nhds h0)) d7 theta 1
  have uMm : Tendsto (fun s => j s / s) (𝓝[>] 0) (𝓝 (v 0)) := by
    simpa only [zero_add, cQ3, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using (hj 0 ⟨le_rfl, hb.le⟩).tendsto_slope_zero_right
  have uMn : Tendsto (fun s => y s / s) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, y, zero_mul, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using hyd.tendsto_slope_zero_right
  have uMo : Tendsto (fun s => |j s / s|) (𝓝[>] 0) (𝓝 1) := by
    apply uMn.congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    rw [abs_div, abs_of_pos hs.1, hdensity s ⟨hs.1, hs.2.le⟩]
  have dAY : |v 0| = 1 := tendsto_nhds_unique uMm.abs uMo
  have aZy : v 0 ≠ 0 := by
    intro hzero
    simp only [hzero, abs_zero] at dAY
    norm_num at dAY
  have cF6 := uMl hb hκ ffn hj
    (fun s hs => (hv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hv s ⟨hs.1.le, hs.2.le⟩) cQ3 aZy
    (k := fun s => N.connection.aF (e (s • theta)) / 2)
    (fun s _hs => by ring)
    (fun s hs => (hK (e (s • theta)) (hmap s hs)).trans hKκ)
  intro s hs
  apply oFU N
    (he.contMDiffAt (hU.mem_nhds (hsub s hs)))
  rcases hs.1.eq_or_lt with rfl | hpos
  · simpa only [zero_smul, N.metric.hL8 e d7]
      using zero_lt_one
  · have hp : 0 < s * N.metric.zR e (s • theta) := by
      rw [← hdensity s ⟨hpos, hs.2⟩]
      exact abs_pos.mpr (cF6 s ⟨hpos, hs.2⟩)
    exact (mul_pos_iff_of_pos_left hpos).mp hp
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.afq
variable {n : ℕ} {M : Type} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
  {K : oz n M}
def ccg (j : ℕ) : ℝ := -((j : ℝ) + 2)
noncomputable def bUl (j : ℕ) : ℝ := -((j : ℝ) + 2)⁻¹
theorem iCA (j : ℕ) : ccg j ≤ -2 := by
  unfold ccg
  have := Nat.cast_nonneg (α := ℝ) j
  linarith
theorem jZP (j : ℕ) : bUl j < 0 := by
  exact neg_neg_of_pos (inv_pos.mpr (by positivity))
theorem gKZ (j : ℕ) : -1 < bUl j := by
  unfold bUl
  exact neg_lt_neg ((inv_lt_one₀ (by positivity : 0 < (j : ℝ) + 2)).2 (by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith))
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
theorem p3O
    {K : oz n M} (P : agf K)
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {a : Qa ℝ (Fin n)} {r : ℝ}
    (hball : Metric.closedBall a r ⊆ e.source)
    {B : ℝ≥0} (hB : ∀ x ∈ Metric.closedBall a r, ∀ v : Qa ℝ (Fin n),
      (K.flow.metric (0 - τ)).cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ B * ‖v‖) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt (3 / τ) / 2 * B))
      (fun x => Real.sqrt (aat K.flow 0 p (e x) τ)) (Metric.ball a r) := by
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  let g := K.flow.metric (0 - τ)
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsmooth (x) (hx : x ∈ Metric.closedBall a r) :=
    he.contMDiffAt (e.open_source.mem_nhds (hball hx))
  have zO : ∀ x ∈ Metric.closedBall a r, ∀ y ∈ Metric.closedBall a r,
      g.edist (e x) (e y) ≤ (B : ℝ≥0∞) * EDist.edist x y := by
    intro x hx y hy
    apply Poincare.dNp (convex_closedBall a r)
      (fun z hz => (hsmooth z hz).of_le (by simp)) ?_ hx hy
    intro z hz
    let := normedAddCommGroupTangentSpaceVectorSpace z
    let := normedSpaceTangentSpaceVectorSpace z
    have hn : ‖mfderiv (𝓡 n) (𝓡 n) e z‖ ≤ (B : ℝ) := by
      apply ContinuousLinearMap.opNorm_le_bound _ B.coe_nonneg
      intro v
      exact hB z hz v
    exact_mod_cast hn
  have hloc := P.yAg D hτ (by linarith)
    (fun x hx => (hsmooth x hx).continuousAt) zO
  obtain ⟨A, hA⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall a r)
  let G := e.source ∩ e ⁻¹' {q | (q, τ) ∈ D.ahS}
  have hG : IsOpen G := e.continuousOn.isOpen_inter_preimage e.open_source
    (D.ahS_open.preimage (continuous_id.prodMk continuous_const))
  apply Poincare.Analysis.crZ.yAi
    volume Metric.isOpen_ball (convex_ball a r) hG.measurableSet ?_
    (hA.mono Metric.ball_subset_closedBall) ?_
  · filter_upwards [iCi D hτ (by linarith) e he hei] with x hx apn
    exact ⟨hball (Metric.ball_subset_closedBall apn),
      hx (hball (Metric.ball_subset_closedBall apn))⟩
  · intro x hx
    obtain ⟨reg⟩ := D.dFY (e x, τ) hx.2.2
    have hc := P.yAh
      (hsmooth x (Metric.ball_subset_closedBall hx.1)) reg
      (hB x (Metric.ball_subset_closedBall hx.1))
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hc
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
theorem p3S {K : oz n M}
    (P : agf K) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) :
    |deriv (fun s => aat K.flow 0 p q s) τ| ≤
      2 * aat K.flow 0 p q τ / τ := by
  have heq : (fun s => aat K.flow 0 p q s) =ᶠ[𝓝 τ]
      (fun s => r.representative (q, s)) := by
    have hn := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (r.a5x.mem_nhds r.aCc)
    filter_upwards [hn] with s hs
    exact (r.cbo (q, s) hs).symm
  rw [heq.deriv_eq]
  exact P.yAu r
theorem yAv
    {K : oz n M} (P : agf K)
    {R τ α β : ℝ} {p q : M} (hα : 0 < α) (hατ : α ≤ τ) (hτβ : τ ≤ β)
    (r : aZQ K.flow 0 R p q τ) :
    |deriv (fun s => aat K.flow 0 p q s) τ| ≤
      2 * aat K.flow 0 p q β * β ^ 2 / α ^ 3 := by
  have hτ := hα.trans_le hατ
  have hβ := hτ.trans_le hτβ
  have hl := P.p3R p q hτ hτβ
  have hquot : aat K.flow 0 p q τ / τ ≤
      aat K.flow 0 p q β * β ^ 2 / α ^ 3 := by
    calc
      _ ≤ (aat K.flow 0 p q β * β ^ 2 / τ ^ 2) / τ :=
        div_le_div_of_nonneg_right hl hτ.le
      _ = aat K.flow 0 p q β * β ^ 2 / τ ^ 3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg (P.cTU p q β hβ).le (sq_nonneg β))
        (pow_pos hα 3) (pow_le_pow_left₀ hα.le hατ 3)
  apply (P.p3S r).trans
  simpa only [← mul_div_assoc, ← mul_assoc] using
    mul_le_mul_of_nonneg_left hquot (by norm_num : (0 : ℝ) ≤ 2)
private theorem p3V
    {K : oz n M} (P : agf K)
    (p q : M) {α a b β : ℝ} (hα : 0 < α) (hαa : α ≤ a) (hab : a ≤ b) (hbβ : b ≤ β) :
    |aat K.flow 0 p q b - aat K.flow 0 p q a| ≤
      (2 * aat K.flow 0 p q β * β ^ 2 / α ^ 3) * (b - a) := by
  have ha := hα.trans_le hαa
  have hb := ha.trans_le hab
  have hβ := hb.trans_le hbβ
  obtain ⟨V⟩ := P.cAZ (β + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  have hae : ∀ᵐ x ∂m7 (K.flow.metric 0),
      |aat K.flow 0 p x b - aat K.flow 0 p x a| ≤
        (2 * aat K.flow 0 p x β * β ^ 2 / α ^ 3) * (b - a) := by
    filter_upwards [P.mcJ D] with x hx
    have hsub : Ioo a b ⊆ Ioo 0 (β + 1) :=
      fun τ hτ => ⟨ha.trans hτ.1, by linarith [hτ.2]⟩
    have hreg : ∀ᵐ τ ∂volume.restrict (Ioo a b), (x, τ) ∈ D.ahS :=
      hx.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hAC := mcI D x ha hab (by linarith)
    have hd : ∀ᵐ τ ∂volume.restrict (Icc a b),
        |deriv (fun s => aat K.flow 0 p x s) τ| ≤
          2 * aat K.flow 0 p x β * β ^ 2 / α ^ 3 := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [hreg, ae_restrict_mem measurableSet_Ioo] with τ hτ p3W
      obtain ⟨reg⟩ := D.dFY (x, τ) hτ
      exact P.yAv hα
        (hαa.trans p3W.1.le) (p3W.2.le.trans hbβ) reg
    calc
      _ = |∫ τ in a..b, deriv (fun s => aat K.flow 0 p x s) τ| := by
        rw [hAC.integral_deriv_eq_sub]
      _ ≤ ∫ τ in a..b, |deriv (fun s => aat K.flow 0 p x s) τ| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _τ in a..b, 2 * aat K.flow 0 p x β * β ^ 2 / α ^ 3 :=
        intervalIntegral.integral_mono_ae_restrict hab hAC.intervalIntegrable_deriv.abs
          intervalIntegrable_const hd
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  have hclosed : IsClosed {x : M |
      |aat K.flow 0 p x b - aat K.flow 0 p x a| ≤
        (2 * aat K.flow 0 p x β * β ^ 2 / α ^ 3) * (b - a)} := by
    apply isClosed_le
    · exact ((P.cvt p b hb).sub
        (P.cvt p a ha)).abs
    · exact (((continuous_const.mul (P.cvt p β hβ)).mul
        continuous_const).div_const _).mul continuous_const
  exact hclosed.closure_subset ((m7 (K.flow.metric 0)).dense_of_ae hae q)
theorem yAw
    {K : oz n M} (P : agf K)
    (p q : M) {α β a b : ℝ} (hα : 0 < α) (ha : a ∈ Icc α β) (hb : b ∈ Icc α β) :
    |aat K.flow 0 p q b - aat K.flow 0 p q a| ≤
      (2 * aat K.flow 0 p q β * β ^ 2 / α ^ 3) * |b - a| := by
  rcases le_total a b with hab | hba
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
      p3V P p q hα ha.1 hab hb.2
  · simpa only [abs_sub_comm] using
      (p3V P p q hα hb.1 hba ha.2).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hba)])
theorem yAc
    {K : oz n M} (P : agf K)
    (p q : M) {c α β a b : ℝ} (hc : 0 < c)
    (hα : 0 < α) (ha : a ∈ Icc α β) (hb : b ∈ Icc α β) :
    |aat K.flow 0 p q (c * b) - aat K.flow 0 p q (c * a)| ≤
      (2 * aat K.flow 0 p q (c * β) * β ^ 2 / α ^ 3) * |b - a| := by
  have h := P.yAw p q (mul_pos hc hα)
    ⟨mul_le_mul_of_nonneg_left ha.1 hc.le, mul_le_mul_of_nonneg_left ha.2 hc.le⟩
    ⟨mul_le_mul_of_nonneg_left hb.1 hc.le, mul_le_mul_of_nonneg_left hb.2 hc.le⟩
  have heq : (2 * aat K.flow 0 p q (c * β) * (c * β) ^ 2 / (c * α) ^ 3) *
      |c * b - c * a| =
      (2 * aat K.flow 0 p q (c * β) * β ^ 2 / α ^ 3) * |b - a| := by
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    field_simp
  exact h.trans_eq heq
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {K : oz n M}
theorem yAp (P : agf K)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ q ∂m7 (K.flow.metric (0 - τ)),
      aTL K.flow 0 (fun z ↦ aat K.flow 0 p z.1 z.2) τ q +
        (K.flow.connection (0 - τ)).aF q ≤
          3 * aat K.flow 0 p q τ / τ := by
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  have hreg : ∀ᵐ q ∂m7 (K.flow.metric (0 - τ)),
      (q, τ) ∈ D.ahS := ae_iff.mpr (D.iCj τ hτ (by linarith))
  filter_upwards [hreg] with q hq
  obtain ⟨r⟩ := D.dFY (q, τ) hq
  have hg := P.mcF r
  have heq := iCf r
  convert hg using 1
  unfold aTL
  simp only [mvfderiv, heq.mfderiv_eq]
  rfl
theorem yAq (P : agf K)
    (p : M) {τ : ℝ} (hτ : 0 < τ) {φ : M → ℝ}
    (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ q, 0 ≤ φ q) :
    (∫ q, aat K.flow 0 p q τ * (K.flow.connection (0 - τ)).laplacian φ q
      ∂m7 (K.flow.metric (0 - τ))) ≤
      ∫ q, φ q * ((aat K.flow 0 p q τ + (n : ℝ) / 2) / τ)
        ∂m7 (K.flow.metric (0 - τ)) := by
  let μ := m7 (K.flow.metric (0 - τ))
  let A := fun q ↦ aat K.flow 0 p q τ * (K.flow.connection (0 - τ)).laplacian φ q
  let B := fun q ↦ φ q * ((aat K.flow 0 p q τ + (n : ℝ) / 2) / τ)
  have hl := P.cvt p τ hτ
  have hA : Integrable A μ := by
    rw [show μ = (K.flow.metric (0 - τ)).e6 from
      auP _]
    exact (K.flow.connection (0 - τ)).glM
      hl hφ hφc
  have hB : Integrable B μ := by
    rw [show μ = (K.flow.metric (0 - τ)).e6 from
      auP _]
    exact (hφ.continuous.mul ((hl.add continuous_const).div_const τ)).integrable_of_hasCompactSupport
      hφc.mul_right
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  have hw := V.mcK p τ hτ (by linarith) φ hφ hφc hφ0
  have hpoint : ∀ᵐ q ∂μ,
      2 * (A q - B q) ≤ dVD K.flow 0 p τ φ q := by
    filter_upwards [P.yAp p hτ] with q hq
    have hR := ((Classical.choice P.structural).structural M K).ahx (0 - τ)
      (by linarith) q
    have hscalar : -2 * ((aat K.flow 0 p q τ + (n : ℝ) / 2) / τ) ≤
        -aTL K.flow 0
          (fun z ↦ aat K.flow 0 p z.1 z.2) τ q +
          (K.flow.connection (0 - τ)).aF q +
          (aat K.flow 0 p q τ - (n : ℝ)) / τ := by
      field_simp at hq ⊢
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hscalar (hφ0 q)
    dsimp only [A, B, dVD]
    nlinarith
  have hi := (integral_mono_ae ((hA.sub hB).const_mul 2) hw.2.1 hpoint).trans hw.2.2.2
  simp only [Pi.sub_apply] at hi
  rw [integral_const_mul, integral_sub hA hB] at hi
  change (∫ q, A q ∂μ) ≤ ∫ q, B q ∂μ
  linarith
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
private theorem yzV
    {K : oz n M} (A : mbX K)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (x y : M) :
    ∃ η : ℝ → M, Qh 𝓘(ℝ, ℝ) (𝓡 n) 1 η (Icc a b) ∧
      η a = x ∧ η b = y ∧
      b1W K.flow η a b ≤ ((K.flow.metric a).edist x y).toReal ^ 2 / (b - a) := by
  let g := K.flow.metric a
  let R := (g.edist x x).toReal + (g.edist x y).toReal + 1
  obtain ⟨γ, hγ, hγ0, hγ1, _, oM⟩ :=
    g.jmT (K.complete a (hab.le.trans hb)) x x y
      (show (g.edist x x).toReal ≤ R by
        dsimp [R]; linarith [ENNReal.toReal_nonneg (a := g.edist x y)])
      (show (g.edist x y).toReal ≤ R by
        dsimp [R]; linarith [ENNReal.toReal_nonneg (a := g.edist x x)])
  let δ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  let z : ℝ → ℝ := fun t => (t - a) / δ
  let η : ℝ → M := γ ∘ z
  have hz : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 z := by
    apply contMDiff_iff_contDiff.mpr
    dsimp only [z]
    fun_prop
  have hmap : MapsTo z (Icc a b) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hδ.le,
      (div_le_one hδ).mpr (sub_le_sub_right ht.2 a)⟩
  have hη : Qh 𝓘(ℝ, ℝ) (𝓡 n) 1 η (Icc a b) :=
    hγ.comp hz.contMDiffOn hmap
  have hηa : η a = x := by simp only [η, Function.comp_apply, z, sub_self, zero_div, hγ0]
  have hηb : η b = y := by
    simp only [η, Function.comp_apply, z, ← show δ = b - a from rfl, div_self hδ.ne', hγ1]
  refine ⟨η, hη, hηa, hηb, ?_⟩
  have lHv (t : ℝ) (ht : t ∈ Ioo a b) :
      g.inner (η t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1) = (g.edist x y).toReal ^ 2 / δ ^ 2 := by
    have hzt : z t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr ht.1) hδ,
        (div_lt_one hδ).mpr (sub_lt_sub_right ht.2 a)⟩
    have hγt := (hγ (z t) (Ioo_subset_Icc_self hzt)).contMDiffAt (Icc_mem_nhds hzt.1 hzt.2)
    have hzd : Qn z δ⁻¹ t := by
      simpa only [z, id_eq, one_div] using ((hasDerivAt_id t).sub_const a).div_const δ
    have aev : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1 =
        δ⁻¹ • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t) 1 := by
      rw [show η = γ ∘ z from rfl, mfderiv_comp_apply t
        (hγt.mdifferentiableAt one_ne_zero) (hz.mdifferentiable one_ne_zero t),
        mfderiv_eq_fderiv, hzd.hasFDerivAt.fderiv]
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t)) ((1 : ℝ) • δ⁻¹) =
        δ⁻¹ • (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t)) 1
      rw [one_smul, ← map_smul, smul_eq_mul, mul_one]
    rw [aev]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change δ⁻¹ * (δ⁻¹ * g.inner (γ (z t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t) 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t) 1)) = _
    rw [oM (z t) (Ioo_subset_Icc_self hzt)]
    field_simp
  have hint := Poincare.Geometry.bY.ad8.jLL
    K.flow hab (fun t ht => ht.2.trans hb) η hη
  calc
    b1W K.flow η a b ≤ ∫ _t in a..b, (g.edist x y).toReal ^ 2 / δ ^ 2 := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le hint intervalIntegrable_const
      intro t ht
      exact (A.gKR a t ht.1.le (ht.2.le.trans hb)
        (η t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1)).trans_eq (lHv t ht)
    _ = ((K.flow.metric a).edist x y).toReal ^ 2 / (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      change δ * ((g.edist x y).toReal ^ 2 / δ ^ 2) = (g.edist x y).toReal ^ 2 / δ
      field_simp
namespace agf
theorem yzW {K : oz n M}
    (P : agf K)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (x y : M) :
    (K.flow.connection a).aF x ≤ (K.flow.connection b).aF y *
      Real.exp (((K.flow.metric a).edist x y).toReal ^ 2 / (2 * (b - a))) := by
  obtain ⟨C⟩ := P.structural
  let A := C.structural M K
  obtain ⟨η, hη, hηa, hηb, zQ⟩ := yzV A hab hb x y
  have hi := P.cY1.lGN n M K.flow K.complete
    K.au2 K.p3J K.a6N
    a b hab hb η hη x y hηa hηb
  have fO : (K.flow.connection a).aF x ≤
      (K.flow.connection b).aF y * Real.exp (b1W K.flow η a b / 2) := by
    have hh := mul_le_mul_of_nonneg_right hi (Real.exp_pos (b1W K.flow η a b / 2)).le
    have he : Real.exp (-b1W K.flow η a b / 2) *
        Real.exp (b1W K.flow η a b / 2) = 1 := by
      rw [← Real.exp_add,
        show -b1W K.flow η a b / 2 + b1W K.flow η a b / 2 = 0 by ring,
        Real.exp_zero]
    simpa only [mul_assoc, he, mul_one] using hh
  apply fO.trans
  apply mul_le_mul_of_nonneg_left _ (A.ahx b hb y).le
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_right zQ (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [div_div, mul_comm (b - a) 2] using h
theorem mcw {K : oz n M}
    (P : agf K)
    {s t a b r : ℝ} (hs : s ≤ a) (ht : t ≤ a) (hab : a < b) (hb : b ≤ 0)
    (p x : M) (hx : x ∈ (K.flow.metric s).ball p r) :
    (K.flow.connection t).iQ x ≤
      (K.flow.connection b).aF p * Real.exp (r ^ 2 / (2 * (b - a))) := by
  obtain ⟨C⟩ := P.structural
  let A := C.structural M K
  let q := max s t
  have hqa : q ≤ a := max_le hs ht
  have hqb : q < b := hqa.trans_lt hab
  have hq0 : q ≤ 0 := hqb.le.trans hb
  have hdist : ((K.flow.metric q).edist x p).toReal ≤ r := by
    have hsm : (K.flow.metric s).edist p x < ENNReal.ofReal r := hx
    have hqm : (K.flow.metric q).edist p x < ENNReal.ofReal r :=
      (A.fph s q (le_max_left s t) hq0 p x).trans_lt hsm
    have hsym : (K.flow.metric q).edist x p = (K.flow.metric q).edist p x := by
      let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
        ⟨(K.flow.metric q).toRiemannianMetric⟩
      exact Manifold.riemannianEDist_comm
    rw [hsym]
    exact (ENNReal.toReal_lt_of_lt_ofReal hqm).le
  calc
    (K.flow.connection t).iQ x ≤ (K.flow.connection q).aF x :=
      A.bmQ t q (le_max_right s t) hq0 x
    _ ≤ (K.flow.connection b).aF p *
        Real.exp (((K.flow.metric q).edist x p).toReal ^ 2 / (2 * (b - q))) :=
      P.yzW hqb hb x p
    _ ≤ (K.flow.connection b).aF p * Real.exp (r ^ 2 / (2 * (b - a))) := by
      apply mul_le_mul_of_nonneg_left _ (A.ahx b hb p).le
      apply Real.exp_le_exp.mpr
      apply (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hdist 2) (by positivity : 0 ≤ 2 * (b - q))).trans
      exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)
end agf
namespace aUH
theorem mcw
    {K : oz n M} {τ : ℝ} (R : aUH K τ)
    (P : agf K)
    {s t a b r : ℝ} (hs : s ≤ a) (ht : t ≤ a) (hab : a < b) (hb : b < 0)
    (p x : M) (hx : x ∈ (R.flow.metric s).ball p r) :
    (R.flow.connection t).iQ x ≤
      (R.flow.connection b).aF p * Real.exp (r ^ 2 / (2 * (b - a))) := by
  let q := Real.sqrt (1 / τ)
  have hq : 0 < q := Real.sqrt_pos.mpr (one_div_pos.mpr R.ai5)
  have hq2 : q ^ 2 = 1 / τ := Real.sq_sqrt (one_div_pos.mpr R.ai5).le
  have hs0 : s < 0 := (hs.trans_lt hab).trans hb
  have ht0 : t < 0 := (ht.trans_lt hab).trans hb
  have hball : (K.flow.metric (τ * s)).ball p (r / q) = (R.flow.metric s).ball p r := by
    simpa only [q, mul_div_cancel₀ r hq.ne'] using (R.p3K s hs0 p (r / q)).symm
  have hbound := P.mcw
    (mul_le_mul_of_nonneg_left hs R.ai5.le)
    (mul_le_mul_of_nonneg_left ht R.ai5.le)
    (mul_lt_mul_of_pos_left hab R.ai5)
    (mul_neg_of_pos_of_neg R.ai5 hb).le p x (hball.symm ▸ hx)
  have hexp : (r / q) ^ 2 / (2 * (τ * b - τ * a)) = r ^ 2 / (2 * (b - a)) := by
    rw [div_pow, hq2, ← mul_sub]
    field_simp [R.ai5.ne', (sub_pos.mpr hab).ne']
  rw [hexp] at hbound
  rw [R.jZA t ht0 x, R.dDt b hb p]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbound R.ai5.le
end aUH
end PoincareMT
end
section
noncomputable section
open Set Filter
open Poincare.Geometry.Riemannian.akh
open scoped Topology Manifold ContDiff Bundle BigOperators InnerProductSpace
namespace PoincareMT
local instance : Bundle.RiemannianBundle
    (aiK : e8 → Type _) :=
  ⟨a6J.toRiemannianMetric⟩
theorem yI3
    {ε : ℝ} {B : abl} (hB : acF ε 0 B)
    {z : e8} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    {k : ℕ} (hk : k ≤ ⌊ε⁻¹⌋₊) :
    akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
      (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        B k (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) < ε ^ 2 := by
  obtain ⟨_, bound, hbound, nQ⟩ := hB
  apply lt_of_le_of_lt ?_ ((nQ z hz).trans_lt hbound)
  dsimp only [ah1]
  apply Finset.single_le_sum (f := fun j =>
    akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
      (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        B j (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)))
  · intro j _
    exact cl6 z.1 _ _
  · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)
theorem yI4
    {ε : ℝ} (hε : 0 < ε) (a1J : ε ≤ 1)
    {B : abl} (hB : acF ε 0 B)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹)
    (v : Fin 3 → aiK
      ((chartAt (Qa ℝ (Fin 2)) q).symm
        (chartAt (Qa ℝ (Fin 2)) q q), s)) :
    |c00
      (abt 0 (chartAt (Qa ℝ (Fin 2)) q)
        B 1 (chartAt (Qa ℝ (Fin 2)) q q, s))
      (ctJ q (chartAt (Qa ℝ (Fin 2)) q q, s)) v| ≤
      ε * ∏ r, ‖v r‖ := by
  let b := ctJ q (chartAt (Qa ℝ (Fin 2)) q q, s)
  let : FiniteDimensional ℝ (aiK
      ((chartAt (Qa ℝ (Fin 2)) q).symm
        (chartAt (Qa ℝ (Fin 2)) q q), s)) := Module.Finite.of_basis b
  have a99 : Matrix.of (fun i j => inner ℝ (b i) (b j)) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) := by
    ext i j
    simp only [Matrix.of_apply, b]
    rw [cgj, cgj]
    change a6J.inner _ _ _ = _
    exact dRn q _ i j
  apply fgM
    (c00
      (abt 0 (chartAt (Qa ℝ (Fin 2)) q)
        B 1 (chartAt (Qa ℝ (Fin 2)) q q, s)) b) b hε.le
  have hk : 1 ≤ ⌊ε⁻¹⌋₊ := (Nat.one_le_floor_iff _).mpr ((one_le_inv₀ hε).mpr a1J)
  have hnorm := yI3 hB (z := (q, s)) hs hk
  rw [a99]
  simpa only [dRo, akP,
    Matrix.of_apply, b, cgj] using hnorm.le
theorem yI5
    {ε : ℝ} {B : abl} (hB : acF ε 0 B)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹) (a : Fin 3 → Fin 3) :
    abt 0 (chartAt (Qa ℝ (Fin 2)) q)
      B 1 (0, s) a =
      fderiv ℝ (fun p => vh B
        (chartAt (Qa ℝ (Fin 2)) q) p (a 1) (a 2)) (0, s)
        (oK (a 0)) := by
  have hd : Qp ℝ (fun p => vh B
      (chartAt (Qa ℝ (Fin 2)) q) p (a 1) (a 2)) (0, s) := by
    apply ((hB.1 q (a 1) (a 2)).contDiffAt ?_).differentiableAt (by simp)
    rw [bfL]
    exact (isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (0, s) ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioo (-ε⁻¹) ε⁻¹ from
        ⟨mem_univ _, hs⟩)
  simp only [abt, awk,
    dBL, zero_mul, Finset.sum_const_zero, sub_zero]
  change (fderiv ℝ ((fun p => vh B
      (chartAt (Qa ℝ (Fin 2)) q) p (a 1) (a 2)) -
    (fun p => ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p
      (a 1) (a 2))) (0, s)) (oK (a 0)) = _
  rw [fderiv_sub hd ((a22 0 q (a 1) (a 2)).differentiable
    (by simp) (0, s)), esW]
  simp
theorem yI2
    {ε : ℝ} (hε : 0 < ε) (a1J : ε ≤ 1)
    {B : abl} (hB : acF ε 0 B)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-ε⁻¹) ε⁻¹) (i j k : Fin 3) :
    |fderiv ℝ (fun p => vh B
      (chartAt (Qa ℝ (Fin 2)) q) p j k) (0, s)
      (oK i)| ≤ 8 * ε := by
  let a : Fin 3 → Fin 3 := ![i, j, k]
  have h := yI4 hε a1J hB q hs
    (fun r => ctJ q
      (chartAt (Qa ℝ (Fin 2)) q q, s) (a r))
  simp +instances only [dRo, aLa] at h
  rw [yI5 hB q hs] at h
  change |fderiv ℝ (fun p => vh B
    (chartAt (Qa ℝ (Fin 2)) q) p j k) (0, s)
    (oK i)| ≤ _ at h
  have hprod : (∏ r : Fin 3, ‖ctJ q
      (chartAt (Qa ℝ (Fin 2)) q q, s) (a r)‖) ≤ 8 := by
    calc
      _ ≤ ∏ _r : Fin 3, (2 : ℝ) := Finset.prod_le_prod
        (fun r _ => norm_nonneg _)
        (fun r _ => d9.jBO q s (a r))
      _ = 8 := by norm_num
  exact h.trans (by nlinarith)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.cck
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance yGQ (D : d5 3) : Qm D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (K : ∀ k, oz 3 (C k).carrier) (p : ∀ k, (C k).carrier)
  {a b : ℝ}
def cvu (k : ℕ) (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    bY 3 (C k).carrier (Ioo a b) :=
  (K k).flow.translate (-1)
    (by rintro _ ⟨t, ht, rfl⟩; change t + -1 ≤ 0; linarith [ht.2])
    ordConnected_Ioo
    (by refine ⟨a / 2, ⟨?_, ?_⟩, b / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith)
noncomputable def beo (k : ℕ) (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    anZ 3 a b (C k) where
  base := p k
  flow := cvu C K k ha hb hb1
  e6 := (C k).cg9
    ((cvu C K k ha hb hb1).metric 0)
  dDG := fun _ _ => (1, 0)
  eSJ := fun _ _ => rfl
  dpn := fun _ _ => rfl
theorem fpw (k : ℕ) (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) (r : ℝ) :
    (beo C K p k ha hb hb1).azx r = ((K k).flow.metric (-1)).ball (p k) r := by
  simp only [anZ.azx, beo, cvu,
    bY.translate, d5.bXB, zero_add]
theorem mdu
    (k : ℕ) (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) (r : ℝ) :
    Qq (closure ((beo C K p k ha hb hb1).azx r)) := by
  rw [fpw C K p k ha hb hb1]
  exact ((K k).flow.metric (-1)).aLd
    ((K k).complete (-1) (by norm_num)) (p k) r
noncomputable def edO (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    auw 3 a b where
  carrier := C
  flow := fun k => beo C K p k ha hb hb1
variable (P : auG)
  {κ : ℝ} (hκ : 0 < κ) (aaS : ∀ k, (K k).kappa = κ)
  (adh : ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 ≤ B ∧
    ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (p k) r,
      |((K k).flow.connection t).iQ x| ≤ B)
include P hκ aaS adh in
theorem mdv (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ r κ' : ℝ, 0 < r ∧ 0 < κ' ∧ ∀ k,
      ENNReal.ofReal (κ' * r ^ 3) ≤ (beo C K p k ha hb hb1).c2e r := by
  obtain ⟨B, hB, hbound⟩ := adh 1 (by norm_num)
  let r : ℝ := (B + 1)⁻¹
  have hBp : 0 < B + 1 := by linarith
  have hr : 0 < r := inv_pos.mpr hBp
  have hr1 : r ≤ 1 := (inv_le_one₀ hBp).2 (by linarith)
  have hrB : B ≤ r⁻¹ ^ 2 := by dsimp [r]; rw [inv_inv]; nlinarith
  have atI := ENNReal.toReal_pos (edN 3).ne'
    (f0K 3)
  refine ⟨r, κ / (aO1 3).toReal, hr, div_pos hκ atI, ?_⟩
  intro k
  have hnc := (K k).asd r hr (-1) (by norm_num) (p k) r hr le_rfl (by
    intro t ht x hx
    have hx0 := P.dp9 (C k).carrier (K k) (-1) 0
      (by norm_num) le_rfl (p k) r hx
    have hx1 : x ∈ ((K k).flow.metric 0).ball (p k) 1 :=
      lt_of_lt_of_le hx0 (ENNReal.ofReal_le_ofReal hr1)
    exact (hbound k t (ht.2.trans (by norm_num)) x hx1).trans hrB)
  rw [aaS k] at hnc
  have hvol := gK6 (C k) ((K k).flow.metric (-1))
    (((K k).flow.metric (-1)).ball (p k) r) hκ hr hnc
  simpa only [anZ.c2e, anZ.azx, d5.bXB,
    beo, cvu, bY.translate, zero_add] using hvol
noncomputable def c3v (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    axa 3 a b where
  aTF := ⟨ha, hb⟩
  sequence := edO C K p ha hb hb1
  dTu := fun _ => rfl
  dpo := fun A _ => Eventually.of_forall fun k =>
    mdu C K p k ha hb hb1 A
  evx := by
    intro A hA I _ _ _ hI
    obtain ⟨B, hB, hbound⟩ := adh A hA
    refine ⟨B, hB, Eventually.of_forall ?_⟩
    intro k
    refine ⟨aNa.refl (beo C K p k ha hb hb1)
      (I ×ˢ (beo C K p k ha hb hb1).azx A), fun _ _ => rfl, hB, ?_⟩
    intro t ht x hx
    change x ∈ (beo C K p k ha hb hb1).azx A at hx
    rw [fpw C K p k ha hb hb1] at hx
    have hx0 := P.dp9 (C k).carrier (K k) (-1) 0
      (by norm_num) le_rfl (p k) A hx
    exact (le_abs_self _).trans (hbound k (t - 1) (by linarith [(hI ht).2]) x hx0)
  cmZ := by
    intro A hA
    obtain ⟨B, hB, hbound⟩ := adh A hA
    refine ⟨B, hB, Eventually.of_forall ?_⟩
    intro k
    dsimp only
    intro t₀ ht₀ t ht x hx
    have hx0 := P.dp9 (C k).carrier (K k) (t₀ - 1) 0
      (by linarith [ht₀.2]) le_rfl (p k) A hx
    exact (le_abs_self _).trans (hbound k (t - 1) (by linarith [ht.2]) x hx0)
  cSE := by
    obtain ⟨r, κ', hr, hκ', hvol⟩ := mdv C K p P hκ aaS adh ha hb hb1
    exact ⟨r, κ', hr, hκ', Eventually.of_forall hvol⟩
end PoincareMT.cck
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
namespace awl
variable {kappa a b : ℝ} (B : awl kappa)
local instance : Qb B.carrier.carrier := B.carrier.topologicalSpace
local instance : Qf B.carrier.carrier := B.carrier.measurableSpace
local instance : Qi B.carrier.carrier := B.carrier.borelSpace
local instance : Qd (Qa ℝ (Fin 3)) B.carrier.carrier :=
  B.carrier.chartedSpace
local instance : Qe (𝓡 3) ∞ B.carrier.carrier := B.carrier.isManifold
local instance : T2Space B.carrier.carrier := B.carrier.t2Space
local instance : T3Space B.carrier.carrier := B.carrier.t3Space
local instance : SecondCountableTopology B.carrier.carrier := B.carrier.abd
local instance : Qm B.carrier.carrier := B.connectedSpace
def cvu (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    bY 3 B.carrier.carrier (Ioo a b) :=
  B.flow.flow.translate (-1)
    (by rintro _ ⟨t, ht, rfl⟩; change t + -1 ≤ 0; linarith [ht.2])
    ordConnected_Ioo
    (by refine ⟨a / 2, ⟨?_, ?_⟩, b / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith)
noncomputable def beo (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    anZ 3 a b B.carrier where
  base := B.base
  flow := B.cvu ha hb hb1
  e6 := B.carrier.cg9
    ((B.cvu ha hb hb1).metric 0)
  dDG := fun _ _ ↦ (1, 0)
  eSJ := fun _ _ ↦ rfl
  dpn := fun _ _ ↦ rfl
theorem fpw (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) (r : ℝ) :
    (B.beo ha hb hb1).azx r = (B.flow.flow.metric (-1)).ball B.base r := by
  simp only [anZ.azx, beo, cvu,
    bY.translate, d5.bXB, zero_add]
theorem mdu
    (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) (r : ℝ) :
    Qq (closure ((B.beo ha hb hb1).azx r)) := by
  rw [B.fpw ha hb hb1]
  exact (B.flow.flow.metric (-1)).aLd
    (B.flow.complete (-1) (by norm_num)) B.base r
end awl
namespace ami
variable {kappa a b : ℝ} (S : ami kappa)
noncomputable def edO (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    auw 3 a b where
  carrier := fun k ↦ (S.term k).carrier
  flow := fun k ↦ (S.term k).beo ha hb hb1
theorem mdv
    (P : auG)
    (adh : bwv S)
    (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ ∀ k,
      ENNReal.ofReal (κ * r ^ 3) ≤ ((S.term k).beo ha hb hb1).c2e r := by
  obtain ⟨C, hC, hbound⟩ := adh 1 (by norm_num)
  let r : ℝ := (C + 1)⁻¹
  have hCp : 0 < C + 1 := by linarith
  have hr : 0 < r := inv_pos.mpr hCp
  have hr1 : r ≤ 1 := (inv_le_one₀ hCp).2 (by linarith)
  have hrC : C ≤ r⁻¹ ^ 2 := by dsimp [r]; rw [inv_inv]; nlinarith
  have atI := ENNReal.toReal_pos (edN 3).ne'
    (f0K 3)
  refine ⟨r, kappa / (aO1 3).toReal, hr,
    div_pos S.aqS atI, ?_⟩
  intro k
  let B := S.term k
  let Crr := B.carrier
  letI : Qb Crr.carrier := Crr.topologicalSpace
  letI : Qf Crr.carrier := Crr.measurableSpace
  letI : Qi Crr.carrier := Crr.borelSpace
  letI : Qd (Qa ℝ (Fin 3)) Crr.carrier := Crr.chartedSpace
  letI : Qe (𝓡 3) ∞ Crr.carrier := Crr.isManifold
  letI : T2Space Crr.carrier := Crr.t2Space
  letI : T3Space Crr.carrier := Crr.t3Space
  letI : SecondCountableTopology Crr.carrier := Crr.abd
  letI : Qm Crr.carrier := B.connectedSpace
  have hnc := B.flow.asd r hr (-1) (by norm_num) B.base r hr le_rfl (by
    intro t ht x hx
    have hx0 := P.dp9 Crr.carrier B.flow (-1) 0 (by norm_num) le_rfl B.base r hx
    have hx1 : x ∈ (B.flow.flow.metric 0).ball B.base 1 :=
      lt_of_lt_of_le hx0 (ENNReal.ofReal_le_ofReal hr1)
    exact (hbound k t (ht.2.trans (by norm_num)) x hx1).trans hrC)
  rw [B.dct] at hnc
  have hvol := gK6 Crr (B.flow.flow.metric (-1))
    ((B.flow.flow.metric (-1)).ball B.base r) S.aqS hr hnc
  simpa only [anZ.c2e, anZ.azx, d5.bXB,
    awl.beo, awl.cvu,
    bY.translate, zero_add] using hvol
noncomputable def c3v
    (P : auG)
    (adh : bwv S)
    (ha : a < 0) (hb : 0 < b) (hb1 : b ≤ 1) :
    axa 3 a b where
  aTF := ⟨ha, hb⟩
  sequence := S.edO ha hb hb1
  dTu := fun _ ↦ rfl
  dpo := fun A _ ↦ Eventually.of_forall fun k ↦
    (S.term k).mdu ha hb hb1 A
  evx := by
    intro A hA I _ _ _ hI
    obtain ⟨C, hC, hbound⟩ := adh A hA
    refine ⟨C, hC, Eventually.of_forall ?_⟩
    intro k
    let B := S.term k
    let Crr := B.carrier
    letI : Qb Crr.carrier := Crr.topologicalSpace
    letI : Qf Crr.carrier := Crr.measurableSpace
    letI : Qi Crr.carrier := Crr.borelSpace
    letI : Qd (Qa ℝ (Fin 3)) Crr.carrier := Crr.chartedSpace
    letI : Qe (𝓡 3) ∞ Crr.carrier := Crr.isManifold
    letI : T2Space Crr.carrier := Crr.t2Space
    letI : T3Space Crr.carrier := Crr.t3Space
    letI : SecondCountableTopology Crr.carrier := Crr.abd
    letI : Qm Crr.carrier := B.connectedSpace
    refine ⟨aNa.refl (B.beo ha hb hb1)
      (I ×ˢ (B.beo ha hb hb1).azx A), fun _ _ ↦ rfl, hC, ?_⟩
    intro t ht x hx
    change x ∈ (B.beo ha hb hb1).azx A at hx
    rw [B.fpw ha hb hb1] at hx
    have hx0 := P.dp9 Crr.carrier B.flow (-1) 0 (by norm_num) le_rfl B.base A hx
    exact (le_abs_self _).trans (hbound k (t - 1) (by linarith [(hI ht).2]) x hx0)
  cmZ := by
    intro A hA
    obtain ⟨C, hC, hbound⟩ := adh A hA
    refine ⟨C, hC, Eventually.of_forall ?_⟩
    intro k
    let B := S.term k
    let Crr := B.carrier
    letI : Qb Crr.carrier := Crr.topologicalSpace
    letI : Qf Crr.carrier := Crr.measurableSpace
    letI : Qi Crr.carrier := Crr.borelSpace
    letI : Qd (Qa ℝ (Fin 3)) Crr.carrier := Crr.chartedSpace
    letI : Qe (𝓡 3) ∞ Crr.carrier := Crr.isManifold
    letI : T2Space Crr.carrier := Crr.t2Space
    letI : T3Space Crr.carrier := Crr.t3Space
    letI : SecondCountableTopology Crr.carrier := Crr.abd
    letI : Qm Crr.carrier := B.connectedSpace
    dsimp only
    intro t₀ ht₀ t ht x hx
    have hx0 := P.dp9 Crr.carrier B.flow (t₀ - 1) 0
      (by linarith [ht₀.2]) le_rfl B.base A hx
    exact (le_abs_self _).trans (hbound k (t - 1) (by linarith [ht.2]) x hx0)
  cSE := by
    obtain ⟨r, κ, hr, hκ, hvol⟩ := S.mdv P adh ha hb hb1
    exact ⟨r, κ, hr, hκ, Eventually.of_forall hvol⟩
end ami
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
local instance : Qd n6 e8 :=
  prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
local instance : Qd (Qa ℝ (Fin 3)) e8 :=
  RiemannianMetric.aAN (n := 2) (M := aZ)
local instance : Qe (𝓡 3) ∞ e8 :=
  RiemannianMetric.aKB (n := 2) (M := aZ)
namespace bMS
variable {P : Type u} [Qb P]
  [Qd (Qa ℝ (Fin 3)) P] [Qe (𝓡 3) ∞ P]
  (B : bMS (P := P))
local instance : Qb B.surface := B.aFT
local instance : Qd (Qa ℝ (Fin 2)) B.surface := B.a0Z
local instance : Qe (𝓡 2) ∞ B.surface := B.a4F
local instance : Qd (Qa ℝ (Fin 3)) (B.surface × ℝ) := B.aUV
local instance : Qe (𝓡 3) ∞ (B.surface × ℝ) := B.aZ7
def iB6 :
    Diffeomorph (𝓡 3) (𝓡 3) e8 (B.surface × ℝ) ∞ :=
  aLm.symm.trans B.eyA
theorem yyI (z : e8)
    (v w : Qc (𝓡 3) z) :
    (B.bMR (-1)).inner (B.iB6 z)
      (mfderiv (𝓡 3) (𝓡 3) B.iB6 z v)
      (mfderiv (𝓡 3) (𝓡 3) B.iB6 z w) =
      aHr.inner z v w := by
  let c := aLm
  let e := B.iB6
  let d := B.eyA
  obtain ⟨z, rfl⟩ := c.surjective z
  have hsurj : Function.Surjective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c z) :=
    (c.mfderivToContinuousLinearEquiv (by simp) z).surjective
  obtain ⟨v, rfl⟩ := hsurj v
  obtain ⟨w, rfl⟩ := hsurj w
  have heq : e ∘ c = d := by
    funext q
    exact congrArg d (c.symm_apply_apply q)
  have hd (u : aiK z) :
      mfderiv (𝓡 3) (𝓡 3) e (c z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c z u) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) d z u := by
    have h := mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _)
      (c.contMDiff.mdifferentiable (by simp) _)
    rw [heq] at h
    exact (congrArg (fun f => f u) h).symm
  change (B.bMR (-1)).inner (e (c z))
    (mfderiv (𝓡 3) (𝓡 3) e (c z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c z v))
    (mfderiv (𝓡 3) (𝓡 3) e (c z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c z w)) = _
  erw [hd v, hd w]
  rw [show e (c z) = d z from congrFun heq z]
  rw [B.jZH (-1) (by norm_num)]
  convert (d73 z v w).symm using 1 <;>
    norm_num [ada] <;> rfl
variable [Qf (B.surface × ℝ)] [Qi (B.surface × ℝ)]
  [T3Space (B.surface × ℝ)]
theorem jZE (p : B.surface × ℝ) :
    (B.bMR (-1)).e6 ((B.bMR (-1)).ball p (1 / 4)) =
      ENNReal.ofReal fpi := by
  let e := B.iB6
  have hv := RiemannianMetric.fEX aHr
    (B.bMR (-1)) e
    (fun z v w => (B.yyI z v w).symm) (e.symm p) (1 / 4)
  rw [e.apply_symm_apply] at hv
  rw [← hv, yyJ (e.symm p) iB4]
  exact (ENNReal.ofReal_toReal
    (aHr.cF4 p25
      iB4 (1 / 4)).ne).symm
end bMS
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace bMS
variable {P : Type u} [Qb P]
  [Qd (Qa ℝ (Fin 3)) P] [Qe (𝓡 3) ∞ P]
theorem yyG (S : bMS (P := P)) :
    letI := S.aFT
    letI := S.a0Z
    letI := S.a4F
    letI := S.aUV
    letI := S.aZ7
    ∀ x y : S.surface × ℝ,
      edist (S.aEC x.1 : EuclideanSpace ℝ (Fin 3))
        (S.aEC y.1 : EuclideanSpace ℝ (Fin 3)) ≤
          (S.bMR (-1)).edist x y := by
  let := S.aFT
  let := S.a0Z
  let := S.a4F
  let := S.aUV
  let := S.aZ7
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let f : S.surface → EuclideanSpace ℝ (Fin 3) := fun x => (S.aEC x).1
  have hcoe : ContMDiff (𝓡 2) (𝓡 3) ∞
      ((↑) : aZ → EuclideanSpace ℝ (Fin 3)) := contMDiff_coe_sphere
  have hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f :=
    hcoe.comp S.aEC.contMDiff
  have hp : ContMDiff (𝓡 3) (𝓡 2) ∞ (Prod.fst : S.surface × ℝ → S.surface) :=
    contMDiff_fst.comp S.dVy
  have hF := hf.comp hp
  have hderiv (x : S.surface × ℝ) (v : TangentSpace (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (f ∘ Prod.fst) x v =
        mfderiv (𝓡 2) (𝓡 3) f x.1 (S.cKu x v) := by
    rw [mfderiv_comp_apply x (hf.mdifferentiable (by simp) x.1)
      (hp.mdifferentiable (by simp) x), S.f0A]
  intro x y
  have h := (S.bMR (-1)).bSm
    (RiemannianMetric.aFI 3) (hF.of_le (by simp)) (by norm_num : (0 : ℝ) < 1)
    (fun z v => ?_) x y
  · simpa only [RiemannianMetric.epf, ENNReal.ofReal_one,
      one_mul, Function.comp_apply] using h
  · rw [RiemannianMetric.a8E, hderiv,
      S.kNY_formula (-1) (by norm_num),
      S.gKS (-1) (by norm_num)]
    dsimp only [f]
    nlinarith [real_inner_self_nonneg (x := mfderiv (𝓡 2) (𝓡 3)
      (fun x : S.surface => (S.aEC x).1) z.1
      (S.cKu z v)), sq_nonneg (S.cTT z v)]
end bMS
namespace a3l
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {S : akq 3 M} {G : apL S}
theorem yyH (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    letI := q.product.aUV
    letI := q.product.aZ7
    ∀ p : q.product.surface × ℝ,
      InjOn q.quotient_map ((q.product.bMR (-1)).ball p (1 / 4)) := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.a0Z
  let := q.product.a4F
  let := q.product.aUV
  let := q.product.aZ7
  have hanti (z : q.product.surface × ℝ) :
      q.product.aEC (q.involution z).1 = -(q.product.aEC z.1) := by
    rcases q.p29 with h | ⟨c, h⟩
    · simp only [h, q.product.aEC.apply_symm_apply]
    · simp only [h, q.product.aEC.apply_symm_apply]
  intro p x hx y hy hxy
  rcases (q.iB5 x y).mp hxy with heq | heq
  · exact heq.symm
  have cQ (z : q.product.surface × ℝ)
      (hz : z ∈ (q.product.bMR (-1)).ball p (1 / 4)) :
      dist (q.product.aEC p.1 : EuclideanSpace ℝ (Fin 3))
        (q.product.aEC z.1 : EuclideanSpace ℝ (Fin 3)) < 1 / 4 := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp
    rw [← edist_dist]
    exact (q.product.yyG p z).trans_lt hz
  have hx' := cQ x hx
  have hy' := cQ y hy
  have lZ : dist (q.product.aEC x.1 : EuclideanSpace ℝ (Fin 3))
      (q.product.aEC y.1 : EuclideanSpace ℝ (Fin 3)) < 1 / 2 := by
    have adp := dist_triangle
      (q.product.aEC x.1 : EuclideanSpace ℝ (Fin 3))
      (q.product.aEC p.1 : EuclideanSpace ℝ (Fin 3))
      (q.product.aEC y.1 : EuclideanSpace ℝ (Fin 3))
    rw [dist_comm (q.product.aEC x.1 : EuclideanSpace ℝ (Fin 3))
      (q.product.aEC p.1 : EuclideanSpace ℝ (Fin 3))] at adp
    linarith
  have hnorm : ‖(q.product.aEC x.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      (q.product.aEC x.1).property
  have hdist : dist (q.product.aEC x.1 : EuclideanSpace ℝ (Fin 3))
      (q.product.aEC y.1 : EuclideanSpace ℝ (Fin 3)) = 2 := by
    rw [heq, hanti]
    change ‖(q.product.aEC x.1 : EuclideanSpace ℝ (Fin 3)) -
      -(q.product.aEC x.1 : EuclideanSpace ℝ (Fin 3))‖ = 2
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_two, hnorm]
    norm_num
  linarith
section Volume
variable (q : a3l G)
local instance : Qb q.cover := q.a4E
local instance : Qd (Qa ℝ (Fin 3)) q.cover := q.a61
local instance : Qe (𝓡 3) ∞ q.cover := q.a62
local instance : Qb q.product.surface := q.product.aFT
local instance : Qd (Qa ℝ (Fin 2)) q.product.surface :=
  q.product.a0Z
local instance : Qe (𝓡 2) ∞ q.product.surface := q.product.a4F
local instance : Qd (Qa ℝ (Fin 3)) (q.product.surface × ℝ) :=
  q.product.aUV
local instance : Qe (𝓡 3) ∞ (q.product.surface × ℝ) := q.product.aZ7
local instance : Qb q.aQD := q.bAN
local instance : Qd (Qa ℝ (Fin 3)) q.aQD := q.bF1
local instance : Qe (𝓡 3) ∞ q.aQD := q.bTy
local instance : T3Space q.product.surface :=
  q.product.aEC.toHomeomorph.isEmbedding.t3Space
local instance : SecondCountableTopology q.product.surface :=
  q.product.aEC.toHomeomorph.isEmbedding.secondCountableTopology
local instance : T3Space q.aQD :=
  (Classical.choose q.f0z).toHomeomorph.t3Space
variable [Qf (q.product.surface × ℝ)] [Qi (q.product.surface × ℝ)]
  [Qf q.aQD] [Qi q.aQD]
theorem yyF (p : q.product.surface × ℝ) :
    (q.product.bMR (-1)).e6
        ((q.product.bMR (-1)).ball p (1 / 4)) ≤
      (q.cgZ (-1)).e6
        ((q.cgZ (-1)).ball (q.quotient_map p) (1 / 4)) := by
  exact (q.product.bMR (-1)).tx5
    (q.cgZ (-1)) q.do7
    (q.eWA (-1) (by norm_num)) p (1 / 4)
    (q.yyH p)
end Volume
end a3l
end PoincareMT
end
section
open PoincareMT.bfX
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local instance (x : M) : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
  unfold TangentSpace
  infer_instance
theorem pdR
    (D : aO g) (hD : D.adt)
    (ab5 : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      ∀ c : ℝ, 1 < c → ∀ x : M,
        D.a4s hD x ∈ a1Q c) :
    ∀ x, ∀ v w : TangentSpace (𝓡 3) x,
      D.e4 x v w = (D.aF x / 3) * g.inner x v w := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x
  let A := (aei.a7F.symm (D.a4s hD x)).toLinearMap
  have hn : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  obtain ⟨r, hr, hA⟩ := yze
    (E := TangentSpace (𝓡 3) x) hn
    (A := A) (fun c hc => ab5 c hc x)
  have hT : D.a4s hD x = aei.bOI A := by
    exact (aei.a7F.apply_symm_apply _).symm
  have heval (v w : TangentSpace (𝓡 3) x) :
      (D.aF x / 2) * g.inner x v w - D.e4 x v w = r * g.inner x v w := by
    have h := congrArg (fun T : aei (TangentSpace (𝓡 3) x) 2 => T ![v, w]) hT
    rw [D.cJR, hA, aei.hN7] at h
    change (D.aF x / 2) * g.inner x v w - D.e4 x v w =
      g.inner x v (r • w) at h
    simpa only [map_smul, smul_eq_mul] using h
  have htrace : D.aF x = 3 * (D.aF x / 2 - r) := by
    change (∑ i, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = _
    have he (i) : D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i) =
        D.aF x / 2 - r := by
      have h := heval (g.orthonormalBasis x i) (g.orthonormalBasis x i)
      have hi : g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1 :=
        (g.orthonormalBasis x).inner_eq_ite i i |>.trans (if_pos rfl)
      rw [hi] at h
      linarith
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hn, nsmul_eq_mul]
    norm_num
  intro v w
  have aDn : r = D.aF x / 6 := by linarith
  rw [aDn] at heval
  nlinarith [heval v w]
theorem pdS
    [Qm M]
    (D : aO g) (hD : D.adt)
    (hop : ∀ x, D.aaO x)
    (aBm : ∃ x, D.iQ x ≠ 0)
    (eWD : ∀ x, ∀ v w : Qc (𝓡 3) x,
      D.e4 x v w = (D.aF x / 3) * g.inner x v w) :
    cSt D := by
  obtain ⟨R, hconst⟩ := Poincare.Manifold.gky
    (fun x => (D.atH x).mdifferentiableAt (by simp))
    (D.p3o hD eWD)
  obtain ⟨p, hp⟩ := aBm
  have hRp : 0 < D.aF p :=
    (lt_of_le_of_ne (show 0 ≤ D.iQ p from Real.sqrt_nonneg _) hp.symm).trans_le
      (D.cq0 hD p (hop p))
  have mo (x : M) : 0 < D.aF x := by
    rw [hconst x, ← hconst p]
    exact hRp
  obtain ⟨c, hc, hsec⟩ :=
    D.p3p hD eWD mo
  refine ⟨c, hc, fun x u v => ?_⟩
  exact D.g7y x c
    (D.cOk x c (hsec x)) u v
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yxj {J : Set ℝ} (F : bY n M J)
    (hJ : Qq J) (hcompact : Qq (univ : Set M)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ J, ∀ x : M, (F.connection t).z6 x ≤ D ^ 2 := by
  obtain ⟨C, hC⟩ := (hJ.prod hcompact).exists_bound_of_continuousOn
    (M04.dMY F)
  refine ⟨max C 1, le_trans zero_le_one (le_max_right _ _), ?_⟩
  intro t ht x
  have hnorm : (F.connection t).z6 x ≤ max C 1 :=
    (le_abs_self _).trans ((hC (t, x) ⟨ht, mem_univ x⟩).trans (le_max_left _ _))
  have abo : 1 ≤ max C 1 := le_max_right _ _
  nlinarith
theorem yxk {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b)) (hcompact : Qq (univ : Set M))
    (bb3 : ∀ t ∈ Icc a b, (F.connection t).adt)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f) :
    ∀ t ∈ Icc a b,
      Integrable (bKW (F.connection t) f) volume ∧
      Qu (fun s => aGY (F.metric s) f)
        (-(∫ z : aW, bKW (F.connection t) f z ∂volume))
        (Icc a b) t := by
  obtain ⟨D, hD, hnorm⟩ := yxj F isCompact_Icc hcompact
  have h := nRL hab F bb3 D hD hnorm f hf
  exact fun t ht => ⟨h.e4_trace_integrable t ht, h.variation t ht⟩
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem f0w (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f)
    (hc : bEF g f) (z : aW) :
    a3S g f z = bpe g f (aeJ z) *
      (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  have h := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G 0 0)
    (jZx g f hf hc z)
  simp only [Matrix.diagonal_apply_eq] at h
  rw [← h]
  unfold xZ
  rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
    (bds.mdifferentiable (by simp) _)]
  change g.inner _ (mfderiv (𝓡 2) (𝓡 n) f _
    (mfderiv (𝓡 2) (𝓡 2) aeJ z (EuclideanSpace.basisFun (Fin 2) ℝ 0)))
    (mfderiv (𝓡 2) (𝓡 n) f _
      (mfderiv (𝓡 2) (𝓡 2) aeJ z (EuclideanSpace.basisFun (Fin 2) ℝ 0))) = _
  rw [mbU g f hc, d3w]
  simp
theorem yxw (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) ∞ f)
    (hc : bEF g f) :
    aGY g f = ∫ p, bpe g f p
      ∂auC.e6 := by
  rw [g8I _ (fpf g f hf hc).continuous]
  unfold aGY
  apply integral_congr_ae
  exact Filter.Eventually.of_forall
    (f0w g f (hf.of_le (by simp)) hc)
theorem yxu (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) ∞ f)
    (hc : bEF g f) :
    Integrable (bpe g f) auC.e6 :=
  (fpf g f hf hc).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem yxy (g : RiemannianMetric n M)
    (f : aZ → M) (hc : bEF g f)
    (hb : (dka (n := n) f).Finite) :
    ∀ᵐ p ∂auC.e6, 0 < bpe g f p := by
  let : NullSingletonClass auC.e6 :=
    ⟨kMV⟩
  have aag := hb.measure_zero (μ := auC.e6)
  have hae : ∀ᵐ p ∂auC.e6,
      p ∉ dka (n := n) f := by
    rw [ae_iff]
    simp only [not_not]
    exact aag
  filter_upwards [hae] with p hp
  exact lt_of_le_of_ne (mbT g f p)
    (Ne.symm fun h => hp ((yxN g f hc p).mp h))
end PoincareMT
end
section
open MeasureTheory Filter
open scoped Manifold ContDiff
namespace PoincareMT
theorem yxx
    (D : aO auC) {q k : aZ → ℝ}
    (hq : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ q) (hnonneg : ∀ p, 0 ≤ q p)
    (hpos : ∀ᵐ p ∂auC.e6, 0 < q p)
    (hk : Integrable k auC.e6)
    (hreg : ∀ p, 0 < q p →
      M04.aOX auC q p / q p + 2 * q p -
        2 * q p * k p ≤ D.laplacian q p) :
    4 * Real.pi ≤ ∫ p, k p ∂auC.e6 := by
  rw [← jhj]
  apply q6.sOH hq.continuous.aemeasurable hpos hk
  intro ε he
  let r : aZ → ℝ := fun p => q p / (q p + ε)
  have hden (p : aZ) : 0 < q p + ε :=
    add_pos_of_nonneg_of_pos (hnonneg p) he
  have hr : Qt r := hq.continuous.div (hq.continuous.add continuous_const)
    (fun p => (hden p).ne')
  have hr0 (p : aZ) : 0 ≤ r p := div_nonneg (hnonneg p) (hden p).le
  have hr1 (p : aZ) : r p ≤ 1 :=
    (div_le_one (hden p)).mpr (le_add_of_nonneg_right he.le)
  have hri : Integrable r auC.e6 :=
    hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hki : Integrable (fun p => r p * k p) auC.e6 :=
    hk.bdd_mul hr.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (hr0 p)]
      exact hr1 p)
  have hlog : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => Real.log (q p + ε)) := by
    intro p
    exact (Real.contDiffAt_log.mpr (hden p).ne').contMDiffAt.comp p
      ((hq p).add contMDiffAt_const)
  obtain ⟨hLi, hL0⟩ := yxL D _ hlog
  have hi := integral_mono ((hri.const_mul 2).sub (hki.const_mul 2)) hLi
    (fun p => show 2 * r p - 2 * (r p * k p) ≤
      D.laplacian (fun y => Real.log (q y + ε)) p from by
        convert! q6.sP5 D hq hnonneg hreg he p using 1
        dsimp [r]
        ring)
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hri.const_mul 2) (hki.const_mul 2),
    integral_const_mul, integral_const_mul, hL0] at hi
  change (∫ p, r p ∂auC.e6) ≤
    ∫ p, r p * k p ∂auC.e6
  linarith
end PoincareMT
end
section
open Set Filter VectorField
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
theorem fEg (z : aW) :
    (mfderiv (𝓡 2) (𝓡 2) aeJ z).IsInvertible := by
  have he : arU.symm.MDifferentiable (𝓡 2) (𝓡 2) := by
    constructor
    · rw [cOB]
      exact (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞)).mdifferentiableOn (by simp)
    · rw [cOB]
      exact (contMDiffOn_chart (I := 𝓡 2) (n := ∞)).mdifferentiableOn (by simp)
  exact ⟨he.mfderiv (by simp [arU] : z ∈ arU.symm.source), rfl⟩
theorem yxY (D : aO auC)
    {f : aZ → ℝ} (z : aW)
    (hf : Qy (𝓡 2) 𝓘(ℝ, ℝ) f (aeJ z)) (i : Fin 2) :
    (16 / (‖z‖ ^ 2 + 4) ^ 2) *
        WithLp.ofLp (mpullback (𝓡 2) (𝓡 2) aeJ (D.gradient f) z) i =
      fderiv ℝ (f ∘ aeJ) z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  let X := mpullback (𝓡 2) (𝓡 2) aeJ (D.gradient f) z
  let v := EuclideanSpace.basisFun (Fin 2) ℝ i
  have hi := fEg z
  have hinner : auC.inner (aeJ z)
      (mfderiv (𝓡 2) (𝓡 2) aeJ z X)
      (mfderiv (𝓡 2) (𝓡 2) aeJ z v) =
      (16 / (‖z‖ ^ 2 + 4) ^ 2) * WithLp.ofLp X i := by
    rw [d3L, d3w]
    simp [v, EuclideanSpace.inner_single_right]
  have hchain := congrArg (fun L => L v) (mvfderiv_comp z hf
    (bds.mdifferentiable (by simp) z))
  calc
    _ = auC.inner (aeJ z)
        (D.gradient f (aeJ z))
        (mfderiv (𝓡 2) (𝓡 2) aeJ z v) := by
      rw [← hinner]
      exact congrArg (fun W => auC.inner (aeJ z) W
        (mfderiv (𝓡 2) (𝓡 2) aeJ z v)) (hi.self_apply_inverse _)
    _ = mvfderiv (𝓡 2) f (aeJ z)
        (mfderiv (𝓡 2) (𝓡 2) aeJ z v) := D.aha _ _ _
    _ = mvfderiv (𝓡 2) (f ∘ aeJ) z v := hchain.symm
    _ = _ := by rw [mvfderiv, mfderiv_eq_fderiv]; rfl
theorem yxO (D : aO auC)
    {f : aZ → ℝ} (z : aW)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f (aeJ z)) :
    (16 / (‖z‖ ^ 2 + 4) ^ 2) * D.laplacian f (aeJ z) =
      ∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ (f ∘ aeJ) y
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  have h := D.e9Q arU.symm
    (by rw [cOB]; exact contMDiffOn_chart_symm)
    (by rw [cOB]; exact contMDiffOn_chart)
    (by simp [arU] : z ∈ arU.symm.source) hf
  change auC.zR aeJ z *
    D.laplacian f (aeJ z) =
    ∑ i : Fin 2, fderiv ℝ (fun y =>
      auC.zR aeJ y *
        WithLp.ofLp (mpullback (𝓡 2) (𝓡 2) aeJ (D.gradient f) y) i) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) at h
  rw [mbW] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have hfe := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have heq : (fun y => auC.zR aeJ y *
      WithLp.ofLp (mpullback (𝓡 2) (𝓡 2) aeJ (D.gradient f) y) i) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ (f ∘ aeJ) y
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    filter_upwards [bds.continuous.continuousAt.eventually hfe]
      with y hy
    rw [mbW]
    exact yxY D y (hy.mdifferentiableAt (by simp)) i
  rw [heq.fderiv_eq]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
theorem yNN
    {M : Type u} [Qb M] [T2Space M] [T3Space M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M]
    [Qf M] [Qi M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {U : Set M} (hU : IsOpen U)
    (h : U ≃ₜ Qa ℝ (Fin 3))
    (hS : N.lK ⊆ U) :
    ∃ A : Set M,
      IsOpen A ∧ Qq (closure A) ∧ closure A ⊆ U ∧
      frontier A = N.lK ∧
      (N.region (-N.epsilon⁻¹) 0 ⊆ A ∨
        N.region 0 N.epsilon⁻¹ ⊆ A) := by
  classical
  let : Qm aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  have oQ : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  obtain ⟨r, hr, ad6⟩ := N.jEa
    (s := 0) ⟨neg_lt_zero.mpr oQ, oQ⟩ U hU (by
      intro q
      apply hS
      rw [N.amF]
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  have cgE (q : aZ) (t : ℝ) (ht : |t| < r) :
      t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
        N.cO (q, t) ∈ U := by
    simpa only [zero_add] using ad6 q t ht
  let D : Set e8 := univ ×ˢ Ioo (-r) r
  have hD : D ⊆ N.aMz.source := by
    intro z hz
    exact ⟨mem_univ _, (cgE z.1 z.2 (abs_lt.mpr hz.2)).1⟩
  let V : Set M := N.cO '' D
  have hV : IsOpen V :=
    N.aMz.isOpen_image_of_subset_source
      (isOpen_univ.prod isOpen_Ioo) hD
  have hVU : V ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact (cgE z.1 z.2 (abs_lt.mpr hz.2)).2
  let eD : (aZ × Ioo (-r) r) ≃ₜ D :=
    ((Homeomorph.Set.univ aZ).symm.prodCongr
      (Homeomorph.refl (Ioo (-r) r))).trans
        (Homeomorph.Set.prod (univ : Set aZ) (Ioo (-r) r)).symm
  let eM : (aZ × Ioo (-r) r) ≃ₜ V :=
    eD.trans (N.aMz.homeomorphOfImageSubsetSource hD rfl)
  let fU : aZ × Ioo (-r) r → U :=
    fun z => ⟨(eM z : M), hVU (eM z).property⟩
  have yNO : Qt fU :=
    (continuous_subtype_val.comp eM.continuous).subtype_mk _
  have yNP : IsOpenMap fU :=
    (hV.isOpenMap_subtype_val.comp eM.isOpenMap).subtype_mk _
  have yNQ : Function.Injective fU := by
    intro z w hzw
    apply eM.injective
    apply Subtype.ext
    exact congrArg (fun x : U => (x : M)) hzw
  let f : aZ × Ioo (-r) r → Qa ℝ (Fin 3) := h ∘ fU
  have hf : Topology.IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (h.continuous.comp yNO) (h.injective.comp yNQ) (h.isOpenMap.comp yNP)
  let e : (aZ × Ioo (-r) r) ≃ₜ range f := hf.isEmbedding.toHomeomorph
  let j : Qa ℝ (Fin 3) → M := fun z => (h.symm z : M)
  have hjc : Qt j := continuous_subtype_val.comp h.symm.continuous
  have hji : Function.Injective j := Subtype.val_injective.comp h.symm.injective
  have hjo : IsOpenMap j := hU.isOpenMap_subtype_val.comp h.symm.isOpenMap
  have b52 (z : aZ × Ioo (-r) r) :
      j (e z : Qa ℝ (Fin 3)) = N.cO (z.1, (z.2 : ℝ)) := by
    change (h.symm (h (fU z)) : M) = _
    rw [h.symm_apply_apply]
    rfl
  let S : Set (Qa ℝ (Fin 3)) :=
    range (fun q : aZ =>
      (e (q, ⟨0, neg_lt_zero.mpr hr, hr⟩) : Qa ℝ (Fin 3)))
  have hSc : Qq S := isCompact_range
    ((continuous_subtype_val.comp e.continuous).comp
      (continuous_id.prodMk continuous_const))
  have hjS : j '' S = N.lK := by
    rw [N.amF]
    ext x
    constructor
    · rintro ⟨z, ⟨q, rfl⟩, rfl⟩
      rw [b52]
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨e (q, ⟨0, neg_lt_zero.mpr hr, hr⟩), ⟨q, rfl⟩, b52 _⟩
  obtain ⟨A₀, B₀, hA₀, hB₀, _hAc, _hBc, hdisj, hcover,
    yNR, yNS, hneg, hpos⟩ :=
    Poincare.Topology.fkq hr hf.isOpen_range e
  have hbounded :=
    Poincare.Topology.ioj
      hSc hA₀ hB₀ hdisj hcover
  obtain ⟨C, hCopen, hCc, bao, iDh⟩ :
      ∃ C : Set (Qa ℝ (Fin 3)),
        IsOpen C ∧ Qq (closure C) ∧ frontier C = S ∧
        ((fun z => (e z : Qa ℝ (Fin 3))) ''
            {z | (z.2 : ℝ) < 0} ⊆ C ∨
          (fun z => (e z : Qa ℝ (Fin 3))) ''
            {z | 0 < (z.2 : ℝ)} ⊆ C) := by
    rcases hbounded with ⟨hAb, _⟩ | ⟨hBb, _⟩
    · exact ⟨A₀, hA₀, hAb.isCompact_closure, yNR, Or.inl hneg⟩
    · exact ⟨B₀, hB₀, hBb.isCompact_closure, yNS, Or.inr hpos⟩
  let A : Set M := j '' C
  have hA : IsOpen A := hjo C hCopen
  have hclosure : j '' closure C = closure A :=
    image_closure_of_isCompact hCc hjc.continuousOn
  have hAc : Qq (closure A) := hclosure ▸ hCc.image hjc
  have hAU : closure A ⊆ U := by
    rw [← hclosure]
    rintro x ⟨z, _, rfl⟩
    exact (h.symm z).property
  have hpre : j ⁻¹' frontier A = frontier C := by
    rw [hjo.preimage_frontier_eq_frontier_preimage hjc,
      show j ⁻¹' A = C from preimage_image_eq C hji]
  have cW : frontier A = N.lK := by
    rw [← hjS, ← bao]
    apply Subset.antisymm
    · intro x hx
      have hxU : x ∈ U := hAU (frontier_subset_closure hx)
      let z := h ⟨x, hxU⟩
      have hz : j z = x := by
        change (h.symm (h ⟨x, hxU⟩) : M) = x
        rw [h.symm_apply_apply]
      refine ⟨z, ?_, hz⟩
      rw [← hpre]
      change j z ∈ frontier A
      rwa [hz]
    · rintro x ⟨z, hz, rfl⟩
      exact show z ∈ j ⁻¹' frontier A from hpre.symm ▸ hz
  refine ⟨A, hA, hAc, hAU, cW, ?_⟩
  let q : aZ := Classical.choice (inferInstance : Nonempty aZ)
  rcases iDh with abH | mo
  · left
    have hconn : IsPreconnected (N.region (-N.epsilon⁻¹) 0) := by
      rw [← N.gDr]
      exact (Poincare.Topology.gxY oQ N.coordinate).isPreconnected
    have kO : Disjoint (N.region (-N.epsilon⁻¹) 0) (frontier A) := by
      rw [cW]
      exact (N.ca3 _ _ (Or.inl le_rfl)).symm
    let z : aZ × Ioo (-r) r :=
      (q, ⟨-r / 2, by constructor <;> linarith⟩)
    have bLR : (z.2 : ℝ) < 0 := by dsimp only [z]; linarith
    have hzD : (z.1, (z.2 : ℝ)) ∈ N.acG := hD (eD z).property
    have eWb : N.cO (z.1, (z.2 : ℝ)) ∈
        N.region (-N.epsilon⁻¹) 0 := by
      refine ⟨N.acj hzD, ?_, ?_⟩
      · rw [N.aib hzD]
        exact hzD.2.1
      · rw [N.aib hzD]
        exact bLR
    have hzA : N.cO (z.1, (z.2 : ℝ)) ∈ A := by
      rw [← b52 z]
      exact ⟨e z, abH ⟨z, bLR, rfl⟩, rfl⟩
    have nZ : (N.region (-N.epsilon⁻¹) 0 ∩ interior A).Nonempty := by
      rw [hA.interior_eq]
      exact ⟨_, eWb, hzA⟩
    simpa only [hA.interior_eq] using
      Poincare.Topology.beV hconn kO nZ
  · right
    have hconn : IsPreconnected (N.region 0 N.epsilon⁻¹) := by
      rw [← N.gDs]
      exact (Poincare.Topology.gxZ oQ N.coordinate).isPreconnected
    have kO : Disjoint (N.region 0 N.epsilon⁻¹) (frontier A) := by
      rw [cW]
      exact (N.ca3 _ _ (Or.inr le_rfl)).symm
    let z : aZ × Ioo (-r) r :=
      (q, ⟨r / 2, by constructor <;> linarith⟩)
    have hzpos : 0 < (z.2 : ℝ) := by dsimp only [z]; linarith
    have hzD : (z.1, (z.2 : ℝ)) ∈ N.acG := hD (eD z).property
    have eWb : N.cO (z.1, (z.2 : ℝ)) ∈
        N.region 0 N.epsilon⁻¹ := by
      refine ⟨N.acj hzD, ?_, ?_⟩
      · rw [N.aib hzD]
        exact hzpos
      · rw [N.aib hzD]
        exact hzD.2.2
    have hzA : N.cO (z.1, (z.2 : ℝ)) ∈ A := by
      rw [← b52 z]
      exact ⟨e z, mo ⟨z, hzpos, rfl⟩, rfl⟩
    have nZ : (N.region 0 N.epsilon⁻¹ ∩ interior A).Nonempty := by
      rw [hA.interior_eq]
      exact ⟨_, eWb, hzA⟩
    simpa only [hA.interior_eq] using
      Poincare.Topology.beV hconn kO nZ
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.M30
theorem yRM
    {n : ℕ} {M : Type u} {N : Type v}
    [Qb M] [T3Space M] [Qb N] [T3Space N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    [Nonempty M] [Qv N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (hg : mC g) (hh : mC h)
    (f : M → N) (hf : Qg (𝓡 n) (𝓡 n) ∞ f)
    (d7 : ∀ x, ∀ a b : Qc (𝓡 n) x,
      h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x a)
        (mfderiv (𝓡 n) (𝓡 n) f x b) = g.inner x a b) :
    Function.Surjective f := by
  classical
  let p : M := Classical.choice inferInstance
  intro y
  obtain ⟨ε, hε, η, hη, hη0, hη1, _⟩ :=
    h.bzJ hh (f p) y
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  let w := deriv (fun t => extChartAt (𝓡 n) (f p) (η t)) 0
  have hηv : Qn (fun t => extChartAt (𝓡 n) (f p) (η t)) w 0 :=
    (hη.aQV h0 (f p) (by
      rw [hη0]
      exact mem_extChartAt_source (f p))).1
  obtain ⟨v, hv⟩ := (g.aXJ h p (d7 p)).2 w
  obtain ⟨γ, hγ, hγ0, jU⟩ := g.g9a hg p v
  have hs := RiemannianMetric.gnR hγ
  have oC : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 = v := by
    have hp : γ 0 ∈ (chartAt (Qa ℝ (Fin n)) p).source := by
      rw [hγ0]
      exact mem_chart_source _ p
    have heq := congrArg (fun L => L 1) (mfderiv_comp 0
      ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hp).mdifferentiableAt (by simp))
      ((hs 0).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    change deriv (fun t => extChartAt (𝓡 n) p (γ t)) 0 =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) at heq
    rw [jU.deriv, hγ0, mfderiv_extChartAt_self] at heq
    exact heq.symm
  have hθ : h.og (f ∘ γ) univ :=
    RiemannianMetric.og.gly isOpen_univ
      hf.contMDiffOn (fun x _ a b => (d7 x a b).symm) hγ
      (fun _ _ => mem_univ _)
  have hθ0 : (f ∘ γ) 0 = f p := by simp only [Function.comp_apply, hγ0]
  have yRN : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ γ) 0 1 = w := by
    have heq := mfderiv_comp_apply 0 ((hf _).mdifferentiableAt (by simp))
      ((hs 0).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [oC, hγ0, hv] at heq
    exact heq
  have hθv := (hθ.aQV (mem_univ 0) (f p) (by
    rw [hθ0]
    exact mem_extChartAt_source (f p))).1
  have hθs := RiemannianMetric.gnR hθ
  have lC : (f ∘ γ) 0 ∈ (chartAt (Qa ℝ (Fin n)) (f p)).source := by
    rw [hθ0]
    exact mem_chart_source _ (f p)
  have heq := congrArg (fun L => L 1) (mfderiv_comp 0
    ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) lC).mdifferentiableAt (by simp))
    ((hθs 0).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun t => extChartAt (𝓡 n) (f p) ((f ∘ γ) t)) 0 =
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (f p)) ((f ∘ γ) 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ γ) 0 1) at heq
  rw [hθ0, mfderiv_extChartAt_self] at heq
  change deriv (fun t => extChartAt (𝓡 n) (f p) ((f ∘ γ) t)) 0 =
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ γ) 0 1 at heq
  rw [heq, yRN] at hθv
  have j6 := RiemannianMetric.eKp
    (fun t _ => hθ t (mem_univ t))
    (fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
      hη t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hθ0 hη0 hθv hηv
  exact ⟨γ 1, j6.trans hη1⟩
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
private theorem qam {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (q : M) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ULift.{u} M) :=
      Poincare.Manifold.aMS _ M
    (extChartAt (𝓡 n) (ULift.up.{u} q)).target = (extChartAt (𝓡 n) q).target := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ULift.{u} M) :=
    Poincare.Manifold.aMS _ M
  have lC : (chartAt (EuclideanSpace ℝ (Fin n)) (ULift.up.{u} q)).target =
      (chartAt (EuclideanSpace ℝ (Fin n)) q).target := by
    change ((Homeomorph.ulift : ULift.{u} M ≃ₜ M).toOpenPartialHomeomorph.trans
      (chartAt (EuclideanSpace ℝ (Fin n)) q)).target = _
    simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      preimage_univ, inter_univ]
  rw [extChartAt_target, extChartAt_target, lC]
private theorem qan {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (q : M) (y : EuclideanSpace ℝ (Fin n)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ULift.{u} M) :=
      Poincare.Manifold.aMS _ M
    (extChartAt (𝓡 n) (ULift.up.{u} q)).symm y =
      ULift.up.{u} ((extChartAt (𝓡 n) q).symm y) := by
  rfl
private theorem qao {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (q : M) (y : EuclideanSpace ℝ (Fin n))
    (hy : y ∈ (extChartAt (𝓡 n) q).target) (v : EuclideanSpace ℝ (Fin n)) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ULift.{u} M) :=
      Poincare.Manifold.aMS _ M
    letI : IsManifold (𝓡 n) ∞ (ULift.{u} M) :=
      Poincare.Manifold.aTa (𝓡 n) M
    mfderiv (𝓡 n) (𝓡 n) (ULift.down : ULift.{u} M → M)
        ((extChartAt (𝓡 n) (ULift.up.{u} q)).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (ULift.up.{u} q)).symm y v) =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm y v := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ULift.{u} M) :=
    Poincare.Manifold.aMS _ M
  let : IsManifold (𝓡 n) ∞ (ULift.{u} M) :=
    Poincare.Manifold.aTa (𝓡 n) M
  have hy' : y ∈ (extChartAt (𝓡 n) (ULift.up.{u} q)).target := by
    rw [qam]
    exact hy
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞)
    (ULift.up.{u} q) hy').contMDiffAt (extChartAt_target_mem_nhds' hy')
  have hd : MDifferentiable (𝓡 n) (𝓡 n) (ULift.down : ULift.{u} M → M) :=
    (Poincare.Manifold.bdh (𝓡 n) M).contMDiff.mdifferentiable (by simp)
  have hfun : (ULift.down : ULift.{u} M → M) ∘
      (extChartAt (𝓡 n) (ULift.up.{u} q)).symm = (extChartAt (𝓡 n) q).symm := by
    funext z
    rw [Function.comp_apply, qan]
  have h := mfderiv_comp_apply y (hd _) (hc.mdifferentiableAt (by simp)) v
  rw [hfun] at h
  exact h.symm
theorem qal {n : ℕ}
    (C : d5.{0} n) (q : C.carrier)
    (B : ∀ _t : ℝ, ∀ x : C.carrier, C.tangent x → C.tangent x → ℝ)
    (J : Set ℝ) (a b : Fin n) :
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
    letI : TopologicalSpace (ULift.{u} C.carrier) :=
      (eXa.{u} C).topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ULift.{u} C.carrier) :=
      (eXa.{u} C).chartedSpace
    letI : IsManifold (𝓡 n) ∞ (ULift.{u} C.carrier) :=
      (eXa.{u} C).isManifold
    EqOn
      ((eXa.{u} C).ahT (ULift.up q)
        (fun t x v w => B t x.down
          (mfderiv (𝓡 n) (𝓡 n) (ULift.down : ULift.{u} C.carrier → C.carrier) x v)
          (mfderiv (𝓡 n) (𝓡 n) (ULift.down : ULift.{u} C.carrier → C.carrier) x w)) a b)
      (C.ahT q B a b)
      (J ×ˢ (extChartAt (𝓡 n) q).target) := by
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  let : TopologicalSpace (ULift.{u} C.carrier) :=
    (eXa.{u} C).topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ULift.{u} C.carrier) :=
    (eXa.{u} C).chartedSpace
  let : IsManifold (𝓡 n) ∞ (ULift.{u} C.carrier) :=
    (eXa.{u} C).isManifold
  intro p hp
  dsimp only [d5.ahT]
  rw [qao q p.2 hp.2
      (EuclideanSpace.basisFun (Fin n) ℝ a),
    qao q p.2 hp.2
      (EuclideanSpace.basisFun (Fin n) ℝ b), qan]
theorem iDt {J : Set ℝ}
    (L : akC.{0} J) (q : L.carrier.carrier) :
    aXr (ber.{u} L) (ULift.up q) =
      aXr L q := by
  let : Qb L.carrier.carrier := L.carrier.topologicalSpace
  let : Qd (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
  let : Qd (Qa ℝ (Fin 3)) (ULift.{u} L.carrier.carrier) :=
    (eXa.{u} L.carrier).chartedSpace
  change J ×ˢ (extChartAt (𝓡 3) (ULift.up.{u} q)).target =
    J ×ˢ (extChartAt (𝓡 3) q).target
  rw [qam]
theorem p9l {J : Set ℝ}
    (L : akC.{0} J) (q : L.carrier.carrier) (a b : Fin 3) (r : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) (hp : p ∈ aXr L q) :
    letI : TopologicalSpace L.carrier.carrier := L.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
    letI : TopologicalSpace (ber.{u} L).carrier.carrier :=
      (ber.{u} L).carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3))
        (ber.{u} L).carrier.carrier :=
      (ber.{u} L).carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ (ber.{u} L).carrier.carrier :=
      (ber.{u} L).carrier.isManifold
    iteratedFDerivWithin ℝ r
        ((ber.{u} L).carrier.ahT (ULift.up q)
          (fun t x v w => ((ber.{u} L).flow.metric t).inner x v w) a b)
        (aXr (ber.{u} L) (ULift.up q)) p =
      iteratedFDerivWithin ℝ r
        (L.carrier.ahT q
          (fun t x v w => (L.flow.metric t).inner x v w) a b)
        (aXr L q) p := by
  let : TopologicalSpace L.carrier.carrier := L.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
  let : IsManifold (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
  let : TopologicalSpace (ber.{u} L).carrier.carrier :=
    (ber.{u} L).carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (ber.{u} L).carrier.carrier :=
    (ber.{u} L).carrier.chartedSpace
  let : IsManifold (𝓡 3) ∞ (ber.{u} L).carrier.carrier :=
    (ber.{u} L).carrier.isManifold
  rw [iDt]
  apply iteratedFDerivWithin_congr ?_ hp r
  exact qal.{u} L.carrier q
    (fun t x v w => (L.flow.metric t).inner x v w) J a b
end PoincareMT.M30
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFS
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {K : oz 3 M} {p : M} {b epsilon C : ℝ}
theorem wc0 (A : aFS K p b) :
    ac3 (A.target.flow.metric 0) A.scale⁻¹ (inv_pos.mpr A.iO) =
      K.flow.metric b := by
  have hinner :
      (ac3 (A.target.flow.metric 0) A.scale⁻¹ (inv_pos.mpr A.iO)).inner =
        (K.flow.metric b).inner := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [a0l, A.ahN, zero_div, add_zero,
      ← mul_assoc, inv_mul_cancel₀ A.iO.ne', one_mul]
  have hext (g h : RiemannianMetric 3 M) (he : g.inner = h.inner) : g = h := by
    cases g
    cases h
    cases he
    rfl
  exact hext _ _ hinner
def bTB (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) : nJ (K.flow.metric b) :=
  aFB.d96
    ((cap.rescale A.scale⁻¹ (inv_pos.mpr A.iO)).evd A.wc0)
    (K.flow.connection b)
@[simp] theorem v6m (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).epsilon = cap.epsilon := by
  simp only [bTB, aFB.d96,
    nJ.wcM]
  rfl
@[simp] theorem o9U (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).aan = cap.aan := by
  simp only [bTB, aFB.d96,
    nJ.wcN]
  rfl
@[simp] theorem wc1 (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).carrier = cap.carrier := by
  simp only [bTB, aFB.d96,
    nJ.wcO]
  rfl
@[simp] theorem lCv (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).core = cap.core := by
  simp only [bTB, aFB.d96,
    nJ.wcP]
  rfl
@[simp] theorem ae5C (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).vQ = cap.vQ := by
  simp only [bTB, aFB.d96,
    nJ.wcQ]
  rfl
@[simp] theorem ae5D (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).aqJ = cap.aqJ := by
  simp only [bTB, aFB.d96,
    nJ.wcR]
  rfl
@[simp] theorem ae5E (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).puncture = cap.puncture := by
  simp only [bTB, aFB.d96,
    nJ.wcS]
  rfl
@[simp] theorem ae5F (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).aa4 = cap.aa4 := by
  simp only [bTB, aFB.d96,
    nJ.wcT]
  rfl
@[simp] theorem ae5G (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).ajj =
      fun y => cap.ajj y / Real.sqrt A.scale := by
  simp only [bTB, aFB.d96,
    nJ.wcU]
  funext y
  change Real.sqrt A.scale⁻¹ * cap.ajj y = _
  rw [Real.sqrt_inv, div_eq_mul_inv, mul_comm]
@[simp] theorem v6n (A : aFS K p b)
    (cap : nJ (A.target.flow.metric 0)) :
    (A.bTB cap).connection = K.flow.connection b := rfl
def inX (A : aFS K p b) (hb : b ≤ 0)
    (cap : dcn A.target 0 epsilon C) : dcn K b epsilon C :=
  { aFB.jJS K hb (A.bTB cap.cap)
      (by simpa using cap.aPS) (by simpa using cap.aan) with
    center := cap.center
    eu0 := by
      change cap.center ∈ (A.bTB cap.cap).core
      simpa only [lCv] using cap.eu0 }
@[simp] theorem ae5H (A : aFS K p b)
    (hb : b ≤ 0) (cap : dcn A.target 0 epsilon C) :
    (A.inX hb cap).center = cap.center := rfl
@[simp] theorem ae5I (A : aFS K p b)
    (hb : b ≤ 0) (cap : dcn A.target 0 epsilon C) :
    (A.inX hb cap).cap.carrier = cap.cap.carrier := by
  change (A.bTB cap.cap).carrier = _
  exact A.wc1 cap.cap
@[simp] theorem ae5J (A : aFS K p b)
    (hb : b ≤ 0) (cap : dcn A.target 0 epsilon C) :
    (A.inX hb cap).cap.core = cap.cap.core := by
  change (A.bTB cap.cap).core = _
  exact A.lCv cap.cap
@[simp] theorem ae5K (A : aFS K p b)
    (hb : b ≤ 0) (cap : dcn A.target 0 epsilon C) :
    (A.inX hb cap).cap.aan = cap.cap.aan := by
  change (A.bTB cap.cap).aan = _
  exact A.o9U cap.cap
@[simp] theorem ae5L (A : aFS K p b)
    (hb : b ≤ 0) (cap : dcn A.target 0 epsilon C) :
    (A.inX hb cap).cap.connection = K.flow.connection b := rfl
end PoincareMT.aFS
end
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT
namespace bmS
noncomputable def cJc (u : ℝ) (B₁ B₀ : abl) :
    abl := fun z v w =>
  ada u z v w + B₁ z v w - B₀ z v w
theorem dDm (u : ℝ) (B₁ B₀ : abl)
    (q : aZ) (p : n6) (a b : Fin 3) :
    vh (cJc u B₁ B₀)
        (chartAt (Qa ℝ (Fin 2)) q) p a b -
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b =
    vh B₁ (chartAt (Qa ℝ (Fin 2)) q) p a b -
      vh B₀ (chartAt (Qa ℝ (Fin 2)) q) p a b := by
  simp only [ab6, cJc, vh]
  ring
theorem v8U
    {u : ℝ} (hu : u < 1) (B₁ B₀ : abl) (q : aZ)
    {U : Set n6} (hU : IsOpen U)
    (hB₁ : ∀ a b : Fin 3, ContDiffOn ℝ ∞ (fun y =>
      vh B₁ (chartAt (Qa ℝ (Fin 2)) q) y a b) U)
    (hB₀ : ∀ a b : Fin 3, ContDiffOn ℝ ∞ (fun y =>
      vh B₀ (chartAt (Qa ℝ (Fin 2)) q) y a b) U)
    (k : ℕ) {p : n6} (hp : p ∈ U) (a : Fin (2 + k) → Fin 3) :
    abt u (chartAt (Qa ℝ (Fin 2)) q)
        (cJc u B₁ B₀) k p a =
      abt u (chartAt (Qa ℝ (Fin 2)) q) B₁ k p a -
        abt u (chartAt (Qa ℝ (Fin 2)) q) B₀ k p a := by
  induction k generalizing p with
  | zero =>
    simp only [abt, dDm]
    ring
  | succ k ih =>
    have heq : (fun y => abt u
        (chartAt (Qa ℝ (Fin 2)) q) (cJc u B₁ B₀) k y
          (fun i => a i.succ)) =ᶠ[𝓝 p] (fun y =>
        abt u (chartAt (Qa ℝ (Fin 2)) q)
            B₁ k y (fun i => a i.succ) -
          abt u (chartAt (Qa ℝ (Fin 2)) q)
            B₀ k y (fun i => a i.succ)) := by
      filter_upwards [hU.mem_nhds hp] with y hy using ih hy _
    have hs₁ (b : Fin (2 + k) → Fin 3) :=
      lDd u hu q
        (fun i j => ((hB₁ i j).contDiffAt (hU.mem_nhds hp)).sub
          (a22 u q i j).contDiffAt) k b
    have hs₀ (b : Fin (2 + k) → Fin 3) :=
      lDd u hu q
        (fun i j => ((hB₀ i j).contDiffAt (hU.mem_nhds hp)).sub
          (a22 u q i j).contDiffAt) k b
    simp only [abt, awk]
    erw [heq.fderiv_eq (𝕜 := ℝ), fderiv_sub ((hs₁ _).differentiableAt (by simp))
      ((hs₀ _).differentiableAt (by simp))]
    simp only [sub_apply, ih hp, mul_sub, Finset.sum_sub_distrib]
    exact sub_sub_sub_comm _ _ _ _
private theorem v8V {u : ℝ} (hu : u < 1)
    (q : aZ) (p : n6) {r : ℕ}
    (X Y : (Fin r → Fin 3) → ℝ) (θ : ℝ) :
    θ * akP u (chartAt (Qa ℝ (Fin 2)) q) p
        (fun a => X a + Y a) ≤
      θ * (1 + θ) * akP u
        (chartAt (Qa ℝ (Fin 2)) q) p X +
      (1 + θ) * akP u
        (chartAt (Qa ℝ (Fin 2)) q) p Y := by
  have h := aEd.jKs hu q p
    (fun a => θ * X a - Y a)
  have heq :
      θ * akP u (chartAt (Qa ℝ (Fin 2)) q) p
          (fun a => X a + Y a) +
        akP u (chartAt (Qa ℝ (Fin 2)) q) p
          (fun a => θ * X a - Y a) =
      θ * (1 + θ) * akP u
          (chartAt (Qa ℝ (Fin 2)) q) p X +
        (1 + θ) * akP u
          (chartAt (Qa ℝ (Fin 2)) q) p Y := by
    simp only [akP, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  linarith
theorem fjZ
    {u : ℝ} (hu : u < 1) (B₁ B₀ : abl)
    {ε : ℝ} (hB₁ : akJ ε B₁)
    (hB₀ : akJ ε B₀)
    (m : ℕ) (z : e8) (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹)
    {θ : ℝ} (_hθ : 0 < θ) :
    θ * ah1 u B₁ m z ≤
      θ * (1 + θ) * ah1 u B₀ m z +
        (1 + θ) * ah1 u (cJc u B₁ B₀) m z := by
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  have hp : p ∈ c.target ×ˢ Ioo (-ε⁻¹) ε⁻¹ :=
    ⟨c.map_source (mem_chart_source _ _), hz⟩
  have hd (k : ℕ) (a : Fin (2 + k) → Fin 3) :=
    v8U hu B₁ B₀ z.1 (c.open_target.prod isOpen_Ioo)
      (hB₁ z.1) (hB₀ z.1) k hp a
  unfold ah1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have h := v8V hu z.1 p
    (abt u c B₀ k p)
    (abt u c (cJc u B₁ B₀) k p) θ
  have hadd : (fun a => abt u c B₀ k p a +
      abt u c (cJc u B₁ B₀) k p a) =
      abt u c B₁ k p := by
    funext a
    have hda := hd k a
    change abt u c (cJc u B₁ B₀) k p a =
      abt u c B₁ k p a -
        abt u c B₀ k p a at hda
    rw [hda]
    ring
  rw [hadd] at h
  exact h
theorem v8W
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (B₀ B₁ : ℝ → abl),
      aiP δ (Ioc (-1 : ℝ) 0) B₀ →
      (∀ u ∈ Ioc (-1 : ℝ) 0, akJ ε (B₁ u)) →
      (∀ u ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
        z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ → ∀ j, j ≤ ⌊ε⁻¹⌋₊ → ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh (B₁ u)
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
              vh (B₀ u)
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η) →
      aiP ε (Ioc (-1 : ℝ) 0) B₁ := by
  obtain ⟨C, hC, hCb⟩ := gCU
    (J := Icc (-ε⁻¹) ε⁻¹) isCompact_Icc ⌊ε⁻¹⌋₊
  have o8 : 0 < ε ^ 2 - δ ^ 2 := by nlinarith
  let θ := (ε ^ 2 - δ ^ 2) / (2 * δ ^ 2)
  have hθ : 0 < θ := div_pos o8 (by positivity)
  have eqA : θ * (2 * δ ^ 2) = ε ^ 2 - δ ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  let η := Real.sqrt (θ * (ε ^ 2 - δ ^ 2) / (4 * ((1 + θ) * C + 1)))
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have boi : η ^ 2 = θ * (ε ^ 2 - δ ^ 2) / (4 * ((1 + θ) * C + 1)) :=
    Real.sq_sqrt (by positivity)
  have b8W : (4 * ((1 + θ) * C + 1)) * η ^ 2 = θ * (ε ^ 2 - δ ^ 2) := by
    rw [boi, mul_div_cancel₀ _ (by positivity)]
  refine ⟨η, hη, ?_⟩
  intro B₀ B₁ lZ hsmooth nQ
  have hs₀ := (aEd.imW hδ hδε.le
    (fun u hu => by linarith [hu.2]) lZ).1
  refine ⟨hsmooth, (3 * ε ^ 2 + δ ^ 2) / 4, by nlinarith, ?_⟩
  intro u hu z hz
  have hu' : u < 1 := by linarith [hu.2]
  have zL : ah1 u
      (cJc u (B₁ u) (B₀ u)) ⌊ε⁻¹⌋₊ z ≤ C * η ^ 2 := by
    apply hCb u ⟨hu.1.le, hu.2⟩ _ z ⟨hz.1.le, hz.2.le⟩ η hη.le
    · intro a b
      simp only [dDm]
      have hp : (0, z.2) ∈ (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
          Ioo (-ε⁻¹) ε⁻¹ := by
        rw [bfL]
        exact ⟨mem_univ _, hz⟩
      have hn := ((chartAt (Qa ℝ (Fin 2)) z.1).open_target.prod
        isOpen_Ioo).mem_nhds hp
      exact ((hsmooth u hu z.1 a b).contDiffAt hn).sub
        ((hs₀ u hu z.1 a b).contDiffAt hn)
    · simpa only [dDm] using nQ u hu z hz
  have abE : ah1 u (B₀ u) ⌊ε⁻¹⌋₊ z ≤ δ ^ 2 := by
    obtain ⟨_, bound, hb, hbound⟩ := lZ
    exact (aEd.dDj hu' (B₀ u) z
      (Nat.floor_mono ((inv_le_inv₀ (hδ.trans hδε) hδ).2 hδε.le))).trans
      ((hbound u hu z (aEd.bC8 hδ hδε.le hz)).trans hb.le)
  have aqO := fjZ hu' (B₁ u) (B₀ u)
    (hsmooth u hu) (hs₀ u hu) ⌊ε⁻¹⌋₊ z hz hθ
  have hbound := aqO.trans (add_le_add
    (mul_le_mul_of_nonneg_left abE (by positivity))
    (mul_le_mul_of_nonneg_left zL (by positivity)))
  apply (mul_le_mul_iff_right₀ hθ).mp
  have jKt : 0 ≤ η ^ 2 := sq_nonneg _
  nlinarith
theorem v8Q
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    {B₀ : ℝ → abl} {B : ℕ → ℝ → abl}
    (lZ : aiP δ (Ioc (-1 : ℝ) 0) B₀)
    (hsmooth : ∀ᶠ k in atTop, ∀ u ∈ Ioc (-1 : ℝ) 0,
      akJ ε (B k u))
    (nQ : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
      ∀ u ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
        z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ → ∀ j, j ≤ ⌊ε⁻¹⌋₊ → ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh (B k u)
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
              vh (B₀ u)
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η) :
    ∀ᶠ k in atTop, aiP ε (Ioc (-1 : ℝ) 0) (B k) := by
  obtain ⟨η, hη, hbound⟩ := v8W hδ hδε
  filter_upwards [hsmooth, nQ η hη] with k hks hkj
  exact hbound B₀ (B k) lZ hks hkj
end bmS
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem jKw
    (hconv : aqw G e)
    (hbase : ∀ k, (e k).toFun (0, G.limit.base) =
      (0, (S.term (G.subsequence k)).base))
    {r C : ℝ} (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop,
      ((S.term (G.subsequence k)).flow.flow.metric 0).ball
        (S.term (G.subsequence k)).base r ⊆
      (fun x => ((e k).toFun (0, x)).2) ''
        (G.limit.flow.flow.metric 0).ball G.limit.base (C * r) := by
  let g := G.limit.flow.flow.metric 0
  let R := 2 * C * r
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hR : 0 < R := by dsimp [R]; positivity
  have hcompact := g.aLd
    (G.limit.flow.complete 0 le_rfl) G.limit.base R
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j,
    hconv.ino hcompact hC] with k hk hnorm
  let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
  let gk := (S.term (G.subsequence k)).flow.flow.metric 0
  have hsource : closure (g.ball G.limit.base R) ⊆ E.source := hj.trans (hmono hk)
  have hE : Qh (𝓡 3) (𝓡 3) 1 E E.source :=
    ((e k).gCY (mem_Iic.mpr le_rfl)
      (G.ae9 k)).of_le (by simp)
  have hEi : Qh (𝓡 3) (𝓡 3) 1 E.symm E.target :=
    ((e k).gCZ (mem_Iic.mpr le_rfl)
      (G.ae9 k)).of_le (by simp)
  have hEd : E.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hE.mdifferentiableOn one_ne_zero, hEi.mdifferentiableOn one_ne_zero⟩
  have yQ := g.cGW gk E hEd hsource
    (fun x hx v => (hnorm x hx v).2)
  have hcover := g.dcr gk E G.limit.base
    hR hCpos (show C * r < R by dsimp [R]; nlinarith [mul_pos hCpos hr])
    hcompact hsource (fun x hx => hEi.contMDiffAt (E.open_target.mem_nhds hx)) yQ
  have hp : E G.limit.base = (S.term (G.subsequence k)).base := congrArg Prod.snd (hbase k)
  rwa [hp] at hcover
theorem pbX
    (hconv : aqw G e)
    (hbase : ∀ k, (e k).toFun (0, G.limit.base) =
      (0, (S.term (G.subsequence k)).base))
    {A C : ℝ} (hA : 0 < A) (hC : 1 < C) :
    ∀ᶠ k in atTop, ∀ x ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
        (S.term (G.subsequence k)).base A,
      ∀ y ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
        (S.term (G.subsequence k)).base A,
      let inv := fun z => ((e k).inverse (0, z)).2
      (G.limit.flow.flow.metric 0).edist (inv x) (inv y) ≤
          ENNReal.ofReal C * ((S.term (G.subsequence k)).flow.flow.metric 0).edist x y ∧
        ((S.term (G.subsequence k)).flow.flow.metric 0).edist x y ≤
          ENNReal.ofReal C * (G.limit.flow.flow.metric 0).edist (inv x) (inv y) := by
  let g := G.limit.flow.flow.metric 0
  let K := closure (g.ball G.limit.base (6 * A))
  have hK := g.aLd
    (G.limit.flow.complete 0 le_rfl) G.limit.base (6 * A)
  obtain ⟨j, hj⟩ := G.aoZ hK
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j,
    hconv.jKw hbase hA (by norm_num : (1 : ℝ) < 2),
    hconv.jKw hbase
      (show 0 < 3 * A by positivity) (by norm_num : (1 : ℝ) < 2),
    hconv.ino hK hC] with k hk hcover v9A hnorm
  let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
  let gk := (S.term (G.subsequence k)).flow.flow.metric 0
  let p := (S.term (G.subsequence k)).base
  have hsource : K ⊆ E.source := hj.trans (hmono hk)
  have hE : ContMDiffOn (𝓡 3) (𝓡 3) 1 E E.source :=
    ((e k).gCY (mem_Iic.mpr le_rfl)
      (G.ae9 k)).of_le (by simp)
  have hEi : ContMDiffOn (𝓡 3) (𝓡 3) 1 E.symm E.target :=
    ((e k).gCZ (mem_Iic.mpr le_rfl)
      (G.ae9 k)).of_le (by simp)
  have hEd : E.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hE.mdifferentiableOn one_ne_zero, hEi.mdifferentiableOn one_ne_zero⟩
  have yQ := g.cGW gk E hEd hsource
    (fun z hz v => (hnorm z hz v).2)
  have fj3 : gk.ball p (3 * A) ⊆ E '' K := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := v9A hz
    exact ⟨w, subset_closure (by simpa only [show 2 * (3 * A) = 6 * A by ring] using hw), rfl⟩
  have htarget : gk.ball p (3 * A) ⊆ E.target :=
    fj3.trans (E.mapsTo.mono_left hsource).image_subset
  have wL {x y} (hx : x ∈ gk.ball p A) (hy : y ∈ gk.ball p A) :
      g.edist (E.symm x) (E.symm y) ≤ ENNReal.ofReal C * gk.edist x y :=
    gk.eSj g E.symm p hA
      (zero_lt_one.trans hC)
      (fun z hz => hEi.contMDiffAt (E.open_target.mem_nhds (htarget hz)))
      (fun z hz v => yQ z (fj3 hz) v) hx hy
  have hpre {x} (hx : x ∈ gk.ball p A) :
      E.symm x ∈ g.ball G.limit.base (2 * A) ∧ E (E.symm x) = x := by
    obtain ⟨z, hz, rfl⟩ := hcover hx
    have hzK : z ∈ K := subset_closure
      (hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * A ≤ 6 * A)))
    change E.symm (E z) ∈ g.ball G.limit.base (2 * A) ∧ E (E.symm (E z)) = E z
    rw [E.left_inv (hsource hzK)]
    exact ⟨hz, rfl⟩
  intro x hx y hy
  obtain ⟨hxL, hxE⟩ := hpre hx
  obtain ⟨hyL, hyE⟩ := hpre hy
  refine ⟨wL hx hy, ?_⟩
  have yI := g.eSj gk E
    G.limit.base (show 0 < 2 * A by positivity) (zero_lt_one.trans hC)
    (fun z hz => hE.contMDiffAt (E.open_source.mem_nhds (hsource (subset_closure (by
      simpa only [show 3 * (2 * A) = 6 * A by ring] using hz)))))
    (fun z hz v => (hnorm z (subset_closure (by
      simpa only [show 3 * (2 * A) = 6 * A by ring] using hz)) v).1) hxL hyL
  rwa [hxE, hyE] at yI
theorem v9B
    (hconv : aqw G e)
    (hbase : ∀ k, (e k).toFun (0, G.limit.base) =
      (0, (S.term (G.subsequence k)).base))
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
        (S.term (G.subsequence k)).base A,
      ∀ y ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
        (S.term (G.subsequence k)).base A,
      let inv := fun z => ((e k).inverse (0, z)).2
      |((G.limit.flow.flow.metric 0).edist (inv x) (inv y)).toReal -
        (((S.term (G.subsequence k)).flow.flow.metric 0).edist x y).toReal| < ε := by
  let C := 1 + ε / (4 * A)
  have hC : 1 < C := by
    have h : 0 < ε / (4 * A) := by positivity
    dsimp [C]
    linarith
  have yJ : (C - 1) * (2 * A) < ε := by
    dsimp [C]
    field_simp
    nlinarith
  filter_upwards [hconv.pbX hbase hA hC] with k hk
  intro x hx y hy
  let g := G.limit.flow.flow.metric 0
  let gk := (S.term (G.subsequence k)).flow.flow.metric 0
  let p := (S.term (G.subsequence k)).base
  let inv := fun z => ((e k).inverse (0, z)).2
  have hh := hk x hx y hy
  have hLS := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (gk.edist_ne_top x y)) hh.1
  have hSL := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (g.edist_ne_top (inv x) (inv y))) hh.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC.le)] at hLS hSL
  have hsource : (gk.edist x y).toReal < 2 * A := by
    let : MetricSpace (S.term (G.subsequence k)).carrier.carrier :=
      (S.term (G.subsequence k)).carrier.aTE gk
    have hx' : dist p x < A := (ENNReal.lt_ofReal_iff_toReal_lt (gk.edist_ne_top _ _)).mp hx
    have hy' : dist p y < A := (ENNReal.lt_ofReal_iff_toReal_lt (gk.edist_ne_top _ _)).mp hy
    have ht := dist_triangle x p y
    rw [dist_comm x p] at ht
    change dist x y < 2 * A
    linarith
  change |(g.edist (inv x) (inv y)).toReal - (gk.edist x y).toReal| < ε
  have hprod := mul_le_mul_of_nonneg_left hsource.le (sub_pos.mpr hC).le
  apply abs_lt.mpr
  constructor
  · by_cases hab : (g.edist (inv x) (inv y)).toReal ≤ (gk.edist x y).toReal
    · have ha := mul_le_mul_of_nonneg_left hab (sub_pos.mpr hC).le
      nlinarith
    · linarith
  · nlinarith
theorem v9C
    (hconv : aqw G e)
    (hbase : ∀ k, (e k).toFun (0, G.limit.base) =
      (0, (S.term (G.subsequence k)).base))
    (x y : ∀ k, (S.term (G.subsequence k)).carrier.carrier)
    {A D : ℝ} (hA : 0 < A)
    (hx : ∀ᶠ k in atTop, x k ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
      (S.term (G.subsequence k)).base A)
    (hy : ∀ᶠ k in atTop, y k ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
      (S.term (G.subsequence k)).base A)
    (hd : Tendsto (fun k =>
      (((S.term (G.subsequence k)).flow.flow.metric 0).edist (x k) (y k)).toReal)
      atTop (𝓝 D)) :
    Tendsto (fun k => ((G.limit.flow.flow.metric 0).edist
      ((e k).inverse (0, x k)).2 ((e k).inverse (0, y k)).2).toReal) atTop (𝓝 D) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx, hy, (Metric.tendsto_nhds.mp hd) (ε / 2) (by positivity),
    hconv.v9B hbase hA
      (show 0 < ε / 2 by positivity)] with k hkx hky hkd hki
  have zL := hki (x k) hkx (y k) hky
  rw [Real.dist_eq] at hkd ⊢
  have adp := abs_sub_le
    (((G.limit.flow.flow.metric 0).edist
      ((e k).inverse (0, x k)).2 ((e k).inverse (0, y k)).2).toReal)
    ((((S.term (G.subsequence k)).flow.flow.metric 0).edist (x k) (y k)).toReal) D
  linarith
end aqw
end PoincareMT
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
private theorem wjQ
    {V : Type*} [Qk V] [Qs ℝ V]
    (X Y W : V) {s D δ B Z η : ℝ}
    (hs : (1 / 2 : ℝ) ≤ s) (hsone : s ≤ 1) (hscalar : 1 - s ≤ D * δ)
    (hZ : ‖W‖ ≤ Z)
    (oC : ‖Y - s⁻¹ • W‖ ≤ η) (htime : ‖X - Y‖ ≤ B * δ) :
    ‖X - W‖ ≤ η + (B + 2 * D * Z) * δ := by
  have agR : 0 < s := by linarith
  have hDδ : 0 ≤ D * δ := (sub_nonneg.mpr hsone).trans hscalar
  have hinv : |s⁻¹ - 1| ≤ 2 * D * δ := by
    have heq : s⁻¹ - 1 = (1 - s) / s := by field_simp
    rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hsone) agR.le)]
    apply (div_le_iff₀ agR).mpr
    have h := mul_le_mul_of_nonneg_left hs hDδ
    nlinarith
  have oq : ‖s⁻¹ • W - W‖ ≤ 2 * D * Z * δ := by
    rw [show s⁻¹ • W - W = (s⁻¹ - 1) • W by simp only [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (2 * D * δ) * Z := mul_le_mul hinv hZ (norm_nonneg _) (by linarith)
      _ = _ := by ring
  have htri := (norm_sub_le_norm_sub_add_norm_sub X Y W).trans
    (add_le_add htime ((norm_sub_le_norm_sub_add_norm_sub Y (s⁻¹ • W) W).trans
      (add_le_add oC oq)))
  calc
    _ ≤ B * δ + (η + 2 * D * Z * δ) := htri
    _ = _ := by ring
theorem lF6
    {J : Set ℝ} (hJ : Qq J) (d : ℕ) :
    ∃ C Z : ℝ, 0 ≤ C ∧ 0 ≤ Z ∧
      ∀ {M : Type*} [Qb M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        (g₀ g₁ : RiemannianMetric 3 M) {f : e8 → M}
        {U : Set e8}, IsOpen U →
        Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U →
        ∀ (z : e8), z ∈ U → z.2 ∈ J →
        ∀ {s D δ B η : ℝ}, (1 / 2 : ℝ) ≤ s → s ≤ 1 →
        0 ≤ D → 0 ≤ δ → 0 ≤ B → 0 ≤ η → 1 - s ≤ D * δ →
        (∀ j ≤ d,
          ‖iteratedFDeriv ℝ j (g₀.aiY
              (fun p => f ((chartAt (Qa ℝ (Fin 2)) z.1).symm p.1, p.2)))
                (0, z.2) -
            s⁻¹ • iteratedFDeriv ℝ j bFQ (0, z.2)‖ ≤ η) →
        (∀ j ≤ d,
          ‖iteratedFDeriv ℝ j (g₁.aiY
              (fun p => f ((chartAt (Qa ℝ (Fin 2)) z.1).symm p.1, p.2)))
                (0, z.2) -
            iteratedFDeriv ℝ j (g₀.aiY
              (fun p => f ((chartAt (Qa ℝ (Fin 2)) z.1).symm p.1, p.2)))
                (0, z.2)‖ ≤ B * δ) →
        ah1 0 (oP g₁ f) d z ≤
          C * (η + (B + 2 * D * Z) * δ) ^ 2 := by
  classical
  let K : Set n6 := {0} ×ˢ J
  have hK : Qq K := isCompact_singleton.prod hJ
  choose Z₀ hZ₀ oq using fun j => pgj hK j
  let Z := ∑ j ∈ Finset.range (d + 1), Z₀ j
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun j _ => hZ₀ j
  obtain ⟨C, hC, acM⟩ := wjR hJ d
  refine ⟨C, Z, hC, hZ, ?_⟩
  intro M _ _ _ g₀ g₁ f U hU hf z hz hzJ s D δ B η hs hsone hD hδ hB hη hscalar
    oC htime
  let e : n6 → M :=
    fun p => f ((chartAt (Qa ℝ (Fin 2)) z.1).symm p.1, p.2)
  have hmap : Ql 𝓘(ℝ, n6) (𝓡 3) ∞ e (0, z.2) := by
    have hz' : ((chartAt (Qa ℝ (Fin 2)) z.1).symm
        (0 : Qa ℝ (Fin 2)), z.2) ∈ U := by
      simpa only [Poincare.Geometry.Riemannian.akh.a9O] using hz
    exact (hf.contMDiffAt (hU.mem_nhds hz')).comp (0, z.2)
      (byl z.1 (0, z.2))
  have hA := g₁.b4O hmap
  have hW := fOg.contDiffAt (x := (0, z.2))
  have hbound := acM g₁ hU hf 1 z hz hzJ
    (η + (B + 2 * D * Z) * δ) (by positivity) ?_
  · simpa only [one_mul] using hbound
  intro j hj
  simp only [one_smul]
  change ‖iteratedFDeriv ℝ j
    (g₁.aiY e - bFQ) (0, z.2)‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hA.of_le (by exact_mod_cast le_top))
    (hW.of_le (by exact_mod_cast le_top))]
  apply wjQ _ _ _ hs hsone hscalar _ (oC j hj) (htime j hj)
  exact (oq j (0, z.2) ⟨rfl, hzJ⟩).trans
    (Finset.single_le_sum (fun l _ => hZ₀ l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
theorem lF7
    {ε C B : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ η →
      C * (η + B * δ) ^ 2 ≤ ε ^ 2 / 4 := by
  let η := ε / (2 * (C + 1) * (B + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro δ hδ hδη
  have heq : (C + 1) * (η + B * η) = ε / 2 := by dsimp [η]; field_simp; ring
  have hE : 0 ≤ η + B * δ := by positivity
  have hEc : (C + 1) * (η + B * δ) ≤ ε / 2 := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_refl η) (mul_le_mul_of_nonneg_left hδη hB)) (by positivity)
  have hsq := (sq_le_sq₀ (mul_nonneg (by positivity) hE)
    (by positivity : 0 ≤ ε / 2)).mpr hEc
  have hCC : C ≤ (C + 1) ^ 2 := by nlinarith
  have h := mul_le_mul_of_nonneg_right hCC (sq_nonneg (η + B * δ))
  nlinarith
end PoincareMT
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
theorem imM
    {z w : e8} {σ : ℝ → aZ}
    (hσ : Qh 𝓘(ℝ, ℝ) (𝓡 2) 1 σ (Icc (0 : ℝ) 1)) :
    Qh 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1
      (fun t ↦ (σ t, z.2 + t * (w.2 - z.2))) (Icc (0 : ℝ) 1) := by
  have w8 : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (fun t : ℝ ↦ z.2 + t * (w.2 - z.2)) := by
    have hc : ContDiff ℝ 1 (fun t : ℝ ↦ z.2 + t * (w.2 - z.2)) := by fun_prop
    exact hc.contMDiff
  exact hσ.prodMk w8.contMDiffOn
theorem lC4
    {z w : e8} {σ : ℝ → aZ}
    {ε : ℝ} (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (hw : w.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    MapsTo (fun t ↦ (σ t, z.2 + t * (w.2 - z.2))) (Icc (0 : ℝ) 1)
      (Set.univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) := by
  intro t ht
  refine ⟨mem_univ _, ?_⟩
  have acW : z.2 + t • (w.2 - z.2) ∈ Ioo (-(ε⁻¹ : ℝ)) (ε⁻¹ : ℝ) := by
    apply (convex_Ioo (𝕜 := ℝ) (-(ε⁻¹ : ℝ)) (ε⁻¹ : ℝ)).segment_subset hz hw
    rw [segment_eq_image' (𝕜 := ℝ) z.2 w.2]
    exact ⟨t, ht, rfl⟩
  simpa [smul_eq_mul] using acW
theorem jJ5
    {z w : e8} {σ : ℝ → aZ}
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 σ (Icc (0 : ℝ) 1))
    (c1d : (Poincare.Geometry.Riemannian.akh.ady 2).pathELength σ 0 1 ≤
      ENNReal.ofReal (Real.pi + 1)) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    aHr.pathELength
        (aLm ∘
          (fun t ↦ (σ t, z.2 + t * (w.2 - z.2)))) 0 1 ≤
      ENNReal.ofReal (Real.sqrt 2 * (Real.pi + 1)) +
        ENNReal.ofReal |z.2 - w.2| := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  letI := RiemannianMetric.aKB (n := 2) (M := aZ)
  let η : ℝ → e8 := fun t ↦ (σ t, z.2 + t * (w.2 - z.2))
  let e := aLm
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 η (Icc 0 1) := by
    exact imM hσ
  rw [RiemannianMetric.aUb]
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
  let s : ℝ → ℝ := fun t ↦
    (Poincare.Geometry.Riemannian.akh.ady 2).cV
      (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t 1)
  let a : ℝ≥0∞ := ENNReal.ofReal |z.2 - w.2|
  calc
    (∫⁻ (u : ℝ) in Ioo 0 1,
        ENNReal.ofReal (aHr.cV ((e ∘ η) u)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e ∘ η) u 1))) ≤
        ∫⁻ (u : ℝ) in Ioo 0 1,
          (a + ENNReal.ofReal (Real.sqrt 2 * s u)) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t ht
      have hηt := hη.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
      have het := e.contMDiff.mdifferentiable (by simp) (η t)
      have hchain := mfderiv_comp t het (hηt.mdifferentiableAt one_ne_zero)
      rw [hchain]
      have w8 : ContDiff ℝ 1 (fun u : ℝ ↦ z.2 + u * (w.2 - z.2)) := by
        fun_prop
      have hσt := (hσ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
      have ae6K := w8.contMDiff.mdifferentiableAt (x := t) one_ne_zero
      change ENNReal.ofReal (aHr.cV (e (η t))
        ((mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (η t))
          ((mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t) 1))) ≤ _
      change ENNReal.ofReal (Real.sqrt (aHr.inner (e (η t))
        ((mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (η t))
          ((mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t) 1))
        ((mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (η t))
          ((mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t) 1)))) ≤ _
      dsimp [e]
      rw [d73]
      simp only [ada, sub_zero, one_mul]
      have hfst := mfderiv_comp_apply t (mdifferentiableAt_fst)
        (hηt.mdifferentiableAt one_ne_zero) (1 : TangentSpace 𝓘(ℝ, ℝ) t)
      have hsnd := mfderiv_comp_apply t (mdifferentiableAt_snd)
        (hηt.mdifferentiableAt one_ne_zero) (1 : TangentSpace 𝓘(ℝ, ℝ) t)
      simp only [mfderiv_fst, mfderiv_snd] at hfst hsnd
      simp only [Function.comp_apply] at hfst hsnd
      have wke : Prod.fst ∘ η = σ := by funext u; rfl
      have wkf : Prod.snd ∘ η =
          (fun u : ℝ ↦ z.2 + u * (w.2 - z.2)) := by funext u; rfl
      rw [wke] at hfst
      rw [wkf] at hsnd
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1 = ((mfderiv 𝓘(ℝ, ℝ)
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t) 1).1 at hfst
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun u : ℝ ↦ z.2 + u * (w.2 - z.2)) t) 1 =
        ((mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t) 1).2 at hsnd
      rw [← hfst, ← hsnd]
      have wkg :
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
            (fun u : ℝ ↦ z.2 + u * (w.2 - z.2)) t) 1 = w.2 - z.2 := by
        rw [mfderiv_eq_fderiv]
        have hd : HasDerivAt (fun u : ℝ ↦ z.2 + u * (w.2 - z.2))
            (w.2 - z.2) t := by
          convert (hasDerivAt_const t z.2).add
            ((hasDerivAt_id t).mul_const (w.2 - z.2)) using 1
          all_goals try rfl
          all_goals simp
        change (fderiv ℝ (fun u : ℝ ↦ z.2 + u * (w.2 - z.2)) t) 1 = _
        rw [fderiv_apply_one_eq_deriv]
        exact hd.deriv
      rw [wkg]
      dsimp [η]
      rw [← PoincareMT.RiemannianMetric.a8E]
      rw [← Poincare.Geometry.Riemannian.akh.buU]
      dsimp [s, a, RiemannianMetric.cV]
      have hq : 0 ≤
          (Poincare.Geometry.Riemannian.akh.ady 2).inner
            (σ t) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)
            ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1) := by
        rw [Poincare.Geometry.Riemannian.akh.buU]
        rw [PoincareMT.RiemannianMetric.a8E]
        exact real_inner_self_nonneg
      have hreal :
          Real.sqrt (2 *
              (Poincare.Geometry.Riemannian.akh.ady 2).inner
                (σ t) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)
                ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1) + (w.2 - z.2) ^ 2) ≤
            Real.sqrt 2 * Real.sqrt
              ((Poincare.Geometry.Riemannian.akh.ady 2).inner
                (σ t) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)
                ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)) + |z.2 - w.2| := by
        have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
          rw [Real.sq_sqrt]
          norm_num
        have hsq : (Real.sqrt
              ((Poincare.Geometry.Riemannian.akh.ady 2).inner
                (σ t) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)
                ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1))) ^ 2 =
            (Poincare.Geometry.Riemannian.akh.ady 2).inner
              (σ t) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)
              ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1) := by
          rw [Real.sq_sqrt hq]
        rw [Real.sqrt_le_iff]
        constructor
        · positivity
        · have mD : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt
              ((Poincare.Geometry.Riemannian.akh.ady 2).inner
                (σ t) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)
                ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)) * |z.2 - w.2| := by
            positivity
          nlinarith [sq_abs (z.2 - w.2), abs_nonneg (z.2 - w.2), mD,
            Real.sqrt_nonneg
              ((Poincare.Geometry.Riemannian.akh.ady 2).inner
                (σ t) ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)
                ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) 1)),
            Real.sqrt_nonneg 2]
      rw [← ENNReal.ofReal_add (abs_nonneg (z.2 - w.2))
        (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (by simpa [abs_sub_comm, add_comm, pow_two] using hreal)
    _ = (∫⁻ (u : ℝ) in Ioo 0 1, ENNReal.ofReal (Real.sqrt 2 * s u)) +
        (∫⁻ (_ : ℝ) in Ioo 0 1, a) := by
      rw [show (fun u : ℝ ↦ a + ENNReal.ofReal (Real.sqrt 2 * s u)) =
          (fun u ↦ ENNReal.ofReal (Real.sqrt 2 * s u) + a) by
            funext u; ac_rfl]
      rw [lintegral_add_right' (μ := volume.restrict (Ioo (0 : ℝ) 1)) _
        measurable_const.aemeasurable]
    _ = ENNReal.ofReal (Real.sqrt 2) *
          (∫⁻ (u : ℝ) in Ioo 0 1, ENNReal.ofReal (s u)) +
        ENNReal.ofReal |z.2 - w.2| := by
      rw [show (fun u : ℝ ↦ ENNReal.ofReal (Real.sqrt 2 * s u)) =
          (fun u ↦ ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (s u)) by
            funext u; rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [setLIntegral_const]
      simp
      rfl
    _ ≤ ENNReal.ofReal (Real.sqrt 2 * (Real.pi + 1)) +
        ENNReal.ofReal |z.2 - w.2| := by
      have wkh : (∫⁻ (u : ℝ) in Ioo 0 1, ENNReal.ofReal (s u)) ≤
          ENNReal.ofReal (Real.pi + 1) := by
        have lGd := c1d
        rw [PoincareMT.RiemannianMetric.aUb] at lGd
        rw [← Measure.restrict_congr_set
          (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))] at lGd
        simpa [s] using lGd
      calc
        (ENNReal.ofReal (Real.sqrt 2) *
            (∫⁻ (u : ℝ) in Ioo 0 1, ENNReal.ofReal (s u))) +
            ENNReal.ofReal |z.2 - w.2| ≤
            (ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (Real.pi + 1)) +
              ENNReal.ofReal |z.2 - w.2| :=
          add_le_add
            (mul_le_mul_of_nonneg_left wkh
              (bot_le : (⊥ : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt 2))) le_rfl
        _ = ENNReal.ofReal (Real.sqrt 2 * (Real.pi + 1)) +
              ENNReal.ofReal |z.2 - w.2| := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
end PoincareMT.d9
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT
theorem fOc (v : n6) :
    v = v.1 0 • oK 0 +
      v.1 1 • oK 1 + v.2 • oK 2 := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [oK, EuclideanSpace.basisFun_apply]
  · simp [oK]
theorem cAB
    {F : Type*} [Qk F] [Qs ℝ F]
    (A : n6 →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i, ‖A (oK i)‖ ≤ C) : ‖A‖ ≤ 3 * C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h₀ : |v.1 0| ≤ ‖v‖ := by
    exact (show |v.1 0| ≤ ‖v.1‖ from PiLp.norm_apply_le v.1 0).trans (norm_fst_le v)
  have h₁ : |v.1 1| ≤ ‖v‖ := by
    exact (show |v.1 1| ≤ ‖v.1‖ from PiLp.norm_apply_le v.1 1).trans (norm_fst_le v)
  have h₂ : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  calc
    ‖A v‖ = ‖v.1 0 • A (oK 0) +
        v.1 1 • A (oK 1) + v.2 • A (oK 2)‖ := by
      conv_lhs => rw [fOc v]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    _ ≤ ‖v.1 0 • A (oK 0)‖ +
        ‖v.1 1 • A (oK 1)‖ +
        ‖v.2 • A (oK 2)‖ := norm_add₃_le
    _ ≤ ‖v‖ * C + ‖v‖ * C + ‖v‖ * C := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (add_le_add
        (mul_le_mul h₀ (hA 0) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul h₁ (hA 1) (norm_nonneg _) (norm_nonneg _)))
        (mul_le_mul h₂ (hA 2) (norm_nonneg _) (norm_nonneg _))
    _ = (3 * C) * ‖v‖ := by ring
theorem jLD
    {E F : Type*} [Qk E] [Qs ℝ E]
    [Qk F] [Qs ℝ F]
    {B : E → F →L[ℝ] F →L[ℝ] ℝ} {x : E}
    (hB : Qp ℝ B x) (u : E) (v w : F) :
    fderiv ℝ (fun y => B y v w) x u = fderiv ℝ B x u v w := by
  have h := ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)).fderiv
  simpa only [ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] using congrArg (fun A => A u) h
theorem pgx
    {E F : Type*} [Qk E] [Qs ℝ E]
    [Qk F] [Qs ℝ F]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} (T : F →L[ℝ] E) {x : F}
    (hB : Qp ℝ B (T x)) :
    ‖fderiv ℝ (fun y => (B (T y)).bilinearComp T T) x‖ ≤
      ‖fderiv ℝ B (T x)‖ * ‖T‖ ^ 3 := by
  let A := fun y => (B (T y)).bilinearComp T T
  have hA : Qp ℝ A x := by
    have h₁ := (hB.comp x T.differentiableAt).clm_comp (differentiableAt_const T)
    have h₂ := (ContinuousLinearMap.flipₗᵢ ℝ F E ℝ).toLinearIsometry.toContinuousLinearMap.differentiableAt.comp x h₁
    have h₃ := h₂.clm_comp (differentiableAt_const T)
    exact (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).toLinearIsometry.toContinuousLinearMap.differentiableAt.comp x h₃
  have heq (u v w : F) : fderiv ℝ A x u v w =
      fderiv ℝ B (T x) (T u) (T v) (T w) := by
    rw [← jLD hA]
    change fderiv ℝ ((fun y => B y (T v) (T w)) ∘ T) x u = _
    rw [fderiv_comp x
      ((hB.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _))
      T.differentiableAt, T.fderiv]
    exact jLD hB (T u) (T v) (T w)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro v w
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ B (T x) (T u)‖ * ‖T v‖ * ‖T w‖ :=
      (fderiv ℝ B (T x) (T u)).le_opNorm₂ _ _
    _ ≤ ‖fderiv ℝ B (T x)‖ * ‖T u‖ * ‖T v‖ * ‖T w‖ := by
      gcongr
      exact (fderiv ℝ B (T x)).le_opNorm _
    _ ≤ ‖fderiv ℝ B (T x)‖ * (‖T‖ * ‖u‖) * (‖T‖ * ‖v‖) * (‖T‖ * ‖w‖) := by
      gcongr <;> exact T.le_opNorm _
    _ = (‖fderiv ℝ B (T x)‖ * ‖T‖ ^ 3 * ‖u‖) * ‖v‖ * ‖w‖ := by ring
namespace d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
def bym (N : d9 g) (q : aZ)
    (y : n6) : M :=
  N.cO ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)
def bmK (N : d9 g) (q : aZ)
    (y : n6) :
    n6 →L[ℝ] n6 →L[ℝ] ℝ :=
  N.scale⁻¹ ^ 2 • g.aiY (N.bym q) y
omit [Qf M] [Qi M] [T2Space M] [T3Space M] in
theorem dBM (N : d9 g) (q : aZ)
    {y : n6} (hy : y.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Ql 𝓘(ℝ, n6) (𝓡 3) ∞
      (N.bym q) y := by
  exact (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hy⟩)).comp y
      (byl q y)
omit [Qf M] [Qi M] [T2Space M] [T3Space M] in
theorem fgR
    (N : d9 g) (q : aZ) {y : n6}
    (hy : y.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qw ℝ ∞ (N.bmK q) y :=
  (g.b4O
    (N.dBM q hy)).const_smul _
omit [Qf M] [Qi M] [T2Space M] [T3Space M] in
theorem fgQ
    (N : d9 g) (q : aZ) {y : n6}
    (hy : y.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (i j : Fin 3) :
    (fun p => vh N.azh
      (chartAt (Qa ℝ (Fin 2)) q) p i j) =ᶠ[𝓝 y]
    (fun p => N.bmK q p
      (oK i) (oK j)) := by
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hy)] with p hp
  change N.scale⁻¹ ^ 2 * vh
      (oP g N.cO)
      (chartAt (Qa ℝ (Fin 2)) q) p i j = _
  have hp' : ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2) ∈
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨mem_univ _, hp⟩
  rw [dRk g q N.cO p
    ((N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp')).mdifferentiableAt (by simp))]
  rfl
theorem lGf
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ‖fderiv ℝ (N.bmK q) (0, s)‖ ≤ 216 * N.epsilon := by
  have hε := N.epsilon_pos
  have hB := (N.fgR q (y := (0, s)) hs).differentiableAt (by simp)
  have xO (i j k : Fin 3) :
      ‖fderiv ℝ (N.bmK q) (0, s)
        (oK i) (oK j)
        (oK k)‖ ≤ 8 * N.epsilon := by
    have h := N.jBF q hs i j k
    rw [(N.fgQ q (y := (0, s)) hs j k).fderiv_eq,
      jLD hB] at h
    exact h
  have h₁ (i j : Fin 3) :
      ‖fderiv ℝ (N.bmK q) (0, s)
        (oK i) (oK j)‖ ≤
        24 * N.epsilon := by
    convert cAB _ (show 0 ≤ 8 * N.epsilon from by
      positivity) (xO i j) using 1
    ring
  have h₂ (i : Fin 3) :
      ‖fderiv ℝ (N.bmK q) (0, s)
        (oK i)‖ ≤ 72 * N.epsilon := by
    convert cAB _ (show 0 ≤ 24 * N.epsilon from by
      positivity) (h₁ i) using 1
    ring
  convert cAB _ (show 0 ≤ 72 * N.epsilon from by
    positivity) h₂ using 1
  ring
end d9
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.d9
theorem wkw {r ε K C : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    r * ((r * Real.sqrt (1 + ε))⁻¹ - C / (r / (200 * Real.sqrt ε)) -
      (K * ε / r ^ 2) * (r / (200 * Real.sqrt ε))) =
      (Real.sqrt (1 + ε))⁻¹ - (200 * C + K / 200) * Real.sqrt ε := by
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hs₁ : Real.sqrt (1 + ε) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  have heq := Real.sq_sqrt hε.le
  field_simp [hr.ne', hs, hs₁]
  linear_combination (Real.sqrt (1 + ε) * K) * heq
theorem wkx (K C : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ r : ℝ, 0 < r →
        0 < (r * Real.sqrt (1 + ε))⁻¹ - C / (r / (200 * Real.sqrt ε)) -
          (K * ε / r ^ 2) * (r / (200 * Real.sqrt ε)) ∧
        1 - β ≤ r * ((r * Real.sqrt (1 + ε))⁻¹ -
          C / (r / (200 * Real.sqrt ε)) -
          (K * ε / r ^ 2) * (r / (200 * Real.sqrt ε))) := by
  let F : ℝ → ℝ := fun ε =>
    (Real.sqrt (1 + ε))⁻¹ - (200 * C + K / 200) * Real.sqrt ε
  have hF : Qz F 0 := by
    apply ContinuousAt.sub
    · apply ContinuousAt.inv₀
      · fun_prop
      · norm_num
    · fun_prop
  have hF0 : F 0 = 1 := by norm_num [F]
  have bgT : 0 < min β (1 / 2) := lt_min hβ (by norm_num)
  obtain ⟨δ, hδ, iJ⟩ := Metric.continuousAt_iff.mp hF (min β (1 / 2)) bgT
  refine ⟨min (δ / 2) (1 / 4), lt_min (by positivity) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro ε hε hε₀ r hr
  have hεδ : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    have h := hε₀.trans (min_le_left _ _)
    linarith
  have lZ := iJ hεδ
  rw [hF0, Real.dist_eq] at lZ
  have hlo := (abs_lt.mp lZ).1
  have hpos : 0 < F ε := by
    have kF := min_le_right β (1 / 2)
    linarith
  have fkw : 1 - β ≤ F ε := by
    have aam := min_le_left β (1 / 2)
    linarith
  have heq := wkw (K := K) (C := C) hr hε
  change _ = F ε at heq
  constructor
  · have hmul : 0 < r * ((r * Real.sqrt (1 + ε))⁻¹ -
        C / (r / (200 * Real.sqrt ε)) -
        (K * ε / r ^ 2) * (r / (200 * Real.sqrt ε))) := by
      rw [heq]
      exact hpos
    exact pos_of_mul_pos_right hmul hr.le
  · rwa [heq]
theorem pgs (K C : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ β ε₀ : ℝ, 0 < β ∧ 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ r : ℝ, 0 < r →
        0 < (r * Real.sqrt (1 + ε))⁻¹ - C / (r / (200 * Real.sqrt ε)) -
          (K * ε / r ^ 2) * (r / (200 * Real.sqrt ε)) ∧
        1 - β ≤ r * ((r * Real.sqrt (1 + ε))⁻¹ -
          C / (r / (200 * Real.sqrt ε)) -
          (K * ε / r ^ 2) * (r / (200 * Real.sqrt ε))) ∧
        2 * β + 5 * ε < α ^ 2 := by
  let β : ℝ := min (α ^ 2 / 8) (1 / 4)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  obtain ⟨δ, hδ, aqE, ko⟩ := wkx K C hβ
  refine ⟨β, min δ (α ^ 2 / 20), hβ, lt_min hδ (by positivity),
    lt_of_le_of_lt (min_le_left _ _) aqE, ?_⟩
  intro ε hε hε₀ r hr
  have h := ko ε hε (hε₀.trans (min_le_left _ _)) r hr
  refine ⟨h.1, h.2, ?_⟩
  have ae6L : β ≤ α ^ 2 / 8 := min_le_left _ _
  have hεbound := hε₀.trans (min_le_right _ _)
  nlinarith [sq_pos_of_pos hα]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.d9
local instance : Bundle.RiemannianBundle
    (aiK : e8 → Type _) :=
  ⟨a6J.toRiemannianMetric⟩
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem fTg
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {k : ℕ} (hk : k ≤ ⌊N.epsilon⁻¹⌋₊) (a : Fin (2 + k) → Fin 3) :
    |abt 0
      (chartAt (Qa ℝ (Fin 2)) q) N.azh k (0, s) a| ≤
        (2 : ℝ) ^ (2 + k) * N.epsilon := by
  let b := ctJ q
    (chartAt (Qa ℝ (Fin 2)) q q, s)
  let : FiniteDimensional ℝ
      (aiK ((chartAt (Qa ℝ (Fin 2)) q).symm
        (chartAt (Qa ℝ (Fin 2)) q q), s)) :=
    Module.Finite.of_basis b
  let T := abt 0
    (chartAt (Qa ℝ (Fin 2)) q) N.azh k
      (chartAt (Qa ℝ (Fin 2)) q q, s)
  have a99 : Matrix.of (fun i j => inner ℝ (b i) (b j)) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) := by
    ext i j
    simp only [Matrix.of_apply, b]
    rw [cgj, cgj]
    change a6J.inner _ _ _ = _
    exact dRn q
      (chartAt (Qa ℝ (Fin 2)) q q, s) i j
  have hnorm := N.jBN (z := (q, s)) hs hk
  have hbound := fgM
    (c00 T b) b N.epsilon_pos.le
  have ate :
      (∑ u : Fin (2 + k) → Fin 3, ∑ v : Fin (2 + k) → Fin 3,
        (∏ i, (Matrix.of (fun j l => inner ℝ (b j) (b l)))⁻¹ (u i) (v i)) *
          c00 T b (fun i => b (u i)) *
            c00 T b (fun i => b (v i))) ≤ N.epsilon ^ 2 := by
    rw [a99]
    simpa only [dRo, akP, T]
      using hnorm.le
  have h := hbound ate (fun i => b (a i))
  simp only [dRo] at h
  have hprod : (∏ i : Fin (2 + k), ‖b (a i)‖) ≤ (2 : ℝ) ^ (2 + k) := by
    calc
      _ ≤ ∏ _i : Fin (2 + k), (2 : ℝ) := Finset.prod_le_prod
        (fun _ _ => norm_nonneg _) (fun i _ =>
          jBO q s (a i))
      _ = _ := by simp
  have hfinal := h.trans (mul_le_mul_of_nonneg_left hprod N.epsilon_pos.le)
  simpa only [T, aLa, mul_comm] using hfinal
omit [Qf M] [Qi M] [T2Space M] [T3Space M] in
theorem fkh (N : d9 g) :
    2 ≤ ⌊N.epsilon⁻¹⌋₊ := by
  apply (Nat.le_floor_iff (inv_nonneg.mpr N.epsilon_pos.le)).mpr
  have h := N.aiJ
  rw [← one_div, le_div_iff₀ N.epsilon_pos]
  norm_num
  linarith
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped BigOperators
namespace PoincareMT
theorem eSD
    (u : ℝ) (q : aZ) (p : n6) (s : ℝ) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) (p + (0, s)) =
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p := by
  ext a b
  simp only [bS4, Prod.fst_add, add_zero]
private theorem lm1
    (u : ℝ) (q : aZ) (p : n6) (s : ℝ)
    (a b : Fin 3) :
    fderiv ℝ (fun x => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) x a b) (p + (0, s)) =
    fderiv ℝ (fun x => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) x a b) p := by
  have h := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun x => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) x a b) (x := p) (0, s)
  simpa only [eSD] using h.symm
theorem fTl
    (u : ℝ) (q : aZ) (p : n6) (s : ℝ)
    (a b d : Fin 3) :
    akc u (chartAt (Qa ℝ (Fin 2)) q)
        (p + (0, s)) a b d =
      akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d := by
  simp only [akc, eSD,
    lm1]
theorem wio
    (q : aZ) (s : ℝ) (a b d : Fin 3) :
    fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s) =
    fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) 0 := by
  have h := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d)
    (x := (0 : n6)) (0, s)
  simpa only [fTl, zero_add] using h.symm
theorem wip :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : aZ) (s : ℝ) (a b d i : Fin 3),
      |fderiv ℝ (fun p => akc 0
          (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s)
          (oK i)| ≤ D := by
  classical
  rcases isEmpty_or_nonempty aZ with he | hn
  · let := he
    exact ⟨1, zero_lt_one, fun q => isEmptyElim q⟩
  let q₀ : aZ := hn.some
  let A : Fin 3 × Fin 3 × Fin 3 × Fin 3 → ℝ := fun a =>
    |fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q₀) p a.1 a.2.1 a.2.2.1) 0
        (oK a.2.2.2)|
  refine ⟨1 + ∑ a, A a, by positivity, ?_⟩
  intro q s a b d i
  rw [wio,
    fgO 0 q₀ q]
  exact (Finset.single_le_sum (f := A) (fun _ _ => abs_nonneg _) (Finset.mem_univ
    (a, b, d, i))).trans (le_add_of_nonneg_left zero_le_one)
end PoincareMT
end
section
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology NNReal
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem jBR {φ : ℝ → ℝ} {a b C : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    (hφ : ContDiff ℝ ∞ φ) (hs : support φ ⊆ Icc a b)
    (hC : 0 ≤ C) (hbound : ∀ s, |deriv φ s| ≤ C)
    (x : M) (v : Qc (𝓡 3) x) :
    |mvfderiv (𝓡 3) (N.boK φ) x v| ≤
      (C / (N.scale * Real.sqrt (1 - N.epsilon))) * g.cV x v := by
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  by_cases hx : x ∈ N.carrier
  · rw [← N.connection.aha, N.fgU N.connection hφ hx]
    simp only [map_smul, smul_apply, smul_eq_mul,
      N.connection.aha, abs_mul]
    have hax : |mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v| ≤
        g.cV x v / (N.scale * Real.sqrt (1 - N.epsilon)) :=
      (le_div_iff₀ xg).mpr (by
      simpa only [mul_comm] using N.es4 hx v)
    calc
      _ ≤ C * (g.cV x v / (N.scale * Real.sqrt (1 - N.epsilon))) :=
        mul_le_mul (hbound _) hax (abs_nonneg _) hC
      _ = _ := by ring
  · let K := N.cO '' (univ ×ˢ Icc a b)
    have hK : Qq K := N.aOz ha hb
    have hxK : x ∉ K := by
      rintro ⟨z, hz, rfl⟩
      exact hx (N.acj ⟨mem_univ _, ha.trans_le hz.2.1,
        hz.2.2.trans_lt hb⟩)
    have he : N.boK φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_contra hn
      exact hy (N.pfB hs hn)
    unfold mvfderiv
    rw [he.mfderiv_eq]
    simp only [mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply, abs_zero]
    exact mul_nonneg (div_nonneg hC xg.le) (Real.sqrt_nonneg _)
theorem whC [Qv M]
    {φ : ℝ → ℝ} {a b C : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    (hφ : ContDiff ℝ ∞ φ) (hs : support φ ⊆ Icc a b)
    (hC : 0 < C) (hbound : ∀ s, |deriv φ s| ≤ C) (x y : M) :
    |N.boK φ x - N.boK φ y| ≤
      (C / (N.scale * Real.sqrt (1 - N.epsilon))) * (g.edist x y).toReal := by
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  let K : ℝ≥0 := ⟨C / (N.scale * Real.sqrt (1 - N.epsilon)),
    (div_pos hC xg).le⟩
  exact g.dyE
    ((N.jBQ ha hb hφ hs).of_le (by simp))
    (K := K) (div_pos hC xg)
    (N.jBR ha hb hφ hs hC.le hbound) x y
end PoincareMT.d9
end
end
section
noncomputable section
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem eQk (q r : aZ) {a : ℝ}
    (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    g.edist (N.cO (q, a)) (N.cO (r, a)) ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi) := by
  have jU (q : aZ) :
      Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO (q, a) :=
    N.acz.contMDiffAt
      (N.aJf.mem_nhds ⟨mem_univ q, ha⟩)
  let F : aZ → M := fun q => N.cO (q, a)
  have hF : Qg (𝓡 2) (𝓡 3) 1 F := by
    intro q
    exact ((jU q).comp q
      (contMDiffAt_id.prodMk contMDiffAt_const)).of_le (by simp)
  have hderiv (q : aZ) (v : Qc (𝓡 2) q) :
      mfderiv (𝓡 2) (𝓡 3) F q v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, a) (v, 0) := by
    dsimp only [TangentSpace] at v ⊢
    change mfderiv (𝓡 2) (𝓡 3)
      (N.cO ∘ fun q : aZ => (q, a)) q v = _
    have h := mfderiv_comp_apply q ((jU q).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
    simp only [id_eq, mfderiv_prod_left] at h
    exact h
  let C := N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2
  have aeB : 0 ≤ 1 + N.epsilon := by linarith [N.epsilon_pos]
  have hC : 0 < C := mul_pos (mul_pos N.iO
    (Real.sqrt_pos.mpr (by linarith [N.epsilon_pos]))) (Real.sqrt_pos.mpr (by norm_num))
  have cSy : C ^ 2 = (1 + N.epsilon) * N.scale ^ 2 * 2 := by
    dsimp [C]
    rw [mul_pow, mul_pow, Real.sq_sqrt aeB, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hbound (q : aZ) (v : Qc (𝓡 2) q) :
      g.inner (F q) (mfderiv (𝓡 2) (𝓡 3) F q v)
        (mfderiv (𝓡 2) (𝓡 3) F q v) ≤
        C ^ 2 * (ady 2).inner q v v := by
    have h := (N.bAA (z := (q, a)) ha (v, 0)).2
    rw [hderiv, cSy]
    simpa only [oP, ada,
      buU, RiemannianMetric.a8E,
      sub_zero, mul_one, zero_mul, add_zero, mul_assoc] using h
  have hdist := (ady 2).bSm
    g hF hC hbound q r
  have hpi : (ady 2).edist q r ≤ ENNReal.ofReal Real.pi := by
    rw [Poincare.Geometry.Riemannian.akh.cGd (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (Real.arccos_le_pi _)
  exact hdist.trans (by
    rw [ENNReal.ofReal_mul hC.le]
    exact mul_le_mul' le_rfl hpi)
theorem whX (q r : aZ) :
    g.edist (N.cO (q, 0)) (N.cO (r, 0)) ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi) :=
  N.eQk q r
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
theorem pfH {x y : M}
    (hx : x ∈ N.lK) (hy : y ∈ N.lK) :
    g.edist x y ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi) := by
  rw [N.amF] at hx hy
  rcases hx with ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩
  rcases hy with ⟨⟨r, b⟩, ⟨_, hb⟩, rfl⟩
  have ha0 : a = 0 := ha
  have hb0 : b = 0 := hb
  subst a
  subst b
  exact N.whX q r
theorem bR1 {x y : M}
    (hx : x ∈ N.lK) (hy : y ∈ N.lK) :
    g.edist x y ≤ ENNReal.ofReal ((2 * Real.pi) * N.scale) := by
  apply (N.pfH hx hy).trans
  apply ENNReal.ofReal_le_ofReal
  have hs : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt (1 + N.epsilon) * Real.sqrt 2) ^ 2 =
        (1 + N.epsilon) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos]),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [N.aiJ, mul_nonneg (Real.sqrt_nonneg (1 + N.epsilon))
      (Real.sqrt_nonneg 2)]
  have h := mul_le_mul_of_nonneg_left hs N.iO.le
  nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
theorem dCf (q : aZ) {a b : ℝ}
    (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hb : b ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    g.edist (N.cO (q, a)) (N.cO (q, b)) ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * |b - a|) := by
  let γ : ℝ → M := fun t => N.cO (q, t)
  have hγ : Qh 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ
      (Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    N.acz.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ ht => ⟨mem_univ _, ht⟩)
  have oM (t : ℝ) (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) ≤
        N.scale * Real.sqrt (1 + N.epsilon) := by
    have jU : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        N.cO (q, t) := N.acz.contMDiffAt
      (N.aJf.mem_nhds ⟨mem_univ q, ht⟩)
    have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1 =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, t) (0, 1) := by
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (N.cO ∘ fun t : ℝ => (q, t)) t 1 = _
      rw [mfderiv_comp_apply t (jU.mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
      simp only [mfderiv_prod_right]
      rfl
    have h := (N.bAA (z := (q, t)) ht (0, 1)).2
    have hinner : g.inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) ≤
          (N.scale * Real.sqrt (1 + N.epsilon)) ^ 2 := by
      rw [hd, mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos])]
      simpa only [oP, ada,
        buU, RiemannianMetric.a8E,
        map_zero, inner_zero_left, mul_zero, zero_mul, zero_add, one_mul, mul_one,
        mul_comm] using h
    exact (Real.sqrt_le_sqrt hinner).trans_eq
      (Real.sqrt_sq (mul_nonneg N.iO.le (Real.sqrt_nonneg _)))
  have aj4 {a b : ℝ} (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
      (hb : b ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (hab : a ≤ b) :
      g.edist (γ a) (γ b) ≤
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * (b - a)) := by
    apply g.eo7 hab isOpen_Ioo
      (fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩) hγ
      (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
    exact fun t ht => oM t ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  rcases le_total a b with hab | hba
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using aj4 ha hb hab
  · let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hcomm : g.edist (γ a) (γ b) = g.edist (γ b) (γ a) :=
      Manifold.riemannianEDist_comm
    change g.edist (γ a) (γ b) ≤ _
    rw [hcomm, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact aj4 hb ha hba
theorem lFO {x y : M}
    (hx : x ∈ N.carrier) (hy : y ∈ N.lK) :
    g.edist x y ≤
      ENNReal.ofReal ((2 * Real.pi + 2 * |(N.dD x).2|) * N.scale) := by
  have jg := N.iO
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have jU : N.cO z = x := by
    have h := congrArg Subtype.val (N.dD_right x hx)
    rwa [N.cO_eq] at h
  have agO : N.cO (z.1, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have aIm := N.dCf z.1 hz hzero
  simp only [zero_sub, abs_neg] at aIm
  rw [Prod.eta z, jU] at aIm
  have hroot : Real.sqrt (1 + N.epsilon) ≤ 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon), N.aiJ]
  have mJ : N.scale * Real.sqrt (1 + N.epsilon) * |z.2| ≤
      2 * |z.2| * N.scale := by
    calc
      _ ≤ N.scale * 2 * |z.2| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hroot N.iO.le) (abs_nonneg _)
      _ = _ := by ring
  calc
    g.edist x y ≤ g.edist x (N.cO (z.1, 0)) +
        g.edist (N.cO (z.1, 0)) y := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (2 * |z.2| * N.scale) +
        ENNReal.ofReal ((2 * Real.pi) * N.scale) :=
      add_le_add (aIm.trans (ENNReal.ofReal_le_ofReal mJ))
        (N.bR1 agO hy)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
theorem toReal_edist_central_sphere_le_of_mem_carrier {x y : M}
    (hx : x ∈ N.carrier) (hy : y ∈ N.lK) :
    (g.edist x y).toReal ≤
      (2 * Real.pi + 2 * |(N.dD x).2|) * N.scale := by
  have jg := N.iO
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (N.lFO hx hy)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h
theorem toReal_edist_central_sphere_le_of_abs_axis_le_one {x y : M}
    (hx : x ∈ N.carrier) (hy : y ∈ N.lK)
    (mJ : |(N.dD x).2| ≤ 1) :
    (g.edist x y).toReal ≤ (2 * Real.pi + 2) * N.scale := by
  apply (N.toReal_edist_central_sphere_le_of_mem_carrier hx hy).trans
  exact mul_le_mul_of_nonneg_right (by linarith) N.iO.le
theorem eSf {x : M} (hx : x ∈ N.carrier) :
    g.edist N.center x ≤
      ENNReal.ofReal ((2 * Real.pi + 2 * N.epsilon⁻¹) * N.scale) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z := N.dD x
  have jg := N.iO
  have hepsilon := N.epsilon_pos
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have jU : N.cO z = x := by
    have h := congrArg Subtype.val (N.dD_right x hx)
    rwa [N.cO_eq] at h
  have agO : N.cO (z.1, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have aIm := N.dCf z.1 hzero hz
  simp only [sub_zero] at aIm
  rw [Prod.eta z, jU] at aIm
  have hroot : Real.sqrt (1 + N.epsilon) ≤ 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon), N.aiJ]
  have mJ : N.scale * Real.sqrt (1 + N.epsilon) * |z.2| ≤
      2 * N.epsilon⁻¹ * N.scale := by
    have fe4 : |z.2| ≤ N.epsilon⁻¹ := (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
    calc
      _ ≤ N.scale * 2 * N.epsilon⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hroot N.iO.le) fe4
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    g.edist N.center x ≤ g.edist N.center (N.cO (z.1, 0)) +
        g.edist (N.cO (z.1, 0)) x := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal ((2 * Real.pi) * N.scale) +
        ENNReal.ofReal (2 * N.epsilon⁻¹ * N.scale) :=
      add_le_add (N.bR1
        N.aay agO)
        (aIm.trans (ENNReal.ofReal_le_ofReal mJ))
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
end PoincareMT.d9
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
omit [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M] in
private theorem lFK
    {γ : ℝ → M} {L : ℝ} (hL : 0 ≤ L)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K)
    (hγ : Qj γ (Icc 0 L)) (hstart : γ 0 ∈ U) (hout : γ L ∉ K) :
    ∃ t ∈ Ioc 0 L, γ t ∈ K ∧ γ t ∉ U ∧ MapsTo γ (Ico 0 t) U := by
  let S : Set ℝ := Icc 0 L ∩ γ ⁻¹' Uᶜ
  have aNE : IsClosed S :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl
  have hSne : S.Nonempty := ⟨L, ⟨⟨hL, le_rfl⟩, fun h => hout (hUK h)⟩⟩
  have bqa : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  let t := sInf S
  have htS : t ∈ S := aNE.csInf_mem hSne bqa
  have ht : t ∈ Ioc 0 L := ⟨lt_of_le_of_ne htS.1.1 (by
    intro heq
    exact htS.2 (heq ▸ hstart)), htS.1.2⟩
  have aeP : MapsTo γ (Ico 0 t) U := by
    intro s hs
    by_contra hnot
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hnot⟩
    exact (not_le_of_gt hs.2) (csInf_le bqa hsS)
  have htK : γ t ∈ K := by
    have hpre : IsClosed (Icc 0 L ∩ γ ⁻¹' K) :=
      hγ.preimage_isClosed_of_isClosed isClosed_Icc hK
    have hsub : Ico 0 t ⊆ Icc 0 L ∩ γ ⁻¹' K :=
      fun s hs => ⟨⟨hs.1, hs.2.le.trans ht.2⟩, hUK (aeP hs)⟩
    have hmem : t ∈ Icc 0 L ∩ γ ⁻¹' K := by
      apply hpre.closure_subset_iff.mpr hsub
      rw [closure_Ico (ne_of_lt ht.1)]
      exact ⟨ht.1.le, le_rfl⟩
    exact hmem.2
  exact ⟨t, ht, htK, htS.2, aeP⟩
omit [Qf M] [Qi M] [T2Space M] [T3Space M] in
theorem bPx {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) {x : M} :
    x ∈ N.cO '' (univ ×ˢ Icc a b) ↔
      x ∈ N.carrier ∧ (N.dD x).2 ∈ Icc a b := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzN : z ∈ N.acG :=
      ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
    refine ⟨N.acj hzN, ?_⟩
    rw [N.aib hzN]
    exact hz.2
  · rintro ⟨hx, mJ⟩
    exact ⟨N.dD x, ⟨mem_univ _, mJ⟩,
      N.aif hx⟩
theorem dCd {γ : ℝ → M} {L a b : ℝ}
    (hL : 0 ≤ L) (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    (hγ : Qj γ (Icc 0 L)) (hstart : γ 0 ∈ N.region a b)
    (hout : γ L ∉ N.cO '' (univ ×ˢ Icc a b)) :
    ∃ t ∈ Ioc 0 L, MapsTo γ (Icc 0 t) N.carrier ∧
      ((N.dD (γ t)).2 = a ∨ (N.dD (γ t)).2 = b) ∧
      MapsTo γ (Ico 0 t) (N.region a b) := by
  have hsub : N.region a b ⊆ N.cO '' (univ ×ˢ Icc a b) := by
    intro x hx
    exact (N.bPx ha hb).mpr ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  obtain ⟨t, ht, htK, htU, aeP⟩ := lFK
    hL (N.a5F a b) (N.aOz ha hb).isClosed
    hsub hγ hstart hout
  have evm := (N.bPx ha hb).mp htK
  refine ⟨t, ht, ?_, ?_, aeP⟩
  · intro s hs
    rcases hs.2.eq_or_lt with rfl | hst
    · exact evm.1
    · exact (aeP ⟨hs.1, hst⟩).1
  · by_contra hne
    push Not at hne
    exact htU ⟨evm.1, lt_of_le_of_ne evm.2.1 hne.1.symm,
      lt_of_le_of_ne evm.2.2 hne.2⟩
theorem gDt {γ : ℝ → M} {L : ℝ}
    (hL : 0 ≤ L) (hε : N.epsilon ≤ 1 / 4)
    (hγ : Qj γ (Icc 0 L)) (hstart : γ 0 ∈ N.carrier)
    (cg5 : |(N.dD (γ 0)).2| ≤ 1)
    (hout : γ L ∉ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2))) :
    ∃ t ∈ Ioc 0 L, MapsTo γ (Icc 0 t) N.carrier ∧
      |(N.dD (γ t)).2| = N.epsilon⁻¹ / 2 ∧
      MapsTo γ (Ico 0 t) (N.region (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) := by
  have hi : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hi4 : 4 ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  have ha : -N.epsilon⁻¹ < -N.epsilon⁻¹ / 2 := by linarith
  have hb : N.epsilon⁻¹ / 2 < N.epsilon⁻¹ := by linarith
  have cAg : γ 0 ∈ N.region (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2) :=
    ⟨hstart, by linarith [(abs_le.mp cg5).1], by linarith [(abs_le.mp cg5).2]⟩
  obtain ⟨t, ht, o7, fq, aeP⟩ :=
    N.dCd hL ha hb hγ cAg hout
  refine ⟨t, ht, o7, ?_, aeP⟩
  rcases fq with fq | fq
  · rw [fq, abs_of_neg (by linarith)]
    ring
  · rw [fq, abs_of_pos (by positivity)]
omit [T2Space M] in
theorem iok {γ : ℝ → M} {L : ℝ}
    (hL : 0 ≤ L) (hγ : g.og γ (Icc 0 L))
    (o7 : MapsTo γ (Icc 0 L) N.carrier)
    (oM : ∀ t ∈ Icc 0 L,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1) :
    |(N.dD (γ L)).2 - (N.dD (γ 0)).2| ≤
      (N.scale * Real.sqrt (1 - N.epsilon))⁻¹ * L := by
  let f : ℝ → ℝ := fun t => (N.dD (γ t)).2
  let v : ℝ → ℝ := fun t =>
    mvfderiv (𝓡 3) (fun x => (N.dD x).2) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
  have hv (t : ℝ) (ht : t ∈ Icc 0 L) : Qn f (v t) t := by
    have hi := (N.afX.contMDiffAt
      (N.rO.mem_nhds (o7 ht))).snd.mdifferentiableAt (by simp)
    have hg := (hγ.contMDiffAt ht).mdifferentiableAt one_ne_zero
    have hd := (hi.hasMFDerivAt.comp t hg.hasMFDerivAt).hasFDerivAt.hasDerivAt
    exact hd
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  have hbound (t : ℝ) (ht : t ∈ Ico 0 L) :
      ‖v t‖ ≤ (N.scale * Real.sqrt (1 - N.epsilon))⁻¹ := by
    have ht' : t ∈ Icc 0 L := ⟨ht.1, ht.2.le⟩
    have h := N.es4 (o7 ht')
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
    rw [oM t ht'] at h
    rw [Real.norm_eq_abs]
    simpa only [mul_one] using (le_inv_mul_iff₀ xg).mpr h
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hv t ht).hasDerivWithinAt) hbound L ⟨hL, le_rfl⟩
  simpa only [Real.norm_eq_abs, sub_zero] using h
omit [T2Space M] in
theorem whN {γ : ℝ → M} {L : ℝ}
    (hL : 0 ≤ L) (hε : N.epsilon ≤ 1 / 4)
    (hγ : g.og γ (Icc 0 L))
    (o7 : MapsTo γ (Icc 0 L) N.carrier)
    (oM : ∀ t ∈ Icc 0 L,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1)
    (cg5 : |(N.dD (γ 0)).2| ≤ 1)
    (lFI : |(N.dD (γ L)).2| = N.epsilon⁻¹ / 2) :
    N.scale / (100 * N.epsilon) < L := by
  have hr := N.iO
  have he := N.epsilon_pos
  have hroot : 1 / 2 ≤ Real.sqrt (1 - N.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) := by positivity
  have aWY := N.iok hL hγ o7 oM
  have abK : N.scale * Real.sqrt (1 - N.epsilon) *
      |(N.dD (γ L)).2 - (N.dD (γ 0)).2| ≤ L :=
    (le_inv_mul_iff₀ xg).mp aWY
  have adp := abs_sub_abs_le_abs_sub
    (N.dD (γ L)).2 (N.dD (γ 0)).2
  rw [lFI] at adp
  have hinv : N.epsilon⁻¹ * N.epsilon = 1 := inv_mul_cancel₀ he.ne'
  have hdiff : 1 / (4 * N.epsilon) ≤
      |(N.dD (γ L)).2 - (N.dD (γ 0)).2| := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * N.epsilon)).mpr
    have h := mul_le_mul_of_nonneg_right adp he.le
    have h0 := mul_le_mul_of_nonneg_right cg5 he.le
    nlinarith
  have nW : N.scale / (8 * N.epsilon) ≤ L := by
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hroot hr.le) hdiff
      (by positivity) (by positivity : 0 ≤ N.scale * Real.sqrt (1 - N.epsilon))
    have heq : (N.scale * (1 / 2)) * (1 / (4 * N.epsilon)) =
        N.scale / (8 * N.epsilon) := by ring
    rw [heq] at hm
    exact hm.trans abK
  apply lt_of_lt_of_le _ nW
  exact div_lt_div_of_pos_left hr (by positivity) (by linarith)
theorem whF {γ : ℝ → M} {L : ℝ}
    (hL : 0 ≤ L) (hε : N.epsilon ≤ 1 / 4)
    (hγ : g.og γ (Icc 0 L))
    (oM : ∀ t ∈ Icc 0 L,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1)
    (hstart : γ 0 ∈ N.carrier)
    (cg5 : |(N.dD (γ 0)).2| ≤ 1)
    (hout : γ L ∉ N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2))) :
    ∃ t ∈ Ioc 0 L, N.scale / (100 * N.epsilon) < t ∧
      MapsTo γ (Icc 0 t) N.carrier ∧
      |(N.dD (γ t)).2| = N.epsilon⁻¹ / 2 ∧
      MapsTo γ (Ico 0 t) (N.region (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) := by
  have hcont : Qj γ (Icc 0 L) :=
    fun t ht => (hγ.contMDiffAt ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, o7, mJ, aeP⟩ :=
    N.gDt hL hε hcont hstart cg5 hout
  have hsub : Icc 0 t ⊆ Icc 0 L := fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨t, ht, ?_, o7, mJ, aeP⟩
  exact N.whN ht.1.le hε
    (fun s hs => hγ s (hsub hs)) o7 (fun s hs => oM s (hsub hs)) cg5 mJ
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem evg
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    {t r C : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k : ℕ in atTop,
      (S.flow (G.subsequence k)).awj t r ⊆
        (fun x => ((G.embedding k).toFun (t, x)).2) '' G.m4.awj t (C * r) := by
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) G.f9.carrier := G.f9.chartedSpace
  let : Qe (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let : T3Space G.f9.carrier := G.f9.t3Space
  let g := G.m4.w9 t
  let R := C * r + 1
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hR : 0 < R := by dsimp [R]; positivity
  have hcompact : Qq (closure (g.ball G.m4.base R)) :=
    g.aLd hcomplete G.m4.base R
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  have hε : 0 < 1 - C⁻¹ ^ 2 := by
    have hi : 0 < C⁻¹ := inv_pos.mpr hCpos
    have hi1 : C⁻¹ < 1 := (inv_lt_one₀ hCpos).mpr hC
    nlinarith
  filter_upwards [G.gK9 hcompact ht hε,
    eventually_ge_atTop j] with k hk hjk
  let D := S.carrier (G.subsequence k)
  let : Qb D.carrier := D.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qe (𝓡 n) ∞ D.carrier := D.isManifold
  let : T3Space D.carrier := D.t3Space
  let h := (S.flow (G.subsequence k)).w9 t
  let e := (G.embedding k).baT (G.ae9 k) ht
  have hsource : closure (g.ball G.m4.base R) ⊆ e.source :=
    hj.trans (G.auQ hjk)
  have he : Qh (𝓡 n) (𝓡 n) ∞ e e.source :=
    fun x hx => ((G.embedding k).aVQ (G.ae9 k) ht hx).contMDiffWithinAt
  have hei : ∀ y ∈ e.target, Ql (𝓡 n) (𝓡 n) ∞ e.symm y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (G.embedding k).cBx (G.ae9 k) ht hx
  have cy6 : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), fun y hy =>
      (hei                     y hy).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  have hbound : ∀ y ∈ e '' closure (g.ball G.m4.base R),
      ∀ v : Qc (𝓡 n) y,
      g.cV (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) ≤ C * h.cV y v := by
    rintro y ⟨x, hx, rfl⟩ v
    have hy := e.map_source (hsource hx)
    have wL := congrArg (fun L => L v) (cy6.comp_symm_deriv hy)
    simp only [ContinuousLinearMap.comp_apply] at wL
    have nW := (hk x hx (mfderiv (𝓡 n) (𝓡 n) e.symm (e x) v)).1
    have hleft := e.left_inv (hsource hx)
    have hq : C⁻¹ ^ 2 * g.inner x
        (mfderiv (𝓡 n) (𝓡 n) e.symm (e x) v)
        (mfderiv (𝓡 n) (𝓡 n) e.symm (e x) v) ≤ h.inner (e x) v v := by
      change (1 - (1 - C⁻¹ ^ 2)) * g.inner x _ _ ≤ h.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x _) (mfderiv (𝓡 n) (𝓡 n) e x _) at nW
      rw [hleft] at wL
      change mfderiv (𝓡 n) (𝓡 n) e x
        (mfderiv (𝓡 n) (𝓡 n) e.symm (e x) v) = v at wL
      rw [wL] at nW
      simpa only [sub_sub_cancel] using nW
    have eox := mul_le_mul_of_nonneg_left hq (sq_nonneg C)
    have hinv : C ^ 2 * C⁻¹ ^ 2 = 1 := by field_simp
    rw [← mul_assoc, hinv, one_mul] at eox
    rw [hleft]
    change Real.sqrt _ ≤ C * Real.sqrt _
    rw [← Real.sqrt_sq hCpos.le, ← Real.sqrt_mul (sq_nonneg C)]
    exact Real.sqrt_le_sqrt eox
  have hcover := g.dcr h e
    G.m4.base (r := r) hR hCpos (by dsimp [R]; linarith) hcompact hsource
    (fun y hy => (hei y hy).of_le (by simp)) hbound
  have hbase : e G.m4.base = (S.flow (G.subsequence k)).base :=
    congrArg Prod.snd (G.iCF hT k ht)
  rw [hbase] at hcover
  change h.ball (S.flow (G.subsequence k)).base r ⊆ e '' g.ball G.m4.base (C * r)
  exact hcover
end PoincareMT.adL
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem zoI
    (g : RiemannianMetric n M) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcompact : Qq (closure (g.ball p R))) :
    g.e6 {q | g.edist p q = ENNReal.ofReal r} = 0 := by
  have hR : 0 < R := hr.trans hrR
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p hR hcompact
  have hcover := Poincare.aCt.fb8
    g p hR hcompact L e hL he0 hed (fun v hv => (ow v hv).1)
  have hsub : {q | g.edist p q = ENNReal.ofReal r} ⊆
      e '' Metric.sphere (0 : Qa ℝ (Fin n)) r := by
    intro q hq
    have hqR : q ∈ g.ball p R := by
      change g.edist p q < ENNReal.ofReal R
      rw [hq]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR
    rw [← hcover] at hqR
    obtain ⟨v, hv, rfl⟩ := hqR
    refine ⟨v, ?_, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg v) hr.le).mp (hv.2.symm.trans hq)
  apply measure_mono_null hsub
  apply g.obJ
  · intro v hv
    apply (he.contMDiffAt (Metric.isOpen_ball.mem_nhds ?_)).mdifferentiableAt
      (by simp)
    rw [Metric.mem_ball, dist_zero_right]
    have hv' : ‖v‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hv
    rwa [hv']
  · exact Measure.addHaar_sphere_of_ne_zero volume 0 hr.ne'
theorem zoJ
    (g : RiemannianMetric n M) (hcomplete : mC g) (p : M)
    {r : ℝ} (hr : 0 < r) :
    g.e6 {q | g.edist p q = ENNReal.ofReal r} = 0 :=
  g.zoI p hr (lt_add_one r)
    (g.aLd hcomplete p (r + 1))
theorem jZ4
    (g : RiemannianMetric n M) (hcomplete : mC g) (p : M)
    {r : ℝ} (hr : 0 < r) :
    Qz (fun s : ℝ => g.e6 (g.ball p s)) r := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hball (s : ℝ) : MeasurableSet (g.ball p s) :=
    (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  have hfinite : g.e6 (g.ball p (r + 1)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_closure : g.ball p (r + 1) ⊆ _))
      (g.cy3
        (g.aLd hcomplete p (r + 1)))).ne
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 r) (hball r) hball
    (hball (r + 1)) hfinite
  · filter_upwards [eventually_lt_nhds (lt_add_one r)] with s hs q hq
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hs.le)
  · have hae : ∀ᵐ q ∂g.e6, g.edist p q ≠ ENNReal.ofReal r := by
      simpa only [ae_iff, not_not] using
        g.zoJ hcomplete p hr
    filter_upwards [hae] with q hq
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · filter_upwards [(ENNReal.continuous_ofReal.tendsto r).eventually_const_lt hlt]
        with s hs
      exact iff_of_true hs hlt
    · filter_upwards [(ENNReal.continuous_ofReal.tendsto r).eventually_lt_const hgt]
        with s hs
      exact iff_of_false (not_lt_of_ge hs.le) (not_lt_of_ge hgt.le)
theorem yFn
    (g : RiemannianMetric n M) (hcomplete : mC g) (p : M)
    {r : ℝ} (hr : 0 < r) :
    Qz (fun s : ℝ => (g.e6 (g.ball p s)).toReal) r := by
  apply (ENNReal.continuousAt_toReal ?_).comp
    (g.jZ4 hcomplete p hr)
  exact (lt_of_le_of_lt (measure_mono (subset_closure : g.ball p r ⊆ _))
    (g.cy3
      (g.aLd hcomplete p r))).ne
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open scoped ContDiff BigOperators
namespace PoincareMT.aaI
open abq
variable {E P : Type*} [Qk E] [InnerProductSpace ℝ E]
  [Qk P] [Qs ℝ P]
theorem eTD {n : ℕ} (b : Qx (Fin n) ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    B = ∑ i, ∑ j, B (b i) (b j) • (innerSL ℝ (b i)).smulRight (innerSL ℝ (b j)) := by
  classical
  ext u v
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
    Finset.mul_sum, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem es5 {n : ℕ}
    (b : Qx (Fin n) ℝ E) {F : P → E →L[ℝ] E →L[ℝ] ℝ} {x : P}
    (hF : Qw ℝ ∞ F x) (m : ℕ) {C : ℝ}
    (h : ∀ i j, ‖iteratedFDeriv ℝ m (fun y => F y (b i) (b j)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ n * n * C := by
  classical
  let : Qk (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qs ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : Qk (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qs ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have hm : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  let c (i j : Fin n) (y : P) := F y (b i) (b j)
  have hc (i j) : Qw ℝ ∞ (c i j) x :=
    (hF.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  let f (i j : Fin n) (y : P) :=
    c i j y • (innerSL ℝ (b i)).smulRight (innerSL ℝ (b j))
  have hf (i j) : Qw ℝ ∞ (f i j) x := (hc i j).smul contDiffAt_const
  have hb (i j) : ‖iteratedFDeriv ℝ m (f i j) x‖ ≤ C := by
    let L : ℝ →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight
        ((innerSL ℝ (b i)).smulRight (innerSL ℝ (b j)))
    have hL : ‖L‖ = 1 := by
      simp only [L, ContinuousLinearMap.norm_smulRight_apply,
        ContinuousLinearMap.norm_id, innerSL_apply_norm, b.norm_eq_one, mul_one]
    have hh := L.norm_iteratedFDeriv_comp_left (hc i j) hm
    rw [hL, one_mul] at hh
    exact hh.trans (h i j)
  have hi (i) := cyM
    (fun j => (hf i j).of_le hm) (hb i)
  have hall := cyM
    (fun i => ContDiffAt.sum (fun j _ => (hf i j).of_le hm)) hi
  have he : (fun y => ∑ i, ∑ j, f i j y) = F :=
    funext fun y => (eTD b (F y)).symm
  rw [he] at hall
  simpa only [Fintype.card_fin, mul_assoc] using hall
end PoincareMT.aaI
end
end
section
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aaI
open abq aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem zmv (D : aO g)
    (b : Qx (Fin n) ℝ (Qa ℝ (Fin n)))
    (l : ℕ) (J : Fin (4 + l) → Fin n) (x : Qa ℝ (Fin n))
    {c K : ℝ} (_hc : 0 ≤ c) (hK : 0 ≤ K)
    (d7 : ∀ v, g.cV x v ≤ c * ‖v‖)
    (kq : D.aah l x ≤ K) :
    |bTU D l (fun j => b (J j)) x| ≤ K * c ^ (4 + l) := by
  obtain ⟨A, hA⟩ := (D.bdw
    D.cYF l).1 x
  have heval := bSa g _ x A hA (fun j => b (J j))
  have hprod : (∏ j : Fin (4 + l), g.cV x (b (J j))) ≤ c ^ (4 + l) := by
    calc
      _ ≤ ∏ _j : Fin (4 + l), c := Finset.prod_le_prod
        (fun _ _ => Real.sqrt_nonneg _) (fun j _ => by
          simpa only [RiemannianMetric.cV, b.norm_eq_one, mul_one] using
            d7 (b (J j)))
      _ = _ := by simp
  exact heval.trans (mul_le_mul kq hprod
    (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) hK)
theorem qkg
    (D : aO g)
    (b : Qx (Fin n) ℝ (Qa ℝ (Fin n)))
    (l q : ℕ) (B C C' : ℕ → ℝ) (x : Qa ℝ (Fin n))
    (hB : ∀ j ≤ q, ∀ i a u, ‖iteratedFDeriv ℝ j
      (fun y => b.repr (aaZ g.jd y u (b i)) a) x‖ ≤
        B j * ‖u‖)
    (hC : ∀ j ≤ q, ∀ J : Fin (4 + l) → Fin n,
      ‖iteratedFDeriv ℝ j (bTU D l (fun i => b (J i))) x‖ ≤ C j)
    (hC' : ∀ J : Fin (4 + (l + 1)) → Fin n,
      ‖iteratedFDeriv ℝ q (bTU D (l + 1) (fun i => b (J i))) x‖ ≤ C' q)
    (J : Fin (4 + l) → Fin n) :
    ‖iteratedFDeriv ℝ (q + 1) (bTU D l (fun i => b (J i))) x‖ ≤
      n * |C' q| + n * (4 + l) * bB8 q B C := by
  classical
  let Γ := aaZ g.jd
  have hΓ : ContDiff ℝ ∞ Γ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact aOg (g.afL y)
      (g.akx y)
  have hq : (q : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl q
  let K (m : ℕ) (Q : Fin (4 + m) → Fin n) :=
    bTU D m (fun j => b (Q j))
  have hK (m : ℕ) (Q : Fin (4 + m) → Fin n) : ContDiff ℝ q (K m Q) :=
    (j4o D m _).of_le hq
  have hω (i a u) : ContDiff ℝ q (fun y => b.repr (Γ y u (b i)) a) := by
    have h := (innerSL ℝ (b a)).contDiff.comp
      ((hΓ.clm_apply (contDiff_const (c := u))).clm_apply (contDiff_const (c := b i)))
    simpa only [OrthonormalBasis.repr_apply_apply, innerSL_apply_apply,
      Function.comp_def] using h.of_le hq
  apply nZc isOpen_univ
    (j4o D l _).contDiffOn (mem_univ x) q
    (by have := eJp q B C; positivity)
  intro u
  let f₁ (a : Fin n) (y : Qa ℝ (Fin n)) :=
    b.repr u a * K (l + 1) (Fin.cons a J) y
  let f₂ (i : Fin (4 + l)) (a : Fin n) (y : Qa ℝ (Fin n)) :=
    b.repr (Γ y u (b (J i))) a * K l (Function.update J i a) y
  have hf₁ (a) : ContDiff ℝ q (f₁ a) := contDiff_const.mul (hK _ _)
  have hf₂ (i a) : ContDiff ℝ q (f₂ i a) := (hω (J i) a u).mul (hK _ _)
  have h₁ (a) : ‖iteratedFDeriv ℝ q (f₁ a) x‖ ≤ |C' q| * ‖u‖ := by
    have azW : |b.repr u a| ≤ ‖u‖ := by
      simpa only [OrthonormalBasis.repr_apply_apply, b.norm_eq_one, one_mul] using
        abs_real_inner_le_norm (b a) u
    change ‖iteratedFDeriv ℝ q (fun y => b.repr u a • K (l + 1) (Fin.cons a J) y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hK _ _).contDiffAt, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ‖u‖ * |C' q| := mul_le_mul azW ((hC' _).trans (le_abs_self _))
        (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have h₂ (i a) : ‖iteratedFDeriv ℝ q (f₂ i a) x‖ ≤ bB8 q B C * ‖u‖ :=
    gok isOpen_univ (hω (J i) a u).contDiffOn
      (hK _ _).contDiffOn (mem_univ x) B C (norm_nonneg _)
      (fun j hj => hB j hj (J i) a u) (fun j hj => hC j hj _)
  have hs₁ : Qw ℝ q (fun y => ∑ a, f₁ a y) x :=
    ContDiffAt.sum (fun a _ => (hf₁ a).contDiffAt)
  have hs₂ (i) : Qw ℝ q (fun y => ∑ a, f₂ i a y) x :=
    ContDiffAt.sum (fun a _ => (hf₂ i a).contDiffAt)
  have hsum₁ := cyM (fun a => (hf₁ a).contDiffAt) h₁
  have hsum₂ (i) := cyM (fun a => (hf₂ i a).contDiffAt) (h₂ i)
  have kOE := cyM hs₂ hsum₂
  have heq : (fun y => fderiv ℝ (K l J) y u) =
      (fun y => (∑ a, f₁ a y) + ∑ i, ∑ a, f₂ i a y) := by
    funext y
    exact ptW D b l J y u
  change ‖iteratedFDeriv ℝ q (fun y => fderiv ℝ (K l J) y u) x‖ ≤ _
  rw [heq, fun_iteratedFDeriv_add_apply hs₁ (ContDiffAt.sum (fun i _ => hs₂ i))]
  refine (norm_add_le _ _).trans ((add_le_add hsum₁ kOE).trans_eq ?_)
  simp only [Fintype.card_fin]
  push_cast
  ring
end PoincareMT.aaI
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qf M] [Qi M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem pgS
    (F : bY n M J) {α β : ℝ}
    (ht : ∀ τ ∈ Icc α β, -τ ∈ interior J)
    {u : M × ℝ → ℝ} (hu : Qj u (univ ×ˢ Icc α β))
    {χ : M → ℝ} (hχ : Qt χ) (hc : HasCompactSupport χ) :
    Qj (fun τ => ∫ x, u (x, τ) * χ x
      ∂(F.metric (-τ)).e6) (Icc α β) := by
  apply F.pgX ht hc.isCompact
    (hu.mul (hχ.comp continuous_fst).continuousOn)
  intro τ hτ x hx
  change u (x, τ) * χ x = 0
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
theorem wlB
    (F : bY n M J) {α β V : ℝ} (hV : 0 ≤ V)
    (ht : ∀ τ ∈ Icc α β, -τ ∈ interior J)
    {u : M × ℝ → ℝ} (hu : Qj u (univ ×ˢ Icc α β))
    (hu0 : ∀ τ ∈ Icc α β, ∀ x, 0 ≤ u (x, τ))
    (al5 : ∀ τ ∈ Icc α β,
      Integrable (fun x => u (x, τ)) (F.metric (-τ)).e6 ∧
      (∫ x, u (x, τ) ∂(F.metric (-τ)).e6) = V)
    (χ : ℕ → M → ℝ) (hχ : ∀ j, Qt (χ j))
    (hc : ∀ j, HasCompactSupport (χ j))
    (bn7 : ∀ j x, χ j x ∈ Icc 0 1)
    (d3R : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))
    {θ : ℝ → ℝ} (hθ : Qj θ (Icc α β)) :
    Tendsto (fun j => ∫ τ in Icc α β,
      θ τ * ∫ x, u (x, τ) * χ j x ∂(F.metric (-τ)).e6)
      atTop (𝓝 ((∫ τ in Icc α β, θ τ) * V)) := by
  let m := fun j τ => ∫ x, u (x, τ) * χ j x ∂(F.metric (-τ)).e6
  have hui (τ : ℝ) (hτ : τ ∈ Icc α β) (j : ℕ) :
      Integrable (fun x => u (x, τ) * χ j x) (F.metric (-τ)).e6 := by
    apply (al5 τ hτ).1.mono'
      (((hu.comp_continuous (continuous_id.prodMk continuous_const)
        (fun x => ⟨mem_univ x, hτ⟩)).mul (hχ j)).aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖u (x, τ) * χ j x‖ ≤ u (x, τ)
      rw [Real.norm_of_nonneg (mul_nonneg (hu0 τ hτ x) (bn7 j x).1)]
      exact mul_le_of_le_one_right (hu0 τ hτ x) (bn7 j x).2)
  have hm (j : ℕ) : Qj (m j) (Icc α β) :=
    pgS F ht hu (hχ j) (hc j)
  have hmb (j : ℕ) (τ : ℝ) (hτ : τ ∈ Icc α β) : m j τ ∈ Icc 0 V := by
    refine ⟨integral_nonneg (fun x => mul_nonneg (hu0 τ hτ x) (bn7 j x).1), ?_⟩
    rw [← (al5 τ hτ).2]
    exact integral_mono (hui τ hτ j) (al5 τ hτ).1
      (fun x => mul_le_of_le_one_right (hu0 τ hτ x) (bn7 j x).2)
  have hU6 (τ : ℝ) (hτ : τ ∈ Icc α β) :
      Tendsto (fun j => m j τ) atTop (𝓝 V) := by
    rw [← (al5 τ hτ).2]
    apply tendsto_integral_of_dominated_convergence (fun x => u (x, τ))
    · exact fun j => (hui τ hτ j).aestronglyMeasurable
    · exact (al5 τ hτ).1
    · intro j
      exact ae_of_all _ (fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hu0 τ hτ x) (bn7 j x).1)]
        exact mul_le_of_le_one_right (hu0 τ hτ x) (bn7 j x).2)
    · exact ae_of_all _ (fun x => by simpa only [mul_one] using
        (tendsto_const_nhds.mul       (d3R x)))
  have hconv : Tendsto (fun j => ∫ τ in Icc α β, θ τ * m j τ)
      atTop (𝓝 (∫ τ in Icc α β, θ τ * V)) := by
    apply tendsto_integral_of_dominated_convergence (fun τ => |θ τ| * V)
    · exact fun j => (hθ.mul (hm j)).aestronglyMeasurable measurableSet_Icc
    · exact (hθ.abs.mul_const V).integrableOn_Icc
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmb j τ hτ).1]
      exact mul_le_mul_of_nonneg_left (hmb j τ hτ).2 (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact tendsto_const_nhds.mul (hU6 τ hτ)
  simpa only [integral_mul_const] using hconv
theorem wlu
    (F : bY n M J) {α β V : ℝ} (hαβ : α ≤ β) (hV : 0 ≤ V)
    (ht : ∀ τ ∈ Icc α β, -τ ∈ interior J)
    {u : M × ℝ → ℝ} (hu : Qj u (univ ×ˢ Icc α β))
    (hu0 : ∀ τ ∈ Icc α β, ∀ x, 0 ≤ u (x, τ))
    (al5 : ∀ τ ∈ Icc α β,
      Integrable (fun x => u (x, τ)) (F.metric (-τ)).e6 ∧
      (∫ x, u (x, τ) ∂(F.metric (-τ)).e6) = V)
    (χ : ℕ → M → ℝ) (hχ : ∀ j, Qt (χ j))
    (hc : ∀ j, HasCompactSupport (χ j))
    (bn7 : ∀ j x, χ j x ∈ Icc 0 1)
    (d3R : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Ioo α β) :
    Tendsto (fun j => ∫ τ in Icc α β,
      deriv η τ * ∫ x, u (x, τ) * χ j x ∂(F.metric (-τ)).e6)
      atTop (𝓝 0) := by
  have hα : η α = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl α) (hs h).1)
  have hβ : η β = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl β) (hs h).2)
  have hi : (∫ τ in Icc α β, deriv η τ) = 0 := by
    rw [← restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le hαβ,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hη.of_le (by simp)).contDiffOn hαβ, hα, hβ, sub_self]
  simpa only [hi, zero_mul] using
    wlB F hV ht hu hu0 al5 χ hχ hc bn7 d3R
      (hη.deriv' (n := ∞)).continuous.continuousOn
end PoincareMT.bY.cbL
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem uS9
    (F : bY n M J) (m : ℕ) (x : M) :
    Qj
      (fun t : ℝ ↦ (F.connection t).aah m x) J := by
  have hE := contMDiffOn_flow_curvatureDerivativeEnergy F m
  have sO : Qg 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ ↦ (t, x)) := contMDiff_id.prodMk contMDiff_const
  have hsq : Qj
      (fun t : ℝ ↦ ((F.connection t).aah m x) ^ 2) J := by
    exact (hE.comp sO.contMDiffOn (fun _ ht ↦ ⟨ht, mem_univ x⟩)).continuousOn
  have yT := hsq.sqrt
  apply yT.congr
  intro t ht
  change (F.connection t).aah m x =
    Real.sqrt (((F.connection t).aah m x) ^ 2)
  rw [Real.sqrt_sq_eq_abs]
  exact (abs_of_nonneg (Real.sqrt_nonneg _)).symm
private theorem uTa
    (F : bY n M J) (m : ℕ) (x : M) :
    Qj
      (fun t : ℝ ↦
        (F.connection t).laplacian
            (fun y ↦ ((F.connection t).aah m y) ^ 2) x -
          2 * ((F.connection t).aah (m + 1) x) ^ 2 +
          2 * (Module.finrank ℝ (Qc (𝓡 n) x) : ℝ) *
              (cHU m : ℝ) *
              (F.connection t).aah m x *
                (∑ i ∈ Finset.range (m + 1),
                  (F.connection t).aah i x *
                    (F.connection t).aah (m - i) x) +
          2 * ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6) *
              (F.connection t).aah 0 x *
                ((F.connection t).aah m x) ^ 2) J := by
  have hEm := contMDiffOn_flow_curvatureDerivativeEnergy F m
  have uTb := contMDiffOn_flow_curvatureDerivativeEnergy F (m + 1)
  have sO : Qg 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ ↦ (t, x)) := contMDiff_id.prodMk contMDiff_const
  have bgJ := eOj F hEm
  have jyP := bgJ.comp sO.continuous.continuousOn
    (fun _ ht ↦ ⟨ht, mem_univ x⟩)
  have uTc : Qj
      (fun t : ℝ ↦
        (F.connection t).laplacian
          (fun y ↦ ((F.connection t).aah m y) ^ 2) x) J := by
    rw [show
      ((fun p : ℝ × M ↦
          (F.connection p.1).laplacian
            (fun y ↦ ((F.connection p.1).aah m y) ^ 2) p.2) ∘
        (fun t : ℝ ↦ (t, x))) =
      (fun t : ℝ ↦
        (F.connection t).laplacian
          (fun y ↦ ((F.connection t).aah m y) ^ 2) x) by
        funext t
        rfl] at jyP
    exact jyP
  have uTd : Qj
      (fun t : ℝ ↦ ((F.connection t).aah m x) ^ 2) J :=
    (hEm.comp sO.contMDiffOn (fun _ ht ↦ ⟨ht, mem_univ x⟩)).continuousOn
  have uTe : Qj
      (fun t : ℝ ↦ ((F.connection t).aah (m + 1) x) ^ 2) J :=
    (uTb.comp sO.contMDiffOn (fun _ ht ↦ ⟨ht, mem_univ x⟩)).continuousOn
  have b94 (j : ℕ) : Qj
      (fun t : ℝ ↦ (F.connection t).aah j x) J :=
    uS9 F j x
  have cti : Qj
      (fun t : ℝ ↦ ∑ i ∈ Finset.range (m + 1),
        (F.connection t).aah i x *
          (F.connection t).aah (m - i) x) J := by
    apply continuousOn_finsetSum
    intro i hi
    exact (b94 i).mul (b94 (m - i))
  have hA : Qj
      (fun _ : ℝ ↦ 2 * (Module.finrank ℝ (Qc (𝓡 n) x) : ℝ) *
        (cHU m : ℝ)) J := continuousOn_const
  have hB : Qj
      (fun _ : ℝ ↦ 2 * ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6)) J :=
    continuousOn_const
  have a6x : Qj
      (fun t : ℝ ↦
        2 * (Module.finrank ℝ (Qc (𝓡 n) x) : ℝ) *
            (cHU m : ℝ) *
            (F.connection t).aah m x *
              (∑ i ∈ Finset.range (m + 1),
                (F.connection t).aah i x *
                  (F.connection t).aah (m - i) x)) J := by
    exact (hA.mul (b94 m)).mul cti
  have clP : Qj
      (fun t : ℝ ↦
        2 * ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6) *
            (F.connection t).aah 0 x *
              ((F.connection t).aah m x) ^ 2) J := by
    exact (hB.mul (b94 0)).mul uTd
  exact ((uTc.sub (continuousOn_const.mul uTe)).add a6x).add clP
theorem uTf
    (F : bY n M J) (m : ℕ) {t : ℝ} (ht : t ∈ J) (x : M) :
    derivWithin
      (fun s ↦ ((F.connection s).aah m x) ^ 2) J t ≤
      (F.connection t).laplacian
        (fun y ↦ ((F.connection t).aah m y) ^ 2) x -
      2 * ((F.connection t).aah (m + 1) x) ^ 2 +
      2 * (Module.finrank ℝ (Qc (𝓡 n) x) : ℝ) *
        (cHU m : ℝ) *
        (F.connection t).aah m x *
          (∑ i ∈ Finset.range (m + 1),
            (F.connection t).aah i x *
            (F.connection t).aah (m - i) x) +
      2 * ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6) *
        (F.connection t).aah 0 x *
        ((F.connection t).aah m x) ^ 2 := by
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty :=
    hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  have hdense : J ⊆ closure (interior J) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have uTg : ContDiffOn ℝ ∞
      (fun s ↦ ((F.connection s).aah m x) ^ 2) J := by
    have sO : Qg 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun s : ℝ ↦ (s, x)) := contMDiff_id.prodMk contMDiff_const
    exact (contMDiffOn_flow_curvatureDerivativeEnergy F m).comp
      sO.contMDiffOn (fun _ hs ↦ ⟨hs, mem_univ x⟩) |>.contDiffOn
  have lhH : ContinuousWithinAt
      (fun s ↦ derivWithin
        (fun q ↦ ((F.connection q).aah m x) ^ 2) J s)
      (interior J) t :=
    (uTg.continuousOn_derivWithin (uniqueDiffOn_convex hconv hne) (by simp))
      t ht |>.mono interior_subset
  have lhI :=
    (uTa F m x t ht).mono interior_subset
  exact ContinuousWithinAt.closure_le (hdense ht) lhH lhI
    (fun s hs ↦ uS3 F m hs x)
end PoincareMT.aaH
end
section
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
namespace bY
variable {J : Set ℝ}
private noncomputable def jyE (F : bY n M J) (t : ℝ) :
    r6 n M 2 := fun x v =>
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  (∑ i, (-2 * D.e4 x (D.curvature x (v 0) (b i) (b i)) (v 1) +
    D.j7 D.bLT x ![v 0, b i, b i, v 1] -
    D.j7 D.bLT x ![b i, v 0, b i, v 1])) +
  2 * ∑ i, ∑ j, D.e4 x (b i) (b j) * D.jW x (v 0) (b i) (v 1) (b j)
private theorem uRu
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x : M) (v : Fin 2 → Qc (𝓡 n) x) :
    Qn (fun s => (F.connection s).v9 x v)
      (jyE F t x v) t := by
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := ![2, 0, 3, 1]
      invFun := ![1, 3, 0, 2]
      left_inv := by decide
      right_inv := by decide }
  let T : ℝ → r6 n M 4 := fun s y w =>
    (F.connection s).wX y (w ∘ σ)
  let W : ℝ → r6 n M 4 := fun _ y w =>
    let D := F.connection t;
    -2 * D.e4 y (D.curvature y (w 2) (w 0) (w 1)) (w 3) +
      D.j7 D.bLT y ![w 2, w 0, w 1, w 3] -
      D.j7 D.bLT y ![w 0, w 2, w 1, w 3]
  have hW (z : Fin 4 → Qc (𝓡 n) x) :
      Qn (fun s => T s x z) (W t x z) t :=
    F.uRv ht x (z 2) (z 0) (z 3) (z 1)
  have h := F.dQH (T := T) (W := W) ht x
    (fun s => (F.connection s).enb.perm σ) hW v
  have htrace (s : ℝ) : (F.metric s).ak7 (T s) x v =
      (F.connection s).v9 x v := rfl
  simp_rw [htrace] at h
  apply h.congr_deriv
  rfl
end bY
namespace aO
variable {g : RiemannianMetric n M}
private theorem uRw (D : aO g) (x : M) :
    (∑ i, ∑ j, D.e4 x
      (D.curvature x (g.orthonormalBasis x i) (g.orthonormalBasis x j)
        (g.orthonormalBasis x j)) (g.orthonormalBasis x i)) = D.z6 x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  obtain ⟨A, hA⟩ := D.c7i.1 x
  let B := c8T A
  have hB (a c : Qc (𝓡 n) x) : B a c = D.e4 x a c := (hA ![a, c]).symm
  have hexp (a c : Qc (𝓡 n) x) :
      D.e4 x a c = ∑ k, g.inner x a (b k) * D.e4 x (b k) c := by
    conv_lhs => rw [← hB, ← b.sum_repr' a]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      hB, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_comm]
    rfl
  change (∑ i, ∑ j, D.e4 x (D.curvature x (b i) (b j) (b j)) (b i)) = _
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [hexp]
  change (∑ i, ∑ j, ∑ k,
    D.jW x (b i) (b j) (b k) (b j) * D.e4 x (b k) (b i)) = _
  calc
    _ = ∑ i, ∑ k, D.e4 x (b i) (b k) * D.e4 x (b k) (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, e4, b]
    _ = D.z6 x := by
      unfold z6
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [D.ena x (b j) (b i)]
      exact (pow_two _).symm
private theorem uRx (D : aO g) (x : M) :
    (∑ k, ∑ i, ∑ j,
      D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
        D.jW x (g.orthonormalBasis x k) (g.orthonormalBasis x i)
          (g.orthonormalBasis x k) (g.orthonormalBasis x j)) = D.z6 x := by
  let b := g.orthonormalBasis x
  change (∑ k, ∑ i, ∑ j, D.e4 x (b i) (b j) *
    D.jW x (b k) (b i) (b k) (b j)) = _
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, ∑ j, D.e4 x (b i) (b j) * D.e4 x (b i) (b j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
      congr 1
      unfold e4
      apply Finset.sum_congr rfl
      intro k _
      rw [D.awa, D.ayW x (b i)]
      simp only [neg_neg]
      rfl
    _ = D.z6 x := by simp only [z6, pow_two, b]
private theorem uRy (D : aO g) (x : M) :
    (∑ i, ∑ j,
      (D.j7 D.bLT x
        ![g.orthonormalBasis x i, g.orthonormalBasis x j,
          g.orthonormalBasis x j, g.orthonormalBasis x i] -
      D.j7 D.bLT x
        ![g.orthonormalBasis x j, g.orthonormalBasis x i,
          g.orthonormalBasis x j, g.orthonormalBasis x i])) =
      D.laplacian D.aF x := by
  simp only [Finset.sum_sub_distrib,
    D.uRz,
    zero_sub, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [D.uRA,
    Finset.sum_neg_distrib, neg_neg, laplacian]
end aO
namespace bY
variable {J : Set ℝ}
theorem gwk
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    Qn (fun s => (F.connection s).aF x)
      ((F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x) t := by
  let T : ℝ → r6 n M 2 := fun s => (F.connection s).v9
  let W : ℝ → r6 n M 2 := fun _ => jyE F t
  have h := F.dQH (T := T) (W := W) ht x
    (fun s => (F.connection s).c7i)
    (F.uRu ht x) Fin.elim0
  change HasDerivAt (fun s => (F.connection s).aF x) _ t at h
  apply h.congr_deriv
  let D := F.connection t
  have hnorm : (∑ i, ∑ j, D.e4 x ((F.metric t).orthonormalBasis x i)
      ((F.metric t).orthonormalBasis x j) * D.e4 x ((F.metric t).orthonormalBasis x i)
      ((F.metric t).orthonormalBasis x j)) = D.z6 x := by
    simp only [aO.z6, pow_two]
  change (∑ i, jyE F t x
    ![(F.metric t).orthonormalBasis x i, (F.metric t).orthonormalBasis x i]) +
      2 * (∑ i, ∑ j, D.e4 x ((F.metric t).orthonormalBasis x i)
        ((F.metric t).orthonormalBasis x j) * D.e4 x ((F.metric t).orthonormalBasis x i)
        ((F.metric t).orthonormalBasis x j)) = _
  rw [hnorm]
  simp only [jyE, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hconn := D.uRy x
  simp only [Finset.sum_sub_distrib] at hconn
  have kq := D.uRw x
  have aQ9 := D.uRx x
  dsimp only [D] at hconn kq aQ9 hnorm ⊢
  rw [kq, aQ9]
  linarith
end bY
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qb M] [Qd lQ M]
  [Qe (𝓡 3) ∞ M]
  [T2Space M] [SecondCountableTopology M]
  [Qb N] [Qd lQ N]
  [Qe (𝓡 3) ∞ N]
  [T2Space N] [SecondCountableTopology N]
theorem u1Q
    (g₀ : RiemannianMetric 3 M) (g₁ : RiemannianMetric 3 N)
    (F : ContinuousMap abk (yW (M := M)))
    (f : ContinuousMap M N) (L : bto f)
    (aag : a0w F)
    (eta : ℝ) (jh : 0 < eta)
    (aeF : ∀ γ (Dγ : aok g₀ γ),
      ∃ Eγ : aok g₁ (L.map γ),
        Eγ.area ≤ (1 + eta) ^ 2 * Dγ.area)
    (oT : fNe g₀ F) :
    ∀ epsilon : ℝ, 0 < epsilon →
      bCs g₁ (L.map.comp F) ≤
        (1 + eta) ^ 2 * (bCs g₀ F + epsilon) := by
  letI : Nonempty abk := PoincareMT.Proofs.M61.u03
  intro epsilon hepsilon
  have xg : 0 < (1 + eta) ^ 2 := sq_pos_of_pos (by linarith)
  have hpoint : ∀ c : abk,
      als g₁ (L.map (F c)) ≤
        (1 + eta) ^ 2 * (als g₀ (F c) + epsilon) := by
    intro c
    obtain ⟨D₀⟩ := jgF g₀ (F c) (aag c)
    obtain ⟨D, hD⟩ := jgt g₀ (F c) D₀ hepsilon
    obtain ⟨E, hE⟩ := aeF (F c) D
    have aAc : als g₁ (L.map (F c)) ≤ E.area :=
      dMF g₁ (L.map (F c)) E
    have hmul : (1 + eta) ^ 2 * D.area <
        (1 + eta) ^ 2 * (als g₀ (F c) + epsilon) :=
      mul_lt_mul_of_pos_left hD xg
    exact aAc.trans (hE.trans hmul.le)
  unfold bCs
  apply csSup_le
  · exact Set.range_nonempty _
  · rintro _ ⟨c, rfl⟩
    have hpre : als g₀ (F c) ≤ bCs g₀ F := by
      unfold bCs
      exact le_csSup oT.h5g ⟨c, rfl⟩
    have cyK : als g₀ (F c) ≤
        sSup (Set.range (fun c => als g₀ (F c))) := by
      simpa only [bCs] using hpre
    exact (hpoint c).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left cyK epsilon) xg.le)
theorem u1L
    (g₀ : RiemannianMetric 3 M) (g₁ : RiemannianMetric 3 N)
    (F : ContinuousMap abk (yW (M := M)))
    (f : ContinuousMap M N) (L : bto f)
    (aag : a0w F)
    (eta : ℝ) (jh : 0 < eta)
    (aeF : ∀ γ (Dγ : aok g₀ γ),
      ∃ Eγ : aok g₁ (L.map γ),
        Eγ.area ≤ (1 + eta) ^ 2 * Dγ.area)
    (oT : fNe g₀ F) :
    bCs g₁ (L.map.comp F) ≤
      (1 + eta) ^ 2 * bCs g₀ F := by
  have xg : 0 < (1 + eta) ^ 2 := sq_pos_of_pos (by linarith)
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  have hε : 0 < epsilon / (1 + eta) ^ 2 := div_pos hepsilon xg
  have h := u1Q g₀ g₁ F f L aag eta jh
    aeF oT (epsilon / (1 + eta) ^ 2) hε
  have u1R : (1 + eta) ^ 2 ≠ 0 := ne_of_gt xg
  calc
    bCs g₁ (L.map.comp F) ≤
        (1 + eta) ^ 2 *
          (bCs g₀ F + epsilon / (1 + eta) ^ 2) := h
    _ = (1 + eta) ^ 2 * bCs g₀ F + epsilon := by
      rw [mul_add, mul_div_cancel₀ _ u1R]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u5X
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T3Space M] [CompactSpace M] {J S : Set ℝ}
    (F : bY n M J) (hS : Qq S) (hSJ : S ⊆ J) :
    azg F S := by
  have hE : Qj
      (fun p : ℝ × M => ((F.connection p.1).iQ p.2)^2)
      (J ×ˢ univ) := by
    simpa only [aO.aXU] using
      (aaH.contMDiffOn_flow_curvatureDerivativeEnergy F 0).continuousOn
  have hN : Qj (fun p : ℝ × M => (F.connection p.1).iQ p.2)
      (S ×ˢ univ) := by
    apply (hE.mono (prod_mono hSJ (subset_refl _))).sqrt.congr
    intro p hp
    exact (Real.sqrt_sq (show 0 ≤ (F.connection p.1).iQ p.2 from
      Real.sqrt_nonneg _)).symm
  obtain ⟨K, hK⟩ := (hS.prod (isCompact_univ : Qq (univ : Set M))).bddAbove_image hN
  constructor
  · intro t ht
    unfold mC
    infer_instance
  · refine ⟨max K 0, le_max_right _ _, ?_⟩
    intro t ht q
    rw [abs_of_nonneg (show 0 ≤ (F.connection t).iQ q from Real.sqrt_nonneg _)]
    exact (hK (mem_image_of_mem _ (show (t, q) ∈ S ×ˢ univ from
      ⟨ht, mem_univ q⟩))).trans (le_max_left _ _)
theorem u5W {omega T0 kappa : ℝ}
    (hconnected : ∀ (M : Type u) [Qb M]
      [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
      [T3Space M] [SecondCountableTopology M] [Qf M] [Qi M]
      [CompactSpace M] [Qm M]
      (T : ℝ) (F : bY 3 M (Icc 0 T))
      (D : gxp M T F omega T0),
      jAQ D kappa) :
    ∀ (M : Type u) [Qb M]
      [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
      [T3Space M] [SecondCountableTopology M] [Qf M] [Qi M]
      [CompactSpace M] (T : ℝ) (F : bY 3 M (Icc 0 T))
      (D : gxp M T F omega T0),
      jAQ D kappa := by
  intro M _ _ _ _ _ _ _ _ T F D
  let U := Poincare.atD (Qa ℝ (Fin 3)) D.p
  let : CompactSpace U := isCompact_iff_compactSpace.mp
    (show IsCompact (U : Set M) from isClosed_connectedComponent.isCompact)
  let pU : U := ⟨D.p, mem_connectedComponent⟩
  let FU := F.baq D.p
  have z9 (t : ℝ) (q : U) (r : ℝ) :
      m7 (FU.metric t) ((FU.metric t).ball q r) =
        m7 (F.metric t) ((F.metric t).ball q.val r) := by
    rw [auP, auP]
    exact F.ibi D.p t q r
  let DU : gxp U T FU omega T0 := {
    T_pos := D.T_pos
    lkT := D.lkT
    omega_pos := D.omega_pos
    jAL := D.jAL
    jAO := fun q => by
      change |((F.baq D.p).connection 0).iQ q| ≤ 1
      rw [F.ffA D.p 0 q]
      exact D.jAO q.val
    jAP := fun q => by
      rw [z9]
      exact D.jAP q.val
    t₀ := D.t₀
    fNC := D.fNC
    lkS := D.lkS
    fNB := D.fNB
    p := pU
    r := D.r
    radius_pos := D.radius_pos
    jAN := D.jAN
    cRl := D.cRl
    apC := fun s hs q hq => by
      have hq' : q.val ∈ (F.metric D.t₀).ball D.p D.r := by
        change (F.metric D.t₀).edist D.p q.val < ENNReal.ofReal D.r
        change (FU.metric D.t₀).edist pU q < ENNReal.ofReal D.r at hq
        simpa only [FU, bY.oI2, pU] using hq
      change |((F.baq D.p).connection s).iQ q| ≤ D.r⁻¹ ^ 2
      rw [F.ffA D.p s q]
      exact D.apC s hs q.val hq'
  }
  have h := hconnected U T FU DU
  change ENNReal.ofReal (kappa * D.r ^ 3) ≤
    m7 (FU.metric D.t₀) ((FU.metric D.t₀).ball pU D.r) at h
  rw [z9] at h
  exact h
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Generalized.asS
theorem u6u
    (jo : kD.{u}) (n : ℕ)
    (j5 : aaM.{u} n)
    (acC : avd.{u} n) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (X : Type u) [Qb X] (time : X → ℝ)
        (I : mO) (G : wN n X time I)
        (T : ℝ) (x : (G.slices T).Point) (r : ℝ) (K : mO)
        (C : Type u) [Qb C]
        [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
        [T2Space C] [SecondCountableTopology C]
        (B : byh G T x r K C),
        Qq (closure ((G.slices T).abN.ball x r)) →
        ∀ (_D : fgt G.wC)
          (tau : ℝ) (y : G.Point) (p : zH G T 0 tau x.val y)
          (R : agU G p)
          (E : ahK G R.curve (nU 0 tau)
            R.zP)
          (S : ℝ), 0 < S → S ≤ Real.sqrt tau → S ^ 2 ≤ r ^ 2 / 2 →
          (∀ s ∈ Set.Ioo 0 S,
            aCy G R E s (R.zP s) = 0) →
          ∀ L : ℝ → (G.oZ.interval K).Point × C,
          (∀ s ∈ Set.Icc 0 S, B.embedding.tol9 (L s) = R.curve s) →
          (∀ s ∈ Set.Icc 0 S,
            B.aSP (L s).2 ∈ (G.slices T).abN.ball x (r / 2)) →
          ∀ s ∈ Set.Icc 0 S,
            (B.metric.metric T).cV (L s).2
              (mfderivWithin 𝓘(ℝ) (𝓡 n) (fun t => (L t).2) (Set.Icc 0 S) s 1) ≤
            Real.exp (2 * (n : ℝ) * (r⁻¹) ^ 2 * s ^ 2) *
              (Real.sqrt (G.e9.q8.inner (R.curve 0)
                (R.zP 0) (R.zP 0)) +
                (2 / 3 : ℝ) * (A / r ^ 3) * s ^ 3) := by
  obtain ⟨A, hA, oR⟩ :=
    u5n jo n j5 acC
  refine ⟨A, hA, ?_⟩
  intro X _ time I G T x r K C _ _ _ _ _ B hcompact D tau y p R E S hS cRm
    hSr aCz L hL kF s hs
  have hr := B.radius_pos
  have hsub : Icc 0 S ⊆ nU 0 tau := by
    intro t ht
    exact ⟨by simpa only [Real.sqrt_zero] using ht.1, ht.2.trans cRm⟩
  have lB (t : ℝ) (ht : t ∈ Icc 0 S) : (L t).1.val = T - t ^ 2 := by
    have h := B.embedding.asE (L t)
    rw [hL t ht, R.ay6 t (hsub ht)] at h
    exact h.symm
  have hlast (t : ℝ) (ht : t ∈ Icc 0 S) : T - r ^ 2 / 2 ≤ (L t).1.val := by
    rw [lB t ht]
    have htS := pow_le_pow_left₀ ht.1 ht.2 2
    linarith
  have asq (t : ℝ) (ht : t ∈ Ioo 0 S) :
      |arB G.wC (R.curve t)
        (R.zP t) (R.zP t)| ≤
      ((n : ℝ) * (r⁻¹) ^ 2) * G.e9.q8.inner (R.curve t)
        (R.zP t) (R.zP t) := by
    have hRm := B.apC (L t).1 (L t).2
    change bfH G.wC (B.embedding.tol9 (L t)) ≤ _ at hRm
    rw [hL t ⟨ht.1.le, ht.2.le⟩] at hRm
    have hq : 0 ≤ G.e9.q8.inner (R.curve t)
        (R.zP t) (R.zP t) := by
      by_cases hz : R.zP t = 0
      · simp [hz]
      · exact (G.e9.q8.pos _ _ hz).le
    exact (u6y (R.curve t) (R.zP t)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRm (Nat.cast_nonneg n)) hq)
  have bau (t : ℝ) (ht : t ∈ Ioo 0 S) :
      |aKR G (R.curve t) (R.zP t).val| ≤
      (A / r ^ 3) * Real.sqrt (G.e9.q8.inner (R.curve t)
        (R.zP t) (R.zP t)) := by
    have ht' : t ∈ Icc 0 S := ⟨ht.1.le, ht.2.le⟩
    have hg := oR X time I G T x r K C B hcompact (L t).1
      (hlast t ht') (L t).2 (kF t ht')
    change ∀ w : G.Horizontal (B.embedding.tol9 (L t)),
      |aKR G (B.embedding.tol9 (L t)) w.val| ≤
        (A / r ^ 3) * Real.sqrt
          (G.e9.q8.inner (B.embedding.tol9 (L t)) w w) at hg
    rw [hL t ht'] at hg
    exact hg (R.zP t)
  have oM := u6z D R E hS.le cRm
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg r⁻¹))
    (div_nonneg hA.le (pow_nonneg hr.le 3)) aCz asq bau s hs
  obtain ⟨F, d7, hRm, _⟩ := idg j5 B
  let v := mfderivWithin 𝓘(ℝ) (𝓡 n) (fun t => (L t).2) (Icc 0 S) s 1
  have kq : ∀ t ∈ Icc (L s).1.val T,
      (F.connection t).iQ (L s).2 ≤ (r⁻¹) ^ 2 := by
    intro t ht
    have htK := F.interval.out (L s).1.property B.aKG ht
    rw [hRm ⟨t, htK⟩ (L s).2]
    exact B.apC ⟨t, htK⟩ (L s).2
  have htime : (L s).1.val ≤ T := by
    rw [lB s hs]
    linarith [sq_nonneg s]
  have acM := (aaH.tangentNorm_comparison_at_of_curvature_bound F
    (L s).1.property B.aKG htime (sq_nonneg r⁻¹) (L s).2 kq v).2
  rw [d7] at acM
  have heq := u6D G (G.oZ.interval K)
    B.embedding B.metric R hS cRm L hL s hs
  change (B.metric.metric (L s).1.val).cV (L s).2 v = _ at heq
  rw [heq] at acM
  apply (acM.trans (mul_le_mul_of_nonneg_left oM (Real.exp_pos _).le)).trans_eq
  rw [← mul_assoc, ← Real.exp_add, lB s hs]
  congr 2
  ring
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {K : mO} {J : ayA K}
  {C : Type v} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {e : aFv G.e9 J C}
  {g : aX3 e}
theorem vzB (t : J.Point) (x : C) (f : G.Point → ℝ)
    (hf : Ql (gI n) (𝓘(ℝ, ℝ)) ∞ f (e.tol9 (t, x)))
    (v : Qc (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => f (e.tol9 (t, y))) x v =
      mvfderiv (gI n) f (e.tol9 (t, x))
        (g.abS t x v).val := by
  have he : Qg (𝓡 n) (gI n) ∞
      (fun y : C => e.tol9 (t, y)) :=
    e.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  change mvfderiv (𝓡 n) (f ∘ (fun y : C => e.tol9 (t, y))) x v = _
  rw [mvfderiv_comp_apply x (hf.mdifferentiableAt (by simp))
    (he.mdifferentiable (by simp) x), ← g.abS_eq]
theorem vB3 {t T τ : ℝ} (ht : t = T - τ)
    (q : G.Point) (hq : G.e9.rW q = t) (f : G.Point → ℝ)
    (v w : G.Horizontal q) :
    (G.wC.at1 t).k8 (fun r => f r.val) ⟨q, hq⟩
        (((G.slices t).aoE ⟨q, hq⟩).symm v)
        (((G.slices t).aoE ⟨q, hq⟩).symm w) =
      baM G ⟨q, hq.trans ht⟩ f v w := by
  subst t
  rfl
theorem vzA {c : a82 g.metric}
    (H : c0J G.wC g c) (t : J.Point) (x : C)
    {T τ : ℝ} (ht : t.val = T - τ) (f : G.Point → ℝ)
    (hf : Ql (gI n) (𝓘(ℝ, ℝ)) ∞ f (e.tol9 (t, x)))
    (v w : Qc (𝓡 n) x) :
    (c t.val).k8 (fun y => f (e.tol9 (t, y))) x v w =
      baM G
        (⟨e.tol9 (t, x), (e.asE (t, x)).trans ht⟩ : (G.slices (T - τ)).Point)
        f (g.abS t x v) (g.abS t x w) := by
  let : Qd (Qa ℝ (Fin n)) (G.slices t.val).Point :=
    (G.slices t.val).chartedSpace
  let F := aFR e G.slices t
  let D := G.wC.at1 t.val
  have hi : Qg (𝓡 n) (gI n) ∞
      (Subtype.val : (G.slices t.val).Point → G.Point) :=
    (G.slices t.val).aBh
  have hf' : Ql (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun q : (G.slices t.val).Point => f q.val) (F x) := hf.comp (F x) (hi (F x))
  have hinv (y : C) : (mfderiv (𝓡 n) (𝓡 n) F y).IsInvertible := by
    rw [← (H.cH7 t).mfderivToContinuousLinearEquiv_coe (by simp) y]
    exact ContinuousLinearMap.isInvertible_equiv
  have hh := (c t.val).cx3 D
    ((H.cH7 t).contMDiff x) (Eventually.of_forall hinv)
    (Eventually.of_forall (fun y a b => (H.dnl t y a b).symm)) hf' v w
  have hv (a : Qc (𝓡 n) x) :
      ((G.slices t.val).aoE (F x)).symm (g.abS t x a) =
        mfderiv (𝓡 n) (𝓡 n) F x a := by
    rw [← H.gxh t x a]
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  have adD : (c t.val).k8 (fun y => f (e.tol9 (t, y))) x v w =
      D.k8 (fun q => f q.val) (F x)
        (((G.slices t.val).aoE (F x)).symm (g.abS t x v))
        (((G.slices t.val).aoE (F x)).symm (g.abS t x w)) := by
    rw [hv v, hv w]
    exact hh
  exact adD.trans (vB3 ht
    (F x).val (F x).property f (g.abS t x v) (g.abS t x w))
end PoincareMT.k6
end
section
open Filter Metric Set
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem wrc
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qm M] [NoncompactSpace M]
    (g : RiemannianMetric n M) (hc : mC g) (p : M) :
    ∃ ray : ℝ → M, ray 0 = p ∧ ∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
      g.edist (ray s) (ray t) = ENNReal.ofReal |s - t| := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := EMetricSpace.toMetricSpace g.edist_ne_top
  let : ProperSpace M := ProperSpace.of_isCompact_closedBall_of_le 0 (fun x r hr => by
    have hset : closedBall x r = {y | g.edist x y ≤ ENNReal.ofReal r} := by
      ext y
      change dist y x ≤ r ↔ g.edist x y ≤ ENNReal.ofReal r
      rw [dist_comm]
      exact (edist_le_ofReal hr).symm
    rw [hset]
    exact g.aEl hc x r)
  have acH : ∀ i : ℕ, ∃ x : M, (i : ℝ) + 1 < dist p x := by
    intro i
    by_contra! h
    apply (isCompact_closedBall p ((i : ℝ) + 1)).ne_univ
    apply Set.eq_univ_of_forall
    intro x
    simpa only [mem_closedBall, dist_comm] using h x
  choose x hx using acH
  have aDQ : ∀ i : ℕ, ∃ γ : ℝ → M, γ 0 = p ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist p (x i) := by
    intro i
    obtain ⟨ε, _, γ, _, hγ0, _, hγ⟩ :=
      g.bzJ hc p (x i)
    refine ⟨γ, hγ0, ?_⟩
    intro s hs t ht
    change (g.edist (γ s) (γ t)).toReal = |s - t| * (g.edist p (x i)).toReal
    rw [hγ s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  choose γ hγ0 hγ using aDQ
  let radius : ℕ → ℝ := fun i => dist p (x i)
  have hpos (i : ℕ) : 0 < radius i := by
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    exact lt_trans (by linarith : 0 < (i : ℝ) + 1) (hx i)
  have alQ : Tendsto radius atTop atTop :=
    tendsto_atTop_mono (fun i => le_trans (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)
      (hx i).le) tendsto_natCast_atTop_atTop
  let arc : ℕ → Ici (0 : ℝ) → M := fun i t => γ i (t.val / radius i)
  have hbase (i : ℕ) : arc i ⟨0, by simp⟩ = p := by
    change γ i (0 / radius i) = p
    simp only [zero_div, hγ0]
  have hdist : ∀ s t : Ici (0 : ℝ),
      Tendsto (fun i => dist (arc i s) (arc i t)) atTop (𝓝 |s.val - t.val|) := by
    intro s t
    apply tendsto_const_nhds.congr'
    filter_upwards [alQ.eventually_ge_atTop s.val, alQ.eventually_ge_atTop t.val]
      with i hsi hti
    change |s.val - t.val| = dist (γ i (s.val / radius i)) (γ i (t.val / radius i))
    rw [hγ i (s.val / radius i)
      ⟨div_nonneg s.property (hpos i).le, (div_le_one (hpos i)).mpr hsi⟩
      (t.val / radius i)
      ⟨div_nonneg t.property (hpos i).le, (div_le_one (hpos i)).mpr hti⟩,
      ← sub_div, abs_div, abs_of_pos (hpos i)]
    exact (div_mul_cancel₀ _ (hpos i).ne').symm
  have hbounded : ∀ t : Ici (0 : ℝ), ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
      arc i t ∈ closedBall p (t.val + 1) := by
    intro t
    have hlim : Tendsto (fun i => dist (arc i t) p) atTop (𝓝 t.val) := by
      simpa only [hbase, sub_zero, abs_of_nonneg (show 0 ≤ t.val from t.property)] using
        hdist t ⟨0, by simp⟩
    have hbound := hlim.eventually (eventually_lt_nhds (by linarith : t.val < t.val + 1))
    filter_upwards [hbound.filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact hi.le
  have abE : ∀ t : Ici (0 : ℝ), ∃ q : M,
      Tendsto (fun i => arc i t) (hyperfilter ℕ : Filter ℕ) (𝓝 q) := by
    intro t
    obtain ⟨q, _, hq⟩ := (isCompact_closedBall p (t.val + 1)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun i => arc i t) (hbounded t)
    rw [Ultrafilter.coe_map] at hq
    exact ⟨q, hq⟩
  choose limit abE using abE
  have lHW (s t : Ici (0 : ℝ)) : dist (limit s) (limit t) = |s.val - t.val| :=
    tendsto_nhds_unique ((abE s).dist (abE t))
      ((hdist s t).mono_left Nat.hyperfilter_le_atTop)
  have lHX : limit ⟨0, by simp⟩ = p := by
    have hconst : Tendsto (fun i => arc i ⟨0, by simp⟩)
        (hyperfilter ℕ : Filter ℕ) (𝓝 p) := by
      simpa only [hbase] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => p)
          (hyperfilter ℕ : Filter ℕ) (𝓝 p))
    exact tendsto_nhds_unique (abE ⟨0, by simp⟩) hconst
  let ray : ℝ → M := fun t => limit ⟨max t 0, by exact le_max_right t (0 : ℝ)⟩
  refine ⟨ray, by simpa only [ray, max_self] using lHX, ?_⟩
  intro s hs t ht
  have h := lHW ⟨s, hs⟩ ⟨t, ht⟩
  have be0 : dist (ray s) (ray t) = |s - t| := by
    simpa only [ray, max_eq_left hs, max_eq_left ht] using h
  change EDist.edist (ray s) (ray t) = _
  rw [edist_dist, be0]
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxHeartbeats 600000
open Set Filter TopologicalSpace PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology NNReal
namespace Poincare.air.alU
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
def wsE {n : ℕ} (f : E n → ℝ) (U : Opens (E n)) (c : ℝ) :
    akZ f U c ≃ₜ {x : E n // x ∈ U ∧ f x = c} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
end Poincare.air.alU
namespace PoincareMT.aO
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem og.pkA
    [T3Space M] [Qv M]
    {m : ℕ} {N : Type*} [Qb N] [T2Space N]
    [Qd (Qa ℝ (Fin m)) N] [Qe (𝓡 m) ∞ N]
    {g : RiemannianMetric n M} (h : RiemannianMetric m N)
    {f : M → N} {U : Set M}
    (hf : ∀ x ∈ U, ∀ y ∈ U, h.edist (f x) (f y) = g.edist x y)
    {γ : ℝ → M} {J : Set ℝ} (hγ : g.og γ J)
    (hJ : IsOpen J) (hγU : MapsTo γ J U) :
    h.og (f ∘ γ) J ∧ Qh 𝓘(ℝ, ℝ) (𝓡 m) ∞ (f ∘ γ) J := by
  have hpoint (t₀ : ℝ) (ht₀ : t₀ ∈ J) :
      h.og (f ∘ γ) {t₀} ∧ Ql 𝓘(ℝ, ℝ) (𝓡 m) ∞ (f ∘ γ) t₀ := by
    obtain ⟨δ, hδ, hsub, _, hmin⟩ := hγ.iaW hJ ht₀
    let a := t₀ - δ
    let b := t₀ + δ
    let η := fun u => γ (2 * δ * u + a)
    let d := g.edist (η 0) (η 1)
    have hd : d ≠ ⊤ := g.edist_ne_top _ _
    have htime (s : ℝ) (hs : s ∈ Ioo a b) : (s - a) / (2 * δ) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hs.1.le) (by positivity)
      · apply (div_le_one (by positivity : 0 < 2 * δ)).mpr
        dsimp [a, b] at hs ⊢
        linarith [hs.2]
    have wL (s : ℝ) : η ((s - a) / (2 * δ)) = γ s := by
      dsimp [η]
      congr 1
      field_simp
      ring
    have pkC : Ioo a b ⊆ J := by
      intro s hs
      apply hsub
      dsimp [a, b] at hs
      constructor <;> linarith [hs.1, hs.2]
    obtain ⟨ow, hsmooth⟩ := h.erI
      (γ := f ∘ γ) (a := a) (b := b) (c := d.toReal / (2 * δ))
      (by positivity) (by
        intro s hs t ht
        change h.edist (f (γ s)) (f (γ t)) = _
        rw [hf _ (hγU (pkC hs)) _ (hγU (pkC ht))]
        have hh := hmin ((s - a) / (2 * δ)) (htime s hs)
          ((t - a) / (2 * δ)) (htime t ht)
        change g.edist (η ((s - a) / (2 * δ))) (η ((t - a) / (2 * δ))) =
          ENNReal.ofReal |(s - a) / (2 * δ) - (t - a) / (2 * δ)| * d at hh
        rw [wL, wL] at hh
        rw [hh, ← ENNReal.ofReal_toReal hd, ← ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1
        rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (by positivity : 0 < 2 * δ)]
        ring)
    have ht : t₀ ∈ Ioo a b := by dsimp [a, b]; constructor <;> linarith
    exact ⟨(fun s hs => by have hs' : s = t₀ := hs; subst s; exact ow t₀ ht),
      hsmooth.contMDiffAt (isOpen_Ioo.mem_nhds ht)⟩
  exact ⟨fun t ht => (hpoint t ht).1 t rfl,
    fun t ht => (hpoint t ht).2.contMDiffWithinAt⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set Filter PoincareMT
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.avP.aIX
end Poincare.Geometry.avP.aIX
namespace PoincareMT.aO
variable {n : ℕ} {M P : Type*} [Qb M] [Qb P]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd (Qa ℝ (Fin n)) P] [Qe (𝓡 n) ∞ P]
  {g : RiemannianMetric n M} {gP : RiemannianMetric n P}
theorem wwg
    (D : aO g) (DP : aO gP) {e : M → P} {x : M}
    (he : Qy (𝓡 n) (𝓡 n) e x)
    (hinv : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible)
    (d7 : ∀ a b : Qc (𝓡 n) x,
      g.inner x a b = gP.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x a) (mfderiv (𝓡 n) (𝓡 n) e x b))
    {φ : P → ℝ} (hφ : Qy (𝓡 n) 𝓘(ℝ, ℝ) φ (e x)) :
    D.aiZ (φ ∘ e) x = DP.aiZ φ (e x) := by
  have hg := D.cX1 DP he hφ hinv d7
  simp only [aiZ, hg, d7, VectorField.mpullback, hinv.self_apply_inverse]
end PoincareMT.aO
namespace Poincare.Geometry.avP.aIX
end Poincare.Geometry.avP.aIX
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem wxg
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hc : mC g) (p : M) (q : ℕ → M)
    (alQ : Tendsto (fun i => (g.edist p (q i)).toReal) atTop atTop) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ ε : ℕ → ℝ, ∃ γ : ℕ → ℝ → M,
      ∃ v : ℕ → TangentSpace (𝓡 n) p, ∃ dpu : TangentSpace (𝓡 n) p,
      (∀ i, 0 < ε i ∧ g.og (γ i) (Ioo (-ε i) (1 + ε i)) ∧
        γ i 0 = p ∧ γ i 1 = q (s i) ∧
        (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
          g.edist (γ i a) (γ i b) = ENNReal.ofReal |a - b| * g.edist p (q (s i))) ∧
        HasDerivAt (fun t => extChartAt (𝓡 n) p (γ i t))
          ((g.edist p (q (s i))).toReal • v i) 0 ∧
        g.cV p (v i) = 1 ∧ 0 < (g.edist p (q (s i))).toReal) ∧
      Tendsto v atTop (𝓝 dpu) ∧ g.cV p dpu = 1 ∧
      Tendsto (fun i => (g.edist p (q (s i))).toReal) atTop atTop := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) p
  obtain ⟨N, hN⟩ := eventually_atTop.mp (alQ.eventually_gt_atTop 0)
  let d : ℕ → ℝ := fun i => (g.edist p (q (N + i))).toReal
  have hd (i : ℕ) : 0 < d i := hN (N + i) (Nat.le_add_right N i)
  have aDQ (i : ℕ) : ∃ ε : ℝ, ∃ γ : ℝ → M, ∃ v : TangentSpace (𝓡 n) p,
      0 < ε ∧ g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧ γ 1 = q (N + i) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        g.edist (γ a) (γ b) = ENNReal.ofReal |a - b| * g.edist p (q (N + i))) ∧
      HasDerivAt (fun t => extChartAt (𝓡 n) p (γ t)) (d i • v) 0 ∧
      g.cV p v = 1 := by
    obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
      g.bzJ hc p (q (N + i))
    let w : TangentSpace (𝓡 n) p := deriv (fun t => extChartAt (𝓡 n) p (γ t)) 0
    have hw : HasDerivAt (fun t => extChartAt (𝓡 n) p (γ t)) w 0 :=
      (hγ.aQV (show (0 : ℝ) ∈ Ioo (-ε) (1 + ε) by
        constructor <;> linarith) p
        (by simpa only [hγ0] using mem_extChartAt_source p)).1
    have oM : g.cV p w = d i := by
      have h := congrArg ENNReal.toReal
        (hγ.bxn hε hγ0 hw hmin)
      rw [ENNReal.toReal_ofReal (show 0 ≤ g.cV p w from Real.sqrt_nonneg _)] at h
      exact h
    let v : TangentSpace (𝓡 n) p := (d i)⁻¹ • w
    have aiA : d i • v = w := by
      simp only [v, smul_smul, mul_inv_cancel₀ (hd i).ne', one_smul]
    have hnorm : g.cV p v = 1 := by
      change ‖(d i)⁻¹ • w‖ = 1
      have fG4 : ‖w‖ = d i := oM
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd i)),
        fG4, inv_mul_cancel₀ (hd i).ne']
    exact ⟨ε, γ, v, hε, hγ, hγ0, hγ1, hmin, by rwa [aiA], hnorm⟩
  choose ε γ v hε hγ hγ0 hγ1 hmin hderiv hnorm using aDQ
  obtain ⟨dpu, bOj, σ, hσ, hvs⟩ :=
    (isCompact_sphere (0 : TangentSpace (𝓡 n) p) 1).tendsto_subseq
      (show ∀ i, v i ∈ Metric.sphere (0 : TangentSpace (𝓡 n) p) 1 by
        intro i
        rw [Metric.mem_sphere, dist_zero_right]
        exact hnorm i)
  let s : ℕ → ℕ := fun i => N + σ i
  have hs : StrictMono s := fun _ _ hij => Nat.add_lt_add_left (hσ hij) N
  refine ⟨s, hs, ε ∘ σ, γ ∘ σ, v ∘ σ, dpu, ?_, hvs, ?_, ?_⟩
  · intro i
    exact ⟨hε (σ i), hγ (σ i), hγ0 (σ i), hγ1 (σ i), hmin (σ i),
      hderiv (σ i), hnorm (σ i), hd (σ i)⟩
  · change ‖dpu‖ = 1
    simpa using bOj
  · exact alQ.comp hs.tendsto_atTop
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
open Filter Set
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace Poincare.air.Splitting
end Poincare.air.Splitting
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wxq
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c) (p q y : M) :
    let d := fun x z => (g.edist x z).toReal
    let D := fun x z => ((ac3 g c hc).edist x z).toReal
    (D p q ^ 2 + D q y ^ 2 - D p y ^ 2) / (2 * D p q * D q y) =
      (d p q ^ 2 + d q y ^ 2 - d p y ^ 2) / (2 * d p q * d q y) := by
  dsimp only
  simp only [beT, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have xg : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  by_cases hleft : (g.edist p q).toReal = 0
  · simp [hleft]
  by_cases hright : (g.edist q y).toReal = 0
  · simp [hright]
  field_simp
theorem fTH
    [T3Space M] [Qv M]
    (g : RiemannianMetric n M) (hc : mC g) (p q : M)
    (hd : 0 < (g.edist p q).toReal) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ (g.edist p q).toReal = q ∧
      ∀ s ∈ Icc (0 : ℝ) (g.edist p q).toReal,
      ∀ t ∈ Icc (0 : ℝ) (g.edist p q).toReal,
        (g.edist (γ s) (γ t)).toReal = |s - t| := by
  obtain ⟨ε, _, γ, _, hγ0, hγ1, hγ⟩ :=
    g.bzJ hc p q
  refine ⟨fun t => γ (t / (g.edist p q).toReal), ?_, ?_, ?_⟩
  · simpa only [zero_div] using hγ0
  · simpa only [div_self hd.ne'] using hγ1
  · intro s hs t ht
    rw [hγ (s / (g.edist p q).toReal)
      ⟨div_nonneg hs.1 hd.le, (div_le_one hd).mpr hs.2⟩
      (t / (g.edist p q).toReal)
      ⟨div_nonneg ht.1 hd.le, (div_le_one hd).mpr ht.2⟩,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ← sub_div, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wos
    (g : RiemannianMetric n M) (hc : mC g)
    {p x : M} (hfinite : g.edist p x ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧
      γ 0 = p ∧ γ 1 = x ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p x := by
  let R := (g.edist p x).toReal + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  apply g.cro p x hR
    (g.aLd hc p R)
  change g.edist p x < ENNReal.ofReal R
  rw [← ENNReal.ofReal_toReal hfinite]
  exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by
    dsimp [R]
    linarith)
theorem ph1
    (g : RiemannianMetric n M) (O y : M)
    (hfinite : g.edist O y ≠ ⊤) :
    Qz (fun z => (g.edist O z).toReal) y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact (ENNReal.continuousAt_toReal hfinite).comp
    (continuous_const.edist continuous_id).continuousAt
end PoincareMT.RiemannianMetric
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
theorem woG
    {n : ℕ} {M : Type u} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {γ : ℝ → M} {I : Set ℝ} {L A B scale c : ℝ}
    (hI : IsOpen I) (hsub : Icc 0 L ⊆ I)
    (ow : g.og γ I) (hL : 0 ≤ L) (hc : 0 < c)
    (oM : ∀ s ∈ Icc 0 L, g.cV (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = c)
    (hmin : g.edist (γ 0) (γ L) = ENNReal.ofReal (L * c))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (jg : 0 < scale)
    (hleft : ∀ s ∈ Icc 0 L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ A + B * s ^ 2)
    (hright : ∀ s ∈ Icc 0 L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ A + B * (L - s) ^ 2) :
    (∫ s in (0 : ℝ)..L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) ≤
      2 * (n : ℝ) * scale + 4 * A / scale + 8 * B / scale ^ 3 := by
  have h := D.ph8 hI hsub ow hL hc
    oM hmin (Λ := fun s => min (A + B * s ^ 2) (A + B * (L - s) ^ 2))
    (by fun_prop) jg (fun s hs => le_min (hleft s hs) (hright s hs))
  have b0k := Poincare.ioF.woE
    hL jg hA hB
  linarith
theorem woH
    {n : ℕ} {M : Type u} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {γ : ℝ → M} {I : Set ℝ} {L A B scale c : ℝ}
    (hI : IsOpen I) (hsub : Icc 0 L ⊆ I)
    (ow : g.og γ I) (hL : 0 ≤ L) (hc : 0 < c)
    (oM : ∀ s ∈ Icc 0 L, g.cV (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = c)
    (hmin : g.edist (γ 0) (γ L) = ENNReal.ofReal (L * c))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (jg : 0 < scale)
    (hleft : ∀ s ∈ Icc 0 L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ (A + B * (s * c) ^ 2) * c ^ 2)
    (hright : ∀ s ∈ Icc 0 L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ (A + B * ((L - s) * c) ^ 2) * c ^ 2) :
    (∫ s in (0 : ℝ)..L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) / c) ≤
      2 * (n : ℝ) * scale + 4 * A / scale + 8 * B / scale ^ 3 := by
  have h := D.woG hI hsub ow hL hc oM hmin
    (A := A * c ^ 2) (B := B * c ^ 4) (scale := scale * c)
    (by positivity) (by positivity) (mul_pos jg hc)
    (fun s hs => (hleft s hs).trans_eq (by ring))
    (fun s hs => (hright s hs).trans_eq (by ring))
  rw [intervalIntegral.integral_div]
  apply (div_le_iff₀ hc).mpr
  apply h.trans_eq
  field_simp
end PoincareMT.aO
end
section
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.doU
open aw8 anS dCZ
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem o63 (p : M) {K : Set M}
    (hK : IsClosed K) (hKU : K ⊆ (chartAt E p).source) :
    ∃ eta : M → ℝ, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ eta ∧
      (∀ x, eta x ∈ Icc 0 1) ∧ tsupport eta ⊆ (chartAt E p).source ∧
      ∀ x ∈ K, eta =ᶠ[𝓝 x] 1 := by
  have hd : Disjoint ((chartAt E p).source)ᶜ K :=
    disjoint_left.mpr (fun x hx hxK => hx (hKU hxK))
  obtain ⟨f, hzero, hone, hbounds⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
      (chartAt E p).open_source.isClosed_compl hK hd (n := (⊤ : ℕ∞))
  refine ⟨f, f.contMDiff, hbounds, ?_, ?_⟩
  · intro x hx
    by_contra hxU
    have hz : (f : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hxU)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
  · intro x hx
    exact hone.filter_mono (nhds_le_nhdsSet hx)
structure cbu (p : M) (K : Set M) where
  eta : M → ℝ
  zeta : M → ℝ
  gBF : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ eta
  vYd : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ zeta
  jIr : ∀ x, eta x ∈ Icc 0 1
  b6n : tsupport eta ⊆ (chartAt E p).source
  vYe : tsupport zeta ⊆ (chartAt E p).source
  dSH : ∀ x ∈ K, eta =ᶠ[𝓝 x] 1
  cSc : ∀ x ∈ tsupport eta, zeta =ᶠ[𝓝 x] 1
theorem lAv (p : M) {K : Set M} (hK : Qq K)
    (hKU : K ⊆ (chartAt E p).source) : Nonempty (cbu (n := n) p K) := by
  obtain ⟨eta, jh, vYf, gzg, a0o⟩ :=
    o63 p hK.isClosed hKU
  obtain ⟨zeta, axi, _, vYg, vYh⟩ :=
    o63 p (isClosed_tsupport eta) gzg
  exact ⟨⟨eta, zeta, jh, axi, vYf, gzg, vYg, a0o, vYh⟩⟩
namespace cbu
variable {p : M} {K : Set M} (C : cbu (n := n) p K)
def field (a : Fin n) : akQ (n := n) (M := M) :=
  ⟨fun x => C.zeta x • oX p a x,
    C.vYd.contMDiffOn.smul_section_of_tsupport
      (chartAt E p).open_source C.vYe (aXO p a)⟩
theorem cSb {x : M} (axi : C.zeta =ᶠ[𝓝 x] 1) (a : Fin n) :
    (C.field a : (y : M) → Qc (𝓡 n) y) =ᶠ[𝓝 x] oX p a := by
  filter_upwards [axi] with y hy
  change C.zeta y • oX p a y = oX p a y
  simp only [hy, Pi.one_apply, one_smul]
def matrix (g : RiemannianMetric n M) : M → Matrix (Fin n) (Fin n) ℝ :=
  d9H C.eta (fun x => (aq6 g (oX p) x).value)
theorem fjl (g : RiemannianMetric n M) (x : M) : (C.matrix g x).PosDef := by
  apply vUQ C.eta _
    (fun y => (C.jIr y).1) (fun y => (C.jIr y).2)
  intro y hy
  have hyU := C.b6n (subset_tsupport C.eta hy)
  exact euQ g (oX p) y
    (boQ p y hyU) (bMh p y hyU)
theorem gBU (g : RiemannianMetric n M) :
    Qg (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞ (fun x i j => C.matrix g x i j) := by
  apply vUR C.eta _
    (chartAt E p).open_source C.gBF C.b6n
  intro i j x hx
  have hs := gBV g (oX p) (fun a =>
    (aXO p a).contMDiffAt ((chartAt E p).open_source.mem_nhds hx))
  exact (contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp hs i) j).contMDiffWithinAt
theorem fjm (g : RiemannianMetric n M) (i j : Fin n) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => C.matrix g x i j) :=
  fun x => contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp (C.gBU g x) i) j
def jet (g : RiemannianMetric n M) (x : M) : boS (n := n) where
  value := C.matrix g x
  first a i j := aiC C.field [a] (fun y => C.matrix g y i j) x
  second a b i j := aiC C.field [a, b] (fun y => C.matrix g y i j) x
theorem vYi (g : RiemannianMetric n M) (x : M) (i j : Fin n) :
    C.matrix g x i j = C.matrix g x j i := by
  change C.eta x * g.inner x (oX p i x) (oX p j x) +
      (1 - C.eta x) * (1 : Matrix (Fin n) (Fin n) ℝ) i j =
    C.eta x * g.inner x (oX p j x) (oX p i x) +
      (1 - C.eta x) * (1 : Matrix (Fin n) (Fin n) ℝ) j i
  rw [g.symm x (oX p i x) (oX p j x)]
  simp only [Matrix.one_apply, eq_comm]
theorem vYj (g : RiemannianMetric n M) (x : M) (a b i j : Fin n) :
    (C.jet g x).second a b i j = (C.jet g x).second a b j i :=
  congrArg (fun f : M → ℝ => aiC C.field [a, b] f x)
    (funext (fun y => C.vYi g y i j))
theorem vYk (g : RiemannianMetric n M) {x : M}
    (hx : x ∉ tsupport C.eta) : C.matrix g =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp only [matrix, d9H, hy, Pi.zero_apply, zero_smul,
    sub_zero, one_smul, zero_add]
theorem vYl (g : RiemannianMetric n M) (x : M) (a b i j : Fin n) :
    (C.jet g x).second a b i j = (C.jet g x).second b a i j := by
  by_cases hx : x ∈ tsupport C.eta
  · have ha := C.cSb (C.cSc x hx) a
    have hb := C.cSb (C.cSc x hx) b
    have a3X : fRK (C.field a) (C.field b) x = 0 := by
      change VectorField.mlieBracket (𝓡 n) (C.field a) (C.field b) x = 0
      rw [ha.mlieBracket_vectorField_eq hb]
      exact jIC p x (C.b6n hx) a b
    have h := vYm (C.field a) (C.field b)
      (C.fjm g i j) x
    have hzero : ae1 (fRK (C.field a) (C.field b))
        (fun y => C.matrix g y i j) x = 0 := by
      simp only [ae1, a3X, map_zero]
    rw [hzero] at h
    exact sub_eq_zero.mp h.symm
  · have hconst : (fun y => C.matrix g y i j) =ᶠ[𝓝 x]
        fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      filter_upwards [C.vYk g hx] with y hy
      rw [hy]
    have hab := (lz7 C.field [a, b] hconst).eq_of_nhds
    have hba := (lz7 C.field [b, a] hconst).eq_of_nhds
    change aiC C.field [a, b] (fun y => C.matrix g y i j) x =
      aiC C.field [b, a] (fun y => C.matrix g y i j) x
    rw [hab, hba]
    have hD (k : Fin n) :
        ae1 (C.field k) (fun _ : M => (1 : Matrix (Fin n) (Fin n) ℝ) i j) =
          fun _ => 0 := by
      funext y
      simp only [ae1, mfderiv_const]
      rfl
    simp only [doR, fRL, hD]
    simp only [ae1, mfderiv_const]
    rfl
theorem gBW (g : RiemannianMetric n M) {x : M}
    (jh : C.eta =ᶠ[𝓝 x] 1) : C.matrix g =ᶠ[𝓝 x]
      fun y => (aq6 g (oX p) y).value :=
  vUU C.eta _ jh
theorem o64 (g : RiemannianMetric n M) {x : M}
    (jh : C.eta =ᶠ[𝓝 x] 1) (axi : C.zeta =ᶠ[𝓝 x] 1) (a i j : Fin n) :
    (fun y => (C.jet g y).first a i j) =ᶠ[𝓝 x]
      fun y => (aq6 g (oX p) y).first a i j := by
  have hv : (fun y => C.matrix g y i j) =ᶠ[𝓝 x]
      fun y => (aq6 g (oX p) y).value i j := by
    filter_upwards [C.gBW g jh] with y hy
    rw [hy]
  filter_upwards [hv.eventuallyEq_nhds, C.cSb axi a] with y hy aaL
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z => C.matrix g z i j) y (C.field a y) = _
  rw [hy.mfderiv_eq, aaL]
  rfl
theorem vYn (g : RiemannianMetric n M) {x : M}
    (jh : C.eta =ᶠ[𝓝 x] 1) (axi : C.zeta =ᶠ[𝓝 x] 1) :
    C.jet g x = aq6 g (oX p) x := by
  have hvalue := (C.gBW g jh).eq_of_nhds
  have fO : (C.jet g x).first = (aq6 g (oX p) x).first := by
    funext a i j
    exact (C.o64 g jh axi a i j).eq_of_nhds
  have kJ : (C.jet g x).second = (aq6 g (oX p) x).second := by
    funext a b i j
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (C.jet g y).first b i j) x (C.field a x) = _
    rw [(C.o64 g jh axi b i j).mfderiv_eq,
      (C.cSb axi a).eq_of_nhds]
    rfl
  change boS.mk (C.matrix g x) (C.jet g x).first (C.jet g x).second =
    boS.mk (aq6 g (oX p) x).value
      (aq6 g (oX p) x).first (aq6 g (oX p) x).second
  rw [hvalue, fO, kJ]
theorem cSe {x : M} (hx : x ∈ K) : x ∈ tsupport C.eta := by
  apply subset_tsupport C.eta
  change C.eta x ≠ 0
  have jh : C.eta x = 1 := (C.dSH x hx).eq_of_nhds
  rw [jh]
  exact one_ne_zero
theorem jID (g : RiemannianMetric n M) {x : M} (hx : x ∈ K) :
    C.jet g x = aq6 g (oX p) x := by
  have jh := C.dSH x hx
  exact C.vYn g jh (C.cSc x (C.cSe hx))
def fRM (g0 g : RiemannianMetric n M) (x : M) : db9 n :=
  cgV (C.jet g x) - cgV (C.jet g0 x)
def dC5 (g0 g : RiemannianMetric n M) (x : M) : cBk n :=
  (C.jet g x).second - (C.jet g0 x).second
def residual (g0 g : RiemannianMetric n M) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  ilJ (C.jet g0 x) (C.fRM g0 g x) (C.dC5 g0 g x)
theorem vYo (g0 g : RiemannianMetric n M) (x : M) (i j : Fin n) :
    C.residual g0 g x i j = bXp (C.jet g0 x) (C.jet g x) i j -
      bPN (C.jet g0 x).value⁻¹ (C.dC5 g0 g x) i j := by
  have hp : cgV (C.jet g0 x) + C.fRM g0 g x =
      cgV (C.jet g x) := by dsimp only [fRM]; abel
  have hq : (C.jet g0 x).second + C.dC5 g0 g x = (C.jet g x).second := by
    dsimp only [dC5]
    abel
  unfold residual ilJ
  rw [hp, hq]
  simp only [d9R,
    fRN, bXq, cgV]
theorem vYp (g0 g : RiemannianMetric n M)
    (B : aO g0) (D : aO g) {x : M} (hx : x ∈ K) (i j : Fin n) :
    C.residual g0 g x i j =
      -2 * D.e4 x (oX p i x) (oX p j x) +
        cun D (btI D B) x
          (oX p i x) (oX p j x) -
        bPN (C.jet g0 x).value⁻¹ (C.dC5 g0 g x) i j := by
  rw [C.vYo g0 g x i j]
  congr 1
  rw [C.jID g0 hx, C.jID g hx]
  exact lAR D B p
    (C.b6n (C.cSe hx)) i j
section lzO
variable {iota : Type*} [Fintype iota]
def fRO (g0 : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M)) (a : Fin n) (i : iota) (x : M) : ℝ :=
  g0.inner x (F i x) (C.field a x)
theorem lAS (g0 : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M)) (a : Fin n) (i : iota) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (C.fRO g0 F a i) :=
  cmL (cIX g0) (F i) (C.field a)
theorem lAT (g0 : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ i, g0.inner x (F i x) v • F i x) = v) (a : Fin n) (x : M) :
    C.field a x = ∑ i, C.fRO g0 F a i x • F i x :=
  (hF x (C.field a x)).symm
def eRJ (g0 : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M))
    (i j : Fin n) (a b : iota) (x : M) : ℝ :=
  C.eta x * C.fRO g0 F i a x * C.fRO g0 F j b x
theorem jIE (g0 : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M)) (i j : Fin n) (a b : iota) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (C.eRJ g0 F i j a b) :=
  (C.gBF.mul (C.lAS g0 F i a)).mul
    (C.lAS g0 F j b)
theorem vYq (g0 g h : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v) (x : M) (i j : Fin n) :
    C.matrix g x i j - C.matrix h x i j =
      ∑ a, ∑ b, C.eRJ g0 F i j a b x *
        (g.inner x (F a x) (F b x) - h.inner x (F a x) (F b x)) := by
  have a7E : C.matrix g x i j - C.matrix h x i j =
      C.eta x * (g.inner x (C.field i x) (C.field j x) -
        h.inner x (C.field i x) (C.field j x)) := by
    have hsub := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j)
      (vUS C.eta
        (fun y => (aq6 g (oX p) y).value)
        (fun y => (aq6 h (oX p) y).value) x)
    change C.matrix g x i j - C.matrix h x i j =
      C.eta x * (g.inner x (oX p i x) (oX p j x) -
        h.inner x (oX p i x) (oX p j x)) at hsub
    rw [hsub]
    by_cases hx : C.eta x = 0
    · simp only [hx, zero_mul]
    · have hs : x ∈ tsupport C.eta := subset_tsupport C.eta hx
      rw [(C.cSb (C.cSc x hs) i).eq_of_nhds,
        (C.cSb (C.cSc x hs) j).eq_of_nhds]
  have hpair (k : RiemannianMetric n M) :
      k.inner x (C.field i x) (C.field j x) =
        ∑ a, ∑ b, C.fRO g0 F i a x * C.fRO g0 F j b x *
          k.inner x (F a x) (F b x) := by
    rw [C.lAT g0 F hF i x, C.lAT g0 F hF j x]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [a7E, hpair g, hpair h, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [eRJ]
  ring
theorem o65 (g h : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M)) (w : List iota) (i j : Fin n) :
    aiC F w (fun x => C.matrix g x i j - C.matrix h x i j) =
      fun x => aiC F w (fun y => C.matrix g y i j) x -
        aiC F w (fun y => C.matrix h y i j) x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    rw [doR, ih]
    exact jIF (F a)
      ((cbt F w (C.fjm g i j)).mdifferentiable
        (by simp) x)
      ((cbt F w (C.fjm h i j)).mdifferentiable
        (by simp) x)
section vYr
open MeasureTheory gBX
variable [Qf M] [Qi M] (μ : Measure M) [IsFiniteMeasure μ]
section lz8
open scoped Matrix.Norms.Elementwise
end lz8
end vYr
end lzO
end cbu
end PoincareMT.doU
end
end
section
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u
namespace PoincareMT.fiT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def b6k (p : M) (v : E) : (y : M) → Qc (𝓡 n) y :=
  VectorField.mpullback (𝓡 n) 𝓘(ℝ, E) (chartAt E p) (fun _ => v)
def bPI (p : M) (W : (y : M) → Qc (𝓡 n) y) : E → E :=
  VectorField.mpullback 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm W
def dSx (g : RiemannianMetric n M) (p : M) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z
  exact (((ContinuousLinearMap.precompL (𝕜 := ℝ) E
    (g.inner ((chartAt E p).symm z))) A).comp A).flip
theorem gBb (g : RiemannianMetric n M) (p : M) (z u v : E) :
    dSx g p z u v =
      g.inner ((chartAt E p).symm z)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z u)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z v) := rfl
private theorem vR7 (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) :
    (mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x).IsInvertible :=
  ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hx, rfl⟩
private theorem lzz (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    (mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z).IsInvertible :=
  ⟨(mdifferentiable_chart (I := 𝓡 n) p).symm.mfderiv hz, rfl⟩
theorem vR8 (p : M) (v : E) {x : M}
    (hx : x ∈ (chartAt E p).source) :
    b6k p v x =
      mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm (chartAt E p x) v := by
  let A := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hx
  change A.toContinuousLinearMap.inverse v = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl
theorem ikU (p : M) (v : E) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    b6k p v ((chartAt E p).symm z) =
      mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z v := by
  rw [vR8 p v ((chartAt E p).map_target hz),
    (chartAt E p).right_inv hz]
theorem vR9 (p : M) (v : E) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    bPI p (b6k p v) z = v := by
  change (mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z).inverse
    (b6k p v ((chartAt E p).symm z)) = v
  rw [ikU p v hz]
  exact (lzz p hz).inverse_apply_self v
theorem o4Q (p : M)
    (W : (y : M) → Qc (𝓡 n) y) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z (bPI p W z) =
      W ((chartAt E p).symm z) :=
  (lzz p hz).self_apply_inverse _
theorem vSa (p : M)
    (W : (y : M) → Qc (𝓡 n) y) {z : E}
    (hz : z ∈ (chartAt E p).target) :
    bPI p W z =
      mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) ((chartAt E p).symm z)
        (W ((chartAt E p).symm z)) := by
  let A := (mdifferentiable_chart (I := 𝓡 n) p).symm.mfderiv hz
  change A.toContinuousLinearMap.inverse
    (W ((chartAt E p).symm z)) = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl
theorem vSb (p : M)
    (W : (y : M) → Qc (𝓡 n) y) {y : M}
    (hy : y ∈ (chartAt E p).source) :
    bPI p W (chartAt E p y) =
      mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) y (W y) := by
  rw [vSa p W ((chartAt E p).map_source hy),
    (chartAt E p).left_inv hy]
theorem o4R (p : M) (v : E) :
    Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (b6k p v)) (chartAt E p).source := by
  have hc : Qg 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y : E => (⟨y, v⟩ : Qo 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  intro x hx
  have lC : Ql (𝓡 n) 𝓘(ℝ, E) ∞ (chartAt E p) x :=
    (contMDiffOn_chart (I := 𝓡 n) (x := p) x hx).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hx)
  exact ((hc _).mpullback_vectorField_preimage
    lC
    (vR7 p hx) (by simp)).contMDiffWithinAt
theorem vSc (p : M)
    {W : (y : M) → Qc (𝓡 n) y} {z : E}
    (hz : z ∈ (chartAt E p).target)
    (hW : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% W) ((chartAt E p).symm z)) :
    Qw ℝ ∞ (bPI p W) z := by
  have hi : Ql 𝓘(ℝ, E) (𝓡 n) ∞ (chartAt E p).symm z :=
    (contMDiffOn_chart_symm (I := 𝓡 n) (x := p) z hz).contMDiffAt
      ((chartAt E p).open_target.mem_nhds hz)
  exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
    (hW.mpullback_vectorField_preimage hi
      (lzz p hz) (by simp))
theorem euD (g : RiemannianMetric n M) (p : M) :
    ContDiffOn ℝ ∞ (dSx g p) (chartAt E p).target := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi : Qh 𝓘(ℝ, E) (𝓡 n) ∞ (chartAt E p).symm
      (chartAt E p).target := contMDiffOn_chart_symm (I := 𝓡 n) (x := p)
  have aks := hi.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (chartAt E p).open_target.uniqueMDiffOn
  have hpush (u : E) : Qh 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun z : E => (⟨(chartAt E p).symm z,
        mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z u⟩ :
          Qo (𝓡 n) M)) (chartAt E p).target := by
    have hc : Qg 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun z : E => (⟨z, u⟩ : Qo 𝓘(ℝ, E) E)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have h := aks.comp hc.contMDiffOn (fun z hz => hz)
    change ContMDiffOn 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun z : E => (⟨(chartAt E p).symm z,
        mfderivWithin 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm (chartAt E p).target z u⟩ :
          Qo (𝓡 n) M)) (chartAt E p).target at h
    apply h.congr
    intro z hz
    rw [mfderivWithin_of_isOpen (chartAt E p).open_target hz]
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  exact ((hpush u).inner_bundle (hpush v)).contDiffOn
theorem vSd (p : M)
    {W : (y : M) → Qc (𝓡 n) y} {z : E}
    (hz : z ∈ (chartAt E p).target)
    (hW : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% W) ((chartAt E p).symm z)) (u : E) :
    bPI p (VectorField.mlieBracket (𝓡 n) W (b6k p u)) z =
      -fderiv ℝ (bPI p W) z u := by
  have hi : Ql 𝓘(ℝ, E) (𝓡 n) ∞ (chartAt E p).symm z :=
    (contMDiffOn_chart_symm (I := 𝓡 n) (x := p) z hz).contMDiffAt
      ((chartAt E p).open_target.mem_nhds hz)
  have hX := (o4R p u).contMDiffAt
    ((chartAt E p).open_source.mem_nhds ((chartAt E p).map_target hz))
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  letI : Qe (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) hmin
  have hnat := VectorField.mpullback_mlieBracket
    (hW.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp)) hi hmin
  have hc : bPI p (b6k p u) =ᶠ[𝓝 z] (fun _ => u) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hz] with w hw
    exact vR9 p u hw
  have apo :
      VectorField.mlieBracket 𝓘(ℝ, E) (bPI p W)
        (bPI p (b6k p u)) z =
      VectorField.mlieBracket 𝓘(ℝ, E) (bPI p W) (fun _ => u) z := by
    simp only [← VectorField.mlieBracketWithin_univ]
    exact (Filter.EventuallyEq.refl (𝓝 z) (bPI p W)).mlieBracketWithin_vectorField_eq_nhds hc
  change bPI p (VectorField.mlieBracket (𝓡 n) W (b6k p u)) z =
    VectorField.mlieBracket 𝓘(ℝ, E) (bPI p W)
      (bPI p (b6k p u)) z at hnat
  rw [hnat, apo, ← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin]
  simp [VectorField.lieBracketWithin]
theorem vSe
    {g : RiemannianMetric n M} (D : aO g) (p : M)
    {W : (y : M) → Qc (𝓡 n) y} {z : E}
    (hz : z ∈ (chartAt E p).target)
    (hW : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% W) ((chartAt E p).symm z)) (u v : E) :
    fRd (dSx g p) (bPI p W) z u v =
      anS.cun D W ((chartAt E p).symm z)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z u)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z v) := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hX (a : E) := (o4R p a).contMDiffAt
    ((chartAt E p).open_source.mem_nhds ((chartAt E p).map_target hz))
  have hpair : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (b6k p u y) (b6k p v y))
      ((chartAt E p).symm z) := (hX u).inner_bundle (hX v)
  have hi := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt_symm hz
  have hG : Qp ℝ (dSx g p) z :=
    ((euD g p).contDiffAt
      ((chartAt E p).open_target.mem_nhds hz)).differentiableAt (by simp)
  have heval := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).clm_apply
    (hasFDerivAt_const v z)
  have heval_apply :
      fderiv ℝ (fun w => dSx g p w u v) z (bPI p W z) =
        fderiv ℝ (dSx g p) z (bPI p W z) u v := by
    simpa using congrArg (fun L : E →L[ℝ] ℝ => L (bPI p W z)) heval.fderiv
  have hscalar :
      (fun w => g.inner ((chartAt E p).symm w)
        (b6k p u ((chartAt E p).symm w))
        (b6k p v ((chartAt E p).symm w))) =ᶠ[𝓝 z]
      (fun w => dSx g p w u v) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hz] with w hw
    rw [ikU p u hw, ikU p v hw]
    rfl
  have hbase :
      mvfderiv (𝓡 n)
        (fun y => g.inner y (b6k p u y) (b6k p v y))
        ((chartAt E p).symm z) (W ((chartAt E p).symm z)) =
      fderiv ℝ (dSx g p) z (bPI p W z) u v := by
    have hchain := mvfderiv_comp_apply_of_eq z
      (hpair.mdifferentiableAt (by simp)) hi rfl (bPI p W z)
    rw [o4Q p W hz] at hchain
    calc
      _ = mvfderiv 𝓘(ℝ, E)
          ((fun y => g.inner y (b6k p u y) (b6k p v y)) ∘
            (chartAt E p).symm) z (bPI p W z) := hchain.symm
      _ = fderiv ℝ
          ((fun y => g.inner y (b6k p u y) (b6k p v y)) ∘
            (chartAt E p).symm) z (bPI p W z) := by
        simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace] <;> rfl
      _ = fderiv ℝ (fun w => dSx g p w u v) z (bPI p W z) :=
        congrArg (fun L : E →L[ℝ] ℝ => L (bPI p W z)) hscalar.fderiv_eq
      _ = _ := heval_apply
  have a3X (a : E) :
      VectorField.mlieBracket (𝓡 n) W (b6k p a)
          ((chartAt E p).symm z) =
        -mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z
          (fderiv ℝ (bPI p W) z a) := by
    calc
      _ = mfderiv 𝓘(ℝ, E) (𝓡 n) (chartAt E p).symm z
          (bPI p (VectorField.mlieBracket (𝓡 n) W
            (b6k p a)) z) :=
        (o4Q p _ hz).symm
      _ = _ := by
        rw [vSd p hz hW a, map_neg]
  have gBc := anS.vSf D W
    (b6k p u) (b6k p v)
    (hW.mdifferentiableAt (by simp)) ((hX u).mdifferentiableAt (by simp))
    ((hX v).mdifferentiableAt (by simp))
  rw [hbase, a3X u, a3X v,
    ikU p u hz, ikU p v hz] at gBc
  simpa only [fRd, gBb, map_neg, neg_apply,
    sub_neg_eq_add] using gBc.symm
end PoincareMT.fiT
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
noncomputable section
open scoped ContDiff Topology
namespace PoincareMT.fiT
variable {E F : Type*} [Qk E] [Qs ℝ E]
  [Qk F] [Qs ℝ F]
theorem vRZ {U : Set E} (hU : IsOpen U)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Ico 0 T) {x : E} (hx : x ∈ U) :
    (t, x) ∈ closure (interior (Set.Ico 0 T ×ˢ U)) := by
  rw [interior_prod_eq, interior_Ico, hU.interior_eq, closure_prod_eq,
    closure_Ioo (ne_of_lt hT)]
  exact ⟨⟨ht.1, ht.2.le⟩, subset_closure hx⟩
private theorem o4K {f : ℝ × E → F}
    {J : Set ℝ} {U : Set E} {t : ℝ} {x : E}
    (hU : IsOpen U) (ht : t ∈ J) (hx : x ∈ U)
    (hf : DifferentiableWithinAt ℝ f (J ×ˢ U) (t, x)) :
    fderiv ℝ (fun z => f (t, z)) x =
      (fderivWithin ℝ f (J ×ˢ U) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hmaps : ∀ᶠ z in 𝓝 x, (t, z) ∈ J ×ˢ U := by
    filter_upwards [hU.mem_nhds hx] with z hz using ⟨ht, hz⟩
  exact (hf.hasFDerivWithinAt.comp_hasFDerivAt x
    (hasFDerivAt_prodMk_right t x) hmaps).fderiv
theorem o4L
    {f : ℝ × E → F} {V : F → F} {J : Set ℝ} {U : Set E} {t : ℝ} {x : E}
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (ht : t ∈ J) (hx : x ∈ U)
    (hinterior : (t, x) ∈ closure (interior (J ×ˢ U)))
    (hf : ContDiffWithinAt ℝ 2 f (J ×ˢ U) (t, x))
    (hV : Qp ℝ V (f (t, x)))
    (amZ : ∀ᶠ z in 𝓝 x,
      Qu (fun s => f (s, z)) (V (f (t, z))) J t)
    (u : E) :
    Qu (fun s => fderiv ℝ (fun z => f (s, z)) x u)
      (fderiv ℝ V (f (t, x)) (fderiv ℝ (fun z => f (t, z)) x u)) J t := by
  let S := J ×ˢ U
  have hS : UniqueDiffOn ℝ S := hJ.prod hU.uniqueDiffOn
  have hmem : (t, x) ∈ S := ⟨ht, hx⟩
  have hfd : DifferentiableWithinAt ℝ (fderivWithin ℝ f S) S (t, x) :=
    (hf.fderivWithin_right hS (m := 1) (by norm_num) hmem).differentiableWithinAt one_ne_zero
  have hlocal : ∀ᶠ q in 𝓝[S] (t, x), DifferentiableWithinAt ℝ f S q := by
    have h := hf.eventually (by norm_num)
    rw [Set.insert_eq_of_mem hmem] at h
    exact h.mono fun _ hq => hq.differentiableWithinAt two_ne_zero
  have o4M : Set.MapsTo (fun s : ℝ => (s, x)) J S := fun _ hs => ⟨hs, hx⟩
  have htx : Filter.Tendsto (fun s : ℝ => (s, x)) (𝓝[J] t) (𝓝[S] (t, x)) :=
    (show ContinuousWithinAt (fun s : ℝ => (s, x)) J t from by fun_prop).tendsto_nhdsWithin o4M
  have lzv : ∀ᶠ z in 𝓝 x, (t, z) ∈ S := by
    filter_upwards [hU.mem_nhds hx] with z hz using ⟨ht, hz⟩
  have htz : Filter.Tendsto (fun z : E => (t, z)) (𝓝 x) (𝓝[S] (t, x)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.prodMk continuous_id).continuousAt, lzv⟩
  have htime : (fun z => fderivWithin ℝ f S (t, z) (1, 0)) =ᶠ[𝓝 x]
      (fun z => V (f (t, z))) := by
    filter_upwards [htz hlocal, amZ, hU.mem_nhds hx] with z hz azn hzU
    have w8 : Qu (fun s : ℝ => (s, z)) (1, 0) J t := by
      simpa using HasDerivWithinAt.prodMk (hasDerivWithinAt_id t J)
        (hasDerivWithinAt_const t J z)
    have aak := HasFDerivWithinAt.comp_hasDerivWithinAt t
      (f := fun s : ℝ => (s, z)) hz.hasFDerivWithinAt w8
      (fun _ hs => ⟨hs, hzU⟩)
    exact (hJ t ht).eq_deriv _ aak azn
  have w8 : Qu (fun s : ℝ => (s, x)) (1, 0) J t := by
    simpa using HasDerivWithinAt.prodMk (hasDerivWithinAt_id t J)
      (hasDerivWithinAt_const t J x)
  have lzw := (HasFDerivWithinAt.comp_hasDerivWithinAt t
    (f := fun s : ℝ => (s, x)) hfd.hasFDerivWithinAt w8 o4M).clm_apply
      (hasDerivWithinAt_const t J ((0, u) : ℝ × E))
  have ag1 :
      (fun s => fderiv ℝ (fun z => f (s, z)) x u) =ᶠ[𝓝[J] t]
        (fun s => fderivWithin ℝ f S (s, x) (0, u)) := by
    filter_upwards [htx hlocal, self_mem_nhdsWithin] with s hs hsJ
    rw [o4K hU hsJ hx hs]
    rfl
  have vR0 : Qu (fun s => fderiv ℝ (fun z => f (s, z)) x u)
      (fderivWithin ℝ (fderivWithin ℝ f S) S (t, x) (1, 0) (0, u)) J t := by
    have hval : fderiv ℝ (fun z => f (t, z)) x u =
        fderivWithin ℝ f S (t, x) (0, u) := by
      rw [o4K hU ht hx (hf.differentiableWithinAt two_ne_zero)]
      rfl
    apply HasDerivWithinAt.congr_of_eventuallyEq _ ag1 hval
    simpa only [map_zero, add_zero, Function.comp_apply] using lzw
  have fQ0 : HasFDerivAt (fun z => fderivWithin ℝ f S (t, z) (1, 0))
      (((fderivWithin ℝ (fderivWithin ℝ f S) S (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0)) x := by
    have h := (hfd.hasFDerivWithinAt.comp_hasFDerivAt x
      (hasFDerivAt_prodMk_right t x) lzv).clm_apply
      (hasFDerivAt_const ((1, 0) : ℝ × E) x)
    simpa using h
  have sO : Qp ℝ (fun z => f (t, z)) x :=
    ((hf.differentiableWithinAt two_ne_zero).hasFDerivWithinAt.comp_hasFDerivAt x
      (hasFDerivAt_prodMk_right t x) lzv).differentiableAt
  have hcomp : HasFDerivAt (fun z => V (f (t, z)))
      ((fderiv ℝ V (f (t, x))).comp (fderiv ℝ (fun z => f (t, z)) x)) x :=
    hV.hasFDerivAt.comp x sO.hasFDerivAt
  have ikT := (fQ0.congr_of_eventuallyEq htime.symm).unique hcomp
  have aIE := hf.isSymmSndFDerivWithinAt (by
    rw [minSmoothness_of_isRCLikeNormedField]) hS hinterior hmem
  apply vR0.congr_deriv
  calc
    fderivWithin ℝ (fderivWithin ℝ f S) S (t, x) (1, 0) (0, u) =
        fderivWithin ℝ (fderivWithin ℝ f S) S (t, x) (0, u) (1, 0) :=
      aIE.eq (1, 0) (0, u)
    _ = _ := congrArg (fun A : E →L[ℝ] F => A u) ikT
theorem vR1
    {f : ℝ × E → F} {V : F → F}
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {J : Set ℝ} {U : Set E} {t : ℝ} {x : E}
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (ht : t ∈ J) (hx : x ∈ U)
    (hinterior : (t, x) ∈ closure (interior (J ×ˢ U)))
    (hf : ContDiffWithinAt ℝ 2 f (J ×ˢ U) (t, x))
    (hV : Qp ℝ V (f (t, x)))
    (hG : Qp ℝ G (f (t, x)))
    (amZ : ∀ᶠ z in 𝓝 x,
      Qu (fun s => f (s, z)) (V (f (t, z))) J t)
    (u v : E) :
    Qu
      (fun s => G (f (s, x))
        (fderiv ℝ (fun z => f (s, z)) x u)
        (fderiv ℝ (fun z => f (s, z)) x v))
      (fRd G V (f (t, x))
        (fderiv ℝ (fun z => f (t, z)) x u)
        (fderiv ℝ (fun z => f (t, z)) x v)) J t := by
  have hbase : Qu (fun s => G (f (s, x)))
      (fderiv ℝ G (f (t, x)) (V (f (t, x)))) J t :=
    HasFDerivAt.comp_hasDerivWithinAt t (l := G)
      (f := fun s : ℝ => f (s, x)) hG.hasFDerivAt amZ.self_of_nhds
  have hu := o4L hU hJ ht hx hinterior hf hV amZ u
  have hv := o4L hU hJ ht hx hinterior hf hV amZ v
  simpa only [fRd, ContinuousLinearMap.add_apply, Function.comp_apply]
    using (hbase.clm_apply hu).clm_apply hv
end PoincareMT.fiT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Manifold
open scoped Topology ContDiff Bundle
noncomputable section
namespace PoincareMT.o4J
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
local notation "J" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ, ℝ)
def bTt (X : (q : M × ℝ) → Qc I q.1)
    (q : M × ℝ) : Qc J q := (X q, 1)
theorem jHK {k : ℕ∞}
    (X : (q : M × ℝ) → Qc I q.1)
    (hX : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q => (Bundle.TotalSpace.mk' E q.1 (X q) : Qo I M))) :
    Qg J (ModelWithCorners.prod J 𝓘(ℝ, E × ℝ)) k
      (fun q => (⟨q, bTt X q⟩ : Qo J (M × ℝ))) := by
  have hone : Qg 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) k
      (fun t : ℝ => (Bundle.TotalSpace.mk' ℝ t (1 : ℝ) : Qo 𝓘(ℝ, ℝ) ℝ)) := by
    intro t
    apply (contMDiffAt_vectorSpace_iff_contDiffAt
      (V := fun _ : ℝ => ((1 : ℝ) : Qc 𝓘(ℝ, ℝ) t))).2
    exact contDiffAt_const
  have ht := hone.comp
    (contMDiff_snd : Qg J 𝓘(ℝ, ℝ) k (fun q : M × ℝ => q.2))
  have hpair := hX.prodMk ht
  have hsymm : Qg
      ((ModelWithCorners.prod I 𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      (ModelWithCorners.prod J 𝓘(ℝ, E × ℝ)) k
      ((equivTangentBundleProd I M 𝓘(ℝ, ℝ) ℝ).symm) :=
    contMDiff_equivTangentBundleProd_symm
  exact hsymm.comp hpair
open gr4
set_option backward.isDefEq.respectTransparency false in
theorem gBd
    (X : (q : M × ℝ) → Qc I q.1)
    {ε : ℝ} (hε : 0 < ε) {α : (M × ℝ) × ℝ → M × ℝ} {z : M × ℝ}
    (hzero : α (z, 0) = z)
    (aak : Qr (fun s => α (z, s)) (bTt X) (Ioo (-ε) ε))
    {s : ℝ} (hs : s ∈ Ioo (-ε) ε) : (α (z, s)).2 = z.2 + s := by
  have hder (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      Qn (fun u => (α (z, u)).2) 1 t := by
    have hp := (hasMFDerivAt_snd (α (z, t))).comp t
      ((aak t ht).hasMFDerivAt (Ioo_mem_nhds ht.1 ht.2))
    have hD : (1 : ℝ →L[ℝ] ℝ) =
        (ContinuousLinearMap.snd ℝ (Qc I (α (z, t)).1)
          (Qc 𝓘(ℝ, ℝ) (α (z, t)).2)) ∘L
            ((1 : ℝ →L[ℝ] ℝ).smulRight (bTt X (α (z, t)))) := by
      apply ContinuousLinearMap.ext
      intro r
      change r = (r • (X (α (z, t)), (1 : ℝ))).2
      change r = r * (1 : ℝ)
      exact (mul_one r).symm
    change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => (α (z, u)).2) t
      ((ContinuousLinearMap.snd ℝ (Qc I (α (z, t)).1)
        (Qc 𝓘(ℝ, ℝ) (α (z, t)).2)) ∘L
          ((1 : ℝ →L[ℝ] ℝ).smulRight (bTt X (α (z, t))))) at hp
    have hp' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => (α (z, u)).2) t
        (1 : ℝ →L[ℝ] ℝ) := hp.congr_mfderiv hD.symm
    have hfd : HasFDerivAt (fun u : ℝ => (α (z, u)).2) (1 : ℝ →L[ℝ] ℝ) t :=
      hp'.hasFDerivAt
    simpa only [one_apply_eq_self] using hfd.hasDerivAt
  have aj7 (t : ℝ) : Qn (fun u : ℝ => z.2 + u) 1 t :=
    (hasDerivAt_id t).const_add z.2
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (fun t _ => (aj7 t).differentiableAt.differentiableWithinAt)
    (fun t ht => (hder t ht).deriv.trans (aj7 t).deriv.symm)
    (show 0 ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε, hε⟩)
    (by simp only [hzero, add_zero]) hs
theorem vSg
    (X : (q : M × ℝ) → Qc I q.1)
    {ε : ℝ} {α : (M × ℝ) × ℝ → M × ℝ} {z : M × ℝ}
    (aak : Qr (fun s => α (z, s)) (bTt X) (Ioo (-ε) ε))
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => (α (z, s)).1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (α (z, t)))) := by
  have hp := (hasMFDerivAt_fst (α (z, t))).comp t
    ((aak t ht).hasMFDerivAt (Ioo_mem_nhds ht.1 ht.2))
  have hD : (1 : ℝ →L[ℝ] ℝ).smulRight (X (α (z, t))) =
      (ContinuousLinearMap.fst ℝ (Qc I (α (z, t)).1)
        (Qc 𝓘(ℝ, ℝ) (α (z, t)).2)) ∘L
          ((1 : ℝ →L[ℝ] ℝ).smulRight (bTt X (α (z, t)))) := by
    apply ContinuousLinearMap.ext
    intro r
    rfl
  rw [hD]
  exact hp
variable [T2Space M]
set_option backward.isDefEq.respectTransparency false in
theorem o4S [CompactSpace M]
    {k : ℕ∞} (hk : k ≠ 0)
    (X : (q : M × ℝ) → Qc I q.1)
    (hX : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q => (Bundle.TotalSpace.mk' E q.1 (X q) : Qo I M))) :
    ∃ U : Set (M × ℝ), IsOpen U ∧
      ((univ : Set M) ×ˢ Icc (-1 : ℝ) 1) ⊆ U ∧
      ∃ ε > 0, ∃ α : (M × ℝ) × ℝ → M × ℝ,
        (∀ z ∈ U, α (z, 0) = z) ∧
        (∀ z ∈ U, Qr (fun s => α (z, s)) (bTt X) (Ioo (-ε) ε)) ∧
        Qh (ModelWithCorners.prod J 𝓘(ℝ, ℝ)) J k α (U ×ˢ Ioo (-ε) ε) := by
  have hprod : Qe J ∞ (M × ℝ) := inferInstance
  letI : Qd (E × ℝ) (M × ℝ) := prodChartedSpace E M ℝ ℝ
  letI : Qe 𝓘(ℝ, E × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact hprod
  have hV : Qg 𝓘(ℝ, E × ℝ)
      (𝓘(ℝ, E × ℝ).prod 𝓘(ℝ, E × ℝ)) k
      (fun z => (⟨z, bTt X z⟩ : Qo 𝓘(ℝ, E × ℝ) (M × ℝ))) := by
    simpa +instances only [modelWithCornersSelf_prod] using jHK X hX
  obtain ⟨U, hUo, hK, ε, hε, α, hzero, aak, hsm⟩ :=
    k0l hk (bTt X) hV
      (isCompact_univ.prod (isCompact_Icc : Qq (Icc (-1 : ℝ) 1)))
  refine ⟨U, hUo, hK, ε, hε, α, hzero, ?_, ?_⟩
  · intro z hz
    exact aak z hz
  · simp_rw +instances [modelWithCornersSelf_prod] at hsm
    exact hsm
theorem vSh
    (X Y : (q : M × ℝ) → Qc I q.1)
    (hX : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) 1
      (fun q => (Bundle.TotalSpace.mk' E q.1 (X q) : Qo I M)))
    {T ε η : ℝ} (hT : 0 < T) (hTε : T ≤ ε) (hη : 0 < η)
    (hYX : ∀ q : M × ℝ, q.2 ∈ Ico 0 T → Y q = X q)
    {α β : (M × ℝ) × ℝ → M × ℝ} {x : M}
    (hα0 : α ((x, 0), 0) = (x, 0))
    (hα : Qr (fun s => α ((x, 0), s)) (bTt X) (Ioo (-ε) ε))
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d < T) (hdη : d < η)
    (hβ0 : β (α ((x, 0), a), 0) = α ((x, 0), a))
    (hβ : Qr (fun s => β (α ((x, 0), a), s))
      (bTt Y) (Ioo (-η) η)) :
    β (α ((x, 0), a), d) = α ((x, 0), a + d) := by
  have hε : 0 < ε := hT.trans_le hTε
  have haT : a < T := by linarith
  have dOG : (α ((x, 0), a)).2 = a := by
    simpa only [zero_add] using gBd X hε hα0 hα
      (show a ∈ Ioo (-ε) ε from ⟨by linarith, haT.trans_le hTε⟩)
  let L := min η (T - a)
  have hL : 0 < L := lt_min hη (sub_pos.mpr haT)
  have hdL : d < L := lt_min hdη (by linarith)
  have hsub : Ico 0 L ⊆ Ioo (-η) η := by
    intro s hs
    exact ⟨(neg_lt_zero.mpr hη).trans_le hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hβX : Qr (fun s => β (α ((x, 0), a), s))
      (bTt X) (Ico 0 L) := by
    intro s hs
    have htime := gBd Y hη hβ0 hβ (hsub hs)
    rw [dOG] at htime
    have habs : (β (α ((x, 0), a), s)).2 ∈ Ico 0 T := by
      rw [htime]
      exact ⟨add_nonneg ha hs.1, by linarith [hs.2.trans_le (min_le_right η (T - a))]⟩
    have aaL : bTt Y (β (α ((x, 0), a), s)) =
        bTt X (β (α ((x, 0), a), s)) := by
      dsimp only [bTt]
      rw [hYX _ habs]
    have hder := (hβ.mono hsub) s hs
    simpa only [aaL] using hder
  have hshift : Ico 0 L ⊆ {s : ℝ | s + a ∈ Ioo (-ε) ε} := by
    intro s hs
    refine ⟨by linarith [hs.1], ?_⟩
    have hsL : s < T - a := hs.2.trans_le (min_le_right _ _)
    linarith
  have heq := k0d (jHK X hX) hL hβX
    ((hα.comp_add a).mono hshift) (by simpa only [Function.comp_apply, zero_add] using hβ0)
  simpa only [Function.comp_apply, add_comm d a] using heq ⟨hd, hdL⟩
def a73 (α : (M × ℝ) × ℝ → M × ℝ) (a d : ℝ) (x : M) : M :=
  (α ((x, a), d)).1
theorem lzA
    (X : (q : M × ℝ) → Qc I q.1)
    (hX : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) 1
      (fun q => (Bundle.TotalSpace.mk' E q.1 (X q) : Qo I M)))
    {U : Set (M × ℝ)} (hK : ((univ : Set M) ×ˢ Icc (-1 : ℝ) 1) ⊆ U)
    {ε : ℝ} (hε : 0 < ε) {α : (M × ℝ) × ℝ → M × ℝ}
    (hzero : ∀ z ∈ U, α (z, 0) = z)
    (aak : ∀ z ∈ U,
      Qr (fun s => α (z, s)) (bTt X) (Ioo (-ε) ε))
    {a d : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (had : a + d ∈ Icc (-1 : ℝ) 1)
    (hd : d ∈ Ioo (-(ε / 2)) (ε / 2)) :
    Function.LeftInverse (a73 α (a + d) (-d)) (a73 α a d) ∧
      Function.RightInverse (a73 α (a + d) (-d)) (a73 α a d) := by
  have cQ : Ioo (-(ε / 2)) (ε / 2) ⊆ Ioo (-ε) ε :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hnd : -d ∈ Ioo (-(ε / 2)) (ε / 2) :=
    ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hstart (x : M) {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1) : (x, b) ∈ U :=
    hK ⟨mem_univ _, hb⟩
  have hf (x : M) : α ((x, a), d) = (a73 α a d x, a + d) := by
    apply Prod.ext
    · rfl
    exact gBd X hε (hzero _ (hstart x ha))
      (aak _ (hstart x ha)) (cQ hd)
  have hr (x : M) : α ((x, a + d), -d) = (a73 α (a + d) (-d) x, a) := by
    apply Prod.ext
    · rfl
    simpa only [add_neg_cancel_right] using
      gBd X hε (hzero _ (hstart x had))
        (aak _ (hstart x had)) (cQ hnd)
  constructor
  · intro x
    have hret : α ((x, a), d) ∈ U := by
      rw [hf x]
      exact hstart _ had
    have h := jHH (jHK X hX) hε hzero aak
      (hstart x ha) hd hret
    rw [hf x] at h
    exact congrArg Prod.fst h
  · intro x
    have hret : α ((x, a + d), -d) ∈ U := by
      rw [hr x]
      exact hstart _ ha
    have h := jHH (jHK X hX) hε hzero aak
      (hstart x had) hnd hret
    rw [hr x, neg_neg] at h
    exact congrArg Prod.fst h
theorem o4T {k : ℕ∞}
    {U : Set (M × ℝ)} {ε : ℝ} {α : (M × ℝ) × ℝ → M × ℝ}
    (hα : Qh (ModelWithCorners.prod J 𝓘(ℝ, ℝ)) J k α
      (U ×ˢ Ioo (-ε) ε))
    {S : Set ℝ} (a d : ℝ)
    (ha : ∀ t ∈ S, ∀ x : M, (x, a * t) ∈ U)
    (hd : ∀ t ∈ S, d * t ∈ Ioo (-ε) ε) :
    Qh (𝓘(ℝ, ℝ).prod I) I k
      (fun q : ℝ × M => a73 α (a * q.1) (d * q.1) q.2) (S ×ˢ univ) := by
  have ha' : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k (fun t : ℝ => a * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hd' : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k (fun t : ℝ => d * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have he : Qg (𝓘(ℝ, ℝ).prod I) (ModelWithCorners.prod J 𝓘(ℝ, ℝ)) k
      (fun q : ℝ × M => ((q.2, a * q.1), d * q.1)) :=
    (contMDiff_snd.prodMk (ha'.comp contMDiff_fst)).prodMk (hd'.comp contMDiff_fst)
  have hh : Qh (𝓘(ℝ, ℝ).prod I) J k
      (fun q : ℝ × M => α ((q.2, a * q.1), d * q.1)) (S ×ˢ univ) :=
    hα.comp he.contMDiffOn (fun q hq => ⟨ha _ hq.1 _, hd _ hq.1⟩)
  exact fun q hq => (hh q hq).fst
def dSy (α : (M × ℝ) × ℝ → M × ℝ) (c : ℝ) : ℕ → ℝ → M → M
  | 0, _, x => x
  | j + 1, t, x => a73 α ((j : ℝ) * c * t) (c * t) (dSy α c j t x)
def euE (α : (M × ℝ) × ℝ → M × ℝ) (c : ℝ) : ℕ → ℝ → M → M
  | 0, _, x => x
  | j + 1, t, x => euE α c j t
      (a73 α (((j : ℝ) + 1) * c * t) (-(c * t)) x)
theorem vSj {k : ℕ∞} {α : (M × ℝ) × ℝ → M × ℝ}
    {c : ℝ} {m : ℕ} {S : Set ℝ}
    (hstep : ∀ j < m, Qh (𝓘(ℝ, ℝ).prod I) I k
      (fun q : ℝ × M => a73 α ((j : ℝ) * c * q.1) (c * q.1) q.2)
      (S ×ˢ univ)) :
    ∀ j ≤ m, Qh (𝓘(ℝ, ℝ).prod I) I k
      (fun q : ℝ × M => dSy α c j q.1 q.2) (S ×ˢ univ) := by
  intro j
  induction j with
  | zero => intro _; exact contMDiff_snd.contMDiffOn
  | succ j ih =>
      intro hj
      exact (hstep j (Nat.lt_of_succ_le hj)).comp
        (contMDiff_fst.contMDiffOn.prodMk (ih (Nat.le_of_succ_le hj)))
        (fun q hq => ⟨hq.1, mem_univ _⟩)
theorem vSk {k : ℕ∞} {α : (M × ℝ) × ℝ → M × ℝ}
    {c : ℝ} {m : ℕ} {S : Set ℝ}
    (hstep : ∀ j < m, Qh (𝓘(ℝ, ℝ).prod I) I k
      (fun q : ℝ × M => a73 α (((j : ℝ) + 1) * c * q.1) (-(c * q.1)) q.2)
      (S ×ˢ univ)) :
    ∀ j ≤ m, Qh (𝓘(ℝ, ℝ).prod I) I k
      (fun q : ℝ × M => euE α c j q.1 q.2) (S ×ˢ univ) := by
  intro j
  induction j with
  | zero => intro _; exact contMDiff_snd.contMDiffOn
  | succ j ih =>
      intro hj
      exact (ih (Nat.le_of_succ_le hj)).comp
        (contMDiff_fst.contMDiffOn.prodMk (hstep j (Nat.lt_of_succ_le hj)))
        (fun q hq => ⟨hq.1, mem_univ _⟩)
theorem vSl {α : (M × ℝ) × ℝ → M × ℝ} {c t : ℝ} {m : ℕ}
    (hstep : ∀ j < m,
      Function.LeftInverse (a73 α (((j : ℝ) + 1) * c * t) (-(c * t)))
        (a73 α ((j : ℝ) * c * t) (c * t)) ∧
      Function.RightInverse (a73 α (((j : ℝ) + 1) * c * t) (-(c * t)))
        (a73 α ((j : ℝ) * c * t) (c * t))) :
    ∀ j ≤ m, Function.LeftInverse (euE α c j t) (dSy α c j t) ∧
      Function.RightInverse (euE α c j t) (dSy α c j t) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ j ih =>
      intro hj
      obtain ⟨hleft, hright⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨vSm, jHL⟩ := hstep j (Nat.lt_of_succ_le hj)
      constructor
      · intro x
        change euE α c j t
          (a73 α (((j : ℝ) + 1) * c * t) (-(c * t))
            (a73 α ((j : ℝ) * c * t) (c * t) (dSy α c j t x))) = x
        rw [vSm]
        exact hleft x
      · intro x
        change a73 α ((j : ℝ) * c * t) (c * t)
          (dSy α c j t (euE α c j t
            (a73 α (((j : ℝ) + 1) * c * t) (-(c * t)) x))) = x
        rw [hright]
        exact jHL x
theorem lzB {c t : ℝ} {m j : ℕ}
    (hc : 0 ≤ c) (hmc : (m : ℝ) * c = 1) (ht : 0 ≤ t) (hj : j ≤ m) :
    0 ≤ (j : ℝ) * c * t ∧ (j : ℝ) * c * t ≤ t := by
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hc) ht, ?_⟩
  calc
    (j : ℝ) * c * t = (j : ℝ) * (c * t) := mul_assoc _ _ _
    _ ≤ (m : ℝ) * (c * t) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (mul_nonneg hc ht)
    _ = t := by rw [← mul_assoc, hmc, one_mul]
theorem vSn
    (X Y : (q : M × ℝ) → Qc I q.1)
    (hX : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) 1
      (fun q => (Bundle.TotalSpace.mk' E q.1 (X q) : Qo I M)))
    {T ε η : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hTε : T ≤ ε) (hη : 0 < η)
    (hYX : ∀ q : M × ℝ, q.2 ∈ Ico 0 T → Y q = X q)
    {α β : (M × ℝ) × ℝ → M × ℝ}
    (hα0 : ∀ x : M, α ((x, 0), 0) = (x, 0))
    (hα : ∀ x : M,
      Qr (fun s => α ((x, 0), s)) (bTt X) (Ioo (-ε) ε))
    {U : Set (M × ℝ)} (hK : ((univ : Set M) ×ˢ Icc (-1 : ℝ) 1) ⊆ U)
    (hβ0 : ∀ z ∈ U, β (z, 0) = z)
    (hβ : ∀ z ∈ U,
      Qr (fun s => β (z, s)) (bTt Y) (Ioo (-η) η))
    {c : ℝ} {m : ℕ} (hc : 0 ≤ c) (hmc : (m : ℝ) * c = 1) (hcη : c < η / 2)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∀ j ≤ m, ∀ x : M, dSy β c j t x = a73 α 0 ((j : ℝ) * c * t) x := by
  have hε : 0 < ε := hT.trans_le hTε
  have hdt : c * t < η := by
    have hct : c * t ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht.2.le.trans hT1) hc
    linarith
  intro j
  induction j with
  | zero =>
      intro _ x
      simpa only [dSy, a73, Nat.cast_zero, zero_mul] using
        (congrArg Prod.fst (hα0 x)).symm
  | succ j ih =>
      intro hj x
      let a := (j : ℝ) * c * t
      let d := c * t
      have ha := lzB hc hmc ht.1 (Nat.le_of_succ_le hj)
      have had := lzB hc hmc ht.1 hj
      have haT : a < T := ha.2.trans_lt ht.2
      have vSo : a + d < T := by
        have h := had.2.trans_lt ht.2
        simpa only [a, d, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h
      have jU : α ((x, 0), a) = (a73 α 0 a x, a) := by
        apply Prod.ext
        · rfl
        simpa only [zero_add] using gBd X hε (hα0 x) (hα x)
          (show a ∈ Ioo (-ε) ε from ⟨by linarith [ha.1], haT.trans_le hTε⟩)
      have hstart : α ((x, 0), a) ∈ U := by
        rw [jU]
        exact hK ⟨mem_univ _, ⟨by linarith [ha.1], ha.2.trans (ht.2.le.trans hT1)⟩⟩
      have hcmp := congrArg Prod.fst (vSh X Y hX hT hTε hη hYX
        (hα0 x) (hα x) ha.1 (mul_nonneg hc ht.1) vSo hdt
        (hβ0 _ hstart) (hβ _ hstart))
      rw [jU] at hcmp
      change a73 β a d (dSy β c j t x) =
        a73 α 0 (((j + 1 : ℕ) : ℝ) * c * t) x
      rw [ih (Nat.le_of_succ_le hj) x]
      simpa only [a, d, a73, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hcmp
theorem vSp [CompactSpace M]
    (X Y : (q : M × ℝ) → Qc I q.1)
    (hX : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) 1
      (fun q => (Bundle.TotalSpace.mk' E q.1 (X q) : Qo I M)))
    {k : ℕ∞} (hk : k ≠ 0)
    (hY : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q => (Bundle.TotalSpace.mk' E q.1 (Y q) : Qo I M)))
    {T ε : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hTε : T ≤ ε / 2)
    (hYX : ∀ q : M × ℝ, q.2 ∈ Ico 0 T → Y q = X q)
    {U : Set (M × ℝ)} (hK : ((univ : Set M) ×ˢ Icc (-1 : ℝ) 1) ⊆ U)
    {α : (M × ℝ) × ℝ → M × ℝ}
    (hα0 : ∀ z ∈ U, α (z, 0) = z)
    (hα : ∀ z ∈ U,
      Qr (fun s => α (z, s)) (bTt X) (Ioo (-ε) ε)) :
    Qh (𝓘(ℝ, ℝ).prod I) I k
      (fun q : ℝ × M => a73 α 0 q.1 q.2) (Ico 0 T ×ˢ univ) ∧
    Qh (𝓘(ℝ, ℝ).prod I) I k
      (fun q : ℝ × M => a73 α q.1 (-q.1) q.2) (Ico 0 T ×ˢ univ) := by
  obtain ⟨A, _, hKA, η, hη, β, hβ0, hβ, ikV⟩ :=
    o4S hk Y hY
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt (half_pos hη)
  let m : ℕ := l + 1
  let c : ℝ := (m : ℝ)⁻¹
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  have hc : 0 ≤ c := (inv_pos.mpr hm).le
  have hmc : (m : ℝ) * c = 1 := mul_inv_cancel₀ (ne_of_gt hm)
  have hcη : c < η / 2 := by
    simpa only [c, m, Nat.cast_add, Nat.cast_one, one_div] using hl
  have hε : 0 < ε := by linarith
  have hY1 : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) 1
      (fun q => (Bundle.TotalSpace.mk' E q.1 (Y q) : Qo I M)) :=
    hY.of_le (by exact_mod_cast (Order.one_le_iff_ne_zero.mpr hk : (1 : ℕ∞) ≤ k))
  have axB {t : ℝ} (ht : t ∈ Ico 0 T) {j : ℕ} (hj : j ≤ m) :
      (j : ℝ) * c * t ∈ Icc (-1 : ℝ) 1 := by
    have h := lzB hc hmc ht.1 hj
    exact ⟨by linarith [h.1], h.2.trans (ht.2.le.trans hT1)⟩
  have cQ {t : ℝ} (ht : t ∈ Ico 0 T) :
      c * t ∈ Ioo (-(η / 2)) (η / 2) := by
    have hct : c * t ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht.2.le.trans hT1) hc
    exact ⟨by linarith [mul_nonneg hc ht.1], hct.trans_lt hcη⟩
  have kL : Ioo (-(η / 2)) (η / 2) ⊆ Ioo (-η) η :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have vSq (j : ℕ) (hj : j < m) :
      Qh (𝓘(ℝ, ℝ).prod I) I k
        (fun q : ℝ × M => a73 β ((j : ℝ) * c * q.1) (c * q.1) q.2)
        (Ico 0 T ×ˢ univ) :=
    o4T ikV ((j : ℝ) * c) c
      (fun t ht x => hKA ⟨mem_univ _, axB ht hj.le⟩)
      (fun _ ht => kL (cQ ht))
  have euF (j : ℕ) (hj : j < m) :
      Qh (𝓘(ℝ, ℝ).prod I) I k
        (fun q : ℝ × M => a73 β (((j : ℝ) + 1) * c * q.1) (-(c * q.1)) q.2)
        (Ico 0 T ×ˢ univ) := by
    have h := o4T ikV (((j : ℝ) + 1) * c) (-c)
      (S := Ico 0 T) (fun t ht x => hKA ⟨mem_univ _, by
        simpa only [Nat.cast_succ] using axB ht (Nat.succ_le_of_lt hj)⟩)
      (fun t ht => by
        have hs := kL (cQ ht)
        rw [neg_mul]
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    simpa only [neg_mul] using h
  have hfinv {t : ℝ} (ht : t ∈ Ico 0 T) :
      Function.LeftInverse (euE β c m t) (dSy β c m t) ∧
      Function.RightInverse (euE β c m t) (dSy β c m t) := by
    apply vSl (m := m) ?_ m le_rfl
    intro j hj
    have had : (j : ℝ) * c * t + c * t ∈ Icc (-1 : ℝ) 1 := by
      simpa only [Nat.cast_succ, add_mul, one_mul] using
        axB ht (Nat.succ_le_of_lt hj)
    simpa only [add_mul, one_mul] using
      lzA Y hY1 hKA hη hβ0 hβ (axB ht hj.le) had (cQ ht)
  have hstart (x : M) : (x, (0 : ℝ)) ∈ U :=
    hK ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩
  have heq {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) :
      dSy β c m t x = a73 α 0 t x := by
    simpa only [hmc, one_mul] using vSn X Y hX hT hT1 (by linarith) hη hYX
      (fun x => hα0 _ (hstart x)) (fun x => hα _ (hstart x)) hKA hβ0 hβ
      hc hmc hcη ht m le_rfl x
  have hrev {t : ℝ} (ht : t ∈ Ico 0 T) :
      euE β c m t = a73 α t (-t) := by
    have hcan := lzA X hX hK hε hα0 hα
      (a := 0) (d := t) ⟨by norm_num, by norm_num⟩
      (by simpa only [zero_add] using
        (show t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ht.1], ht.2.le.trans hT1⟩))
      ⟨by linarith [ht.1], ht.2.trans_le hTε⟩
    have hleft : Function.LeftInverse (euE β c m t) (a73 α 0 t) := by
      intro x
      rw [← heq ht x]
      exact (hfinv ht).1 x
    exact hleft.eq_rightInverse (by simpa only [zero_add] using hcan.2)
  refine ⟨(vSj vSq m le_rfl).congr ?_,
    (vSk euF m le_rfl).congr ?_⟩
  · intro q hq
    exact (heq hq.1 q.2).symm
  · intro q hq
    exact congrFun (hrev hq.1).symm q.2
theorem vRV [CompactSpace M]
    (X : (q : M × ℝ) → Qc I q.1) {S : ℝ} (hS : 0 < S)
    (hext : ∀ k : ℕ, ∃ Y : (q : M × ℝ) → Qc I q.1,
      Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) (k + 1 : ℕ)
        (fun q => (Bundle.TotalSpace.mk' E q.1 (Y q) : Qo I M)) ∧
      ∀ q : M × ℝ, q.2 ∈ Ico 0 S → Y q = X q) :
    ∃ T > 0, T ≤ S ∧ ∃ dQ : ℝ → Diffeomorph I I M M ∞,
      dQ 0 = Diffeomorph.refl I M ∞ ∧
      Qh (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => dQ q.1 q.2) (Ico 0 T ×ˢ univ) ∧
      ∀ t ∈ Ico 0 T, ∀ x : M,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => dQ s x) (Ico 0 T) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (dQ t x, t))) := by
  classical
  obtain ⟨Y, hY, hYX⟩ := hext 0
  have hY1 : Qg J (ModelWithCorners.prod I 𝓘(ℝ, E)) 1
      (fun q => (Bundle.TotalSpace.mk' E q.1 (Y q) : Qo I M)) := by
    simpa only [Nat.zero_add, Nat.cast_one] using hY
  obtain ⟨U, _, hK, ε, hε, α, hα0, hα, _⟩ :=
    o4S (k := 1) (by simp) Y hY1
  let T := min S (min 1 (ε / 2))
  have hT : 0 < T := lt_min hS (lt_min zero_lt_one (half_pos hε))
  have hTS : T ≤ S := min_le_left _ _
  have hT1 : T ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hTε : T ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Ico (0 : ℝ) T ⊆ Ico 0 S := Ico_subset_Ico_right hTS
  have hall (k : ℕ) :
      Qh (𝓘(ℝ, ℝ).prod I) I k
        (fun q : ℝ × M => a73 α 0 q.1 q.2) (Ico 0 T ×ˢ univ) ∧
      Qh (𝓘(ℝ, ℝ).prod I) I k
        (fun q : ℝ × M => a73 α q.1 (-q.1) q.2) (Ico 0 T ×ˢ univ) := by
    obtain ⟨Z, hZ, hZX⟩ := hext k
    have hZY : ∀ q : M × ℝ, q.2 ∈ Ico 0 T → Z q = Y q :=
      fun q hq => (hZX q (hsub hq)).trans (hYX q (hsub hq)).symm
    have h := vSp Y Z hY1
      (k := (k + 1 : ℕ)) (by simp) hZ hT hT1 hTε hZY hK hα0 hα
    exact ⟨h.1.of_le (by exact_mod_cast Nat.le_succ k),
      h.2.of_le (by exact_mod_cast Nat.le_succ k)⟩
  have hf : Qh (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => a73 α 0 q.1 q.2) (Ico 0 T ×ˢ univ) :=
    contMDiffOn_infty.mpr (fun k => (hall k).1)
  have hr : Qh (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => a73 α q.1 (-q.1) q.2) (Ico 0 T ×ˢ univ) :=
    contMDiffOn_infty.mpr (fun k => (hall k).2)
  have hinv {t : ℝ} (ht : t ∈ Ico 0 T) :
      Function.LeftInverse (a73 α t (-t)) (a73 α 0 t) ∧
      Function.RightInverse (a73 α t (-t)) (a73 α 0 t) := by
    simpa only [zero_add] using lzA Y hY1 hK hε hα0 hα
      (a := 0) (d := t) ⟨by norm_num, by norm_num⟩
      (by simpa only [zero_add] using
        (show t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [ht.1], ht.2.le.trans hT1⟩))
      ⟨by linarith [ht.1], ht.2.trans_le hTε⟩
  have nT {F : ℝ → M → M}
      (hF : Qh (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => F q.1 q.2) (Ico 0 T ×ˢ univ))
      {t : ℝ} (ht : t ∈ Ico 0 T) : Qg I I ∞ (F t) := by
    rw [← contMDiffOn_univ]
    exact hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun x _ => ⟨ht, mem_univ x⟩)
  let F (t : ℝ) (ht : t ∈ Ico 0 T) : Diffeomorph I I M M ∞ :=
    { toEquiv :=
        { toFun := a73 α 0 t
          invFun := a73 α t (-t)
          left_inv := (hinv ht).1
          right_inv := (hinv ht).2 }
      contMDiff_toFun := nT hf ht
      contMDiff_invFun := by
        change ContMDiff I I ∞ (a73 α t (-t))
        exact nT (F := fun s x => a73 α s (-s) x) hr ht }
  let dQ : ℝ → Diffeomorph I I M M ∞ := fun t =>
    if ht : t ∈ Ico 0 T then F t ht else Diffeomorph.refl I M ∞
  have aaV (t : ℝ) (ht : t ∈ Ico 0 T) (x : M) : dQ t x = a73 α 0 t x := by
    simp only [dQ, dif_pos ht]
    rfl
  have hstart (x : M) : (x, (0 : ℝ)) ∈ U :=
    hK ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨T, hT, hTS, dQ, ?_, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro x
    rw [aaV 0 ⟨le_rfl, hT⟩ x]
    exact congrArg Prod.fst (hα0 _ (hstart x))
  · exact hf.congr (fun q hq => aaV q.1 hq.1 q.2)
  · intro t ht x
    have htε : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have jU : α ((x, 0), t) = (a73 α 0 t x, t) := by
      apply Prod.ext
      · rfl
      simpa only [zero_add] using gBd Y hε
        (hα0 _ (hstart x)) (hα _ (hstart x)) htε
    have hder := vSg Y (hα _ (hstart x)) htε
    rw [jU] at hder
    have aaL : Y (a73 α 0 t x, t) = X (a73 α 0 t x, t) :=
      hYX _ (hsub ht)
    rw [aaL, ← aaV t ht x] at hder
    exact hder.hasMFDerivWithinAt.congr_mono
      (fun s hs => aaV s hs x) (aaV t ht x) (Subset.refl _)
end PoincareMT.o4J
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem qcE {U : Set ℝ} {a b : ℝ} (hab : a < b)
    (α : ℝ → M) (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (x : Fin m → M) (l r : Fin m → ℝ),
      0 < m ∧ Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      ∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ l i ≤ t i.castSucc ∧
        t i.succ ≤ r i ∧
          MapsTo α (Icc (l i) (r i)) (chartAt (Qa ℝ (Fin n)) (x i)).source ∧
            ∀ s ∈ Icc (t i.castSucc) (t i.succ),
              Icc (l i) (r i) ∈ 𝓝[Icc a b] s := by
  let V : M → Set ℝ := fun x ↦ U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hV : ∀ x, IsOpen (V x) := fun x ↦
    hα.continuousOn.isOpen_inter_preimage hU (chartAt (Qa ℝ (Fin n)) x).open_source
  have hcover : Icc a b ⊆ ⋃ x, V x := by
    intro s hs
    exact mem_iUnion.mpr ⟨α s, hCU hs, mem_chart_source (Qa ℝ (Fin n)) (α s)⟩
  obtain ⟨m, t, x, l, r, hm, ht, hta, htb, hp⟩ :=
    ii2 V hV hab hcover
  refine ⟨m, t, x, l, r, hm, ht, hta, htb, ?_⟩
  intro i
  obtain ⟨hal, hlr, hrb, hlt, htr, hsub, iJ⟩ := hp i
  exact ⟨hal, hlr, hrb, hlt, htr, fun s hs ↦ (hsub hs).2, iJ⟩
theorem yY0 {J U : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (α : ℝ → M) (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (z₀ : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    ∃ z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n),
      bQn F T α (Icc a b) a b z ∧ z a = z₀ := by
  obtain ⟨m, t, x, l, r, hm, ht, hta, htb, hp⟩ :=
    qcE hab α hU hCU hα
  apply lwa (bQn F T α (Icc a b))
    (qcF F T α hU hCU hα) hab hm t l r ht hta htb
      (fun i ↦ ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1, (hp i).2.2.2.1,
        (hp i).2.2.2.2.1, (hp i).2.2.2.2.2.2⟩) ?_ ?_ z₀
  · intro i s hs z
    obtain ⟨hal, hlr, hrb, hlt, htr, hsrc, iJ⟩ := hp i
    exact yY7 F jo T hab hlr (Icc_subset_Icc hal hrb) htime
      (x i) α hU ((Icc_subset_Icc hal hrb).trans hCU) hα hsrc hs z
  · intro i c d hlc hcd hdr f g hf hg s hs oC
    obtain ⟨hal, hlr, hrb, hlt, htr, hsrc, iJ⟩ := hp i
    exact qcD jo hf hg hab htime (x i) hU
      (hf.adn.trans hCU) hα
      (hsrc.mono (Icc_subset_Icc hlc hdr) Subset.rfl) hs oC
theorem yY5 {J U : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T a b : ℝ} {α : ℝ → M}
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    {f g : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hf : bQn F T α (Icc a b) a b f)
    (hg : bQn F T α (Icc a b) a b g) (oC : f a = g a) :
    EqOn f g (Icc a b) := by
  obtain ⟨m, t, x, l, r, hm, ht, hta, htb, hp⟩ :=
    qcE hf.ordered α hU hCU hα
  apply lwb (bQn F T α (Icc a b))
    (qcF F T α hU hCU hα) hm t l r ht hta htb
      (fun i ↦ ⟨(hp i).1, (hp i).2.1, (hp i).2.2.1,
        (hp i).2.2.2.1, (hp i).2.2.2.2.1⟩) ?_ hf hg oC
  intro i f' g' hf' hg' s hs cRi
  obtain ⟨hal, hlr, hrb, hlt, htr, hsrc, iJ⟩ := hp i
  exact qcD jo hf' hg' hf.ordered htime (x i) hU
    (hf'.adn.trans hCU) hα hsrc hs cRi
end PoincareMT.acL
end
end
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem o9D
    {D : aO g} {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (a : M)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (v w : EuclideanSpace ℝ (Fin n)) :
    let c := extChartAt (𝓡 n) a
    let B := g.c7 c.symm
    let G := mpullback (𝓡 n) (𝓡 n) c.symm (D.gradient f)
    fderiv ℝ B x (G x) v w + B x (fderiv ℝ G x v) w +
        B x v (fderiv ℝ G x w) =
      2 * D.k8 f (c.symm x)
        (mfderiv (𝓡 n) (𝓡 n) c.symm x v)
        (mfderiv (𝓡 n) (𝓡 n) c.symm x w) := by
  let c := extChartAt (𝓡 n) a
  let B := g.c7 c.symm
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    mpullback (𝓡 n) (𝓡 n) c.symm (D.gradient f)
  have hc (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ c.target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, V, hVo, hxV, _, hE⟩ :=
    aIZ (isOpen_extChartAt_target a) hx B
      (g.apf a) (fun y _ b d => g.symm _ _ _)
      (fun y hy b hb => by
        apply g.pos (c.symm y)
        intro hzero
        apply hb
        apply (hi y hy).injective
        rw [map_zero]
        exact hzero)
  have heq : gE.jd =ᶠ[𝓝 x] B := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' hx) hi
  have d7 : ∀ᶠ y in 𝓝 x, ∀ b d : EuclideanSpace ℝ (Fin n),
      gE.inner y b d = g.inner (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y b)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y d) := by
    filter_upwards [heq] with y hy b d
    exact congrArg (fun A => A b d) hy
  have hGd : DifferentiableAt ℝ G x :=
    (g98 hf a hx).differentiableAt (by simp)
  have hconn (b : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ G x b + ajp B x b (G x) =
        (mfderiv (𝓡 n) (𝓡 n) c.symm x).inverse
          (D.connection (D.gradient f) (c.symm x)
            (mfderiv (𝓡 n) (𝓡 n) c.symm x b)) := by
    have h := DE.bZP D (hc x hx) hinv d7
      ((D.aH7 (hf (c.symm x))).mdifferentiableAt (by simp)) b
    change DE.connection G x b = _ at h
    rw [DE.buP hGd] at h
    unfold aO.aeZ at h
    rw [DE.bbL] at h
    change fderiv ℝ G x b + ajp gE.jd x b (G x) = _ at h
    simpa only [ajp, heq.self_of_nhds, heq.fderiv_eq] using h
  have hBd : DifferentiableAt ℝ B x :=
    ((g.apf a).contDiffAt
      (extChartAt_target_mem_nhds' hx)).differentiableAt (by simp)
  have a8J : ∀ᶠ y in 𝓝 x, ∀ v w, B y v w = B y w v :=
    Filter.Eventually.of_forall (fun y v w => g.symm _ _ _)
  have hsymm (u v : EuclideanSpace ℝ (Fin n)) :
      ajp B x u v = ajp B x v u :=
    abq.cqW hBd a8J u v
  have hpair (b d : EuclideanSpace ℝ (Fin n)) :
      B x (fderiv ℝ G x b + ajp B x b (G x)) d =
        D.k8 f (c.symm x)
          (mfderiv (𝓡 n) (𝓡 n) c.symm x b)
          (mfderiv (𝓡 n) (𝓡 n) c.symm x d) := by
    rw [hconn, D.aHf (hf (c.symm x))]
    change g.inner (c.symm x)
      (mfderiv (𝓡 n) (𝓡 n) c.symm x ((mfderiv (𝓡 n) (𝓡 n) c.symm x).inverse _)) _ = _
    rw [(hi x hx).self_apply_inverse]
    rfl
  dsimp only
  change fderiv ℝ B x (G x) v w + B x (fderiv ℝ G x v) w +
    B x v (fderiv ℝ G x w) = _
  rw [abq.djO hBd
    (g.aDh a hx) a8J, hsymm (G x) v, hsymm (G x) w]
  have hv := hpair v w
  have hw := hpair w v
  rw [D.dL0 hf (c.symm x)
    (mfderiv (𝓡 n) (𝓡 n) c.symm x w)] at hw
  simp only [map_add, add_apply] at hv hw
  rw [a8J.self_of_nhds (ajp B x w (G x)),
    a8J.self_of_nhds (fderiv ℝ G x w)] at hw
  linarith
private theorem fET
    (g : RiemannianMetric n M) (a : M) {y : M}
    (hy : y ∈ (extChartAt (𝓡 n) a).source) (v w : Qc (𝓡 n) y) :
    g.c7 (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y w) = g.inner y v w := by
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hy
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have dkx := congrArg (fun L => L v) hid
  have dky := congrArg (fun L => L w) hid
  simp only [ContinuousLinearMap.comp_apply] at dkx dky
  change g.inner ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y v))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y w)) = _
  rw [dkx, dky]
  exact congrArg (fun z => g.inner z v w) ((extChartAt (𝓡 n) a).left_inv hy)
private theorem eI0
    {F : M → M} {x : M} (hF : ContMDiffAt (𝓡 n) (𝓡 n) ∞ F x)
    (a : M) (ha : F x ∈ (extChartAt (𝓡 n) a).source)
    (v w : TangentSpace (𝓡 n) x) :
    let c := extChartAt (𝓡 n) a
    let d := extChartAt (𝓡 n) x
    g.c7 c.symm (c (F x))
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) v)
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) w) =
        g.inner (F x) (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) := by
  let c := extChartAt (𝓡 n) a
  let d := extChartAt (𝓡 n) x
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) c (F x) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) d.symm (d x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
        (extChartAt_target_mem_nhds x)).mdifferentiableAt (by simp)
  have d31 : mfderiv (𝓡 n) (𝓡 n) d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hFd : MDifferentiableAt (𝓡 n) (𝓡 n) F (d.symm (d x)) := by
    simpa only [d, extChartAt_to_inv] using hF.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 n) (𝓡 n) c (F (d.symm (d x))) := by
    simpa only [d, extChartAt_to_inv] using hc
  have hderiv := mfderiv_comp (d x) hcd (hFd.comp (d x) hd)
  rw [mfderiv_comp (d x) hFd hd, d31, ContinuousLinearMap.comp_id] at hderiv
  rw [mfderiv_eq_fderiv] at hderiv
  change fderiv ℝ (c ∘ F ∘ d.symm) (d x) =
    (mfderiv (𝓡 n) (𝓡 n) c (F (d.symm (d x)))).comp
      (mfderiv (𝓡 n) (𝓡 n) F (d.symm (d x))) at hderiv
  rw [show d.symm (d x) = x from extChartAt_to_inv x] at hderiv
  dsimp only
  rw [hderiv]
  exact fET g a ha _ _
theorem zc3
    {D : aO g} {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hs : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => Φ z.1 z.2))
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f))
    (x : M) (v w : Qc (𝓡 n) x) (t : ℝ) :
    Qn (fun s => g.inner (Φ s x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ s) x w))
      (2 * D.k8 f (Φ t x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w)) t := by
  let c := extChartAt (𝓡 n) (Φ t x)
  let d := extChartAt (𝓡 n) x
  let q : ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun z => c (Φ z.1 (d.symm z.2))
  let G : Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    mpullback (𝓡 n) (𝓡 n) c.symm (D.gradient f)
  let B := g.c7 c.symm
  have hdx : d.symm (d x) = x := extChartAt_to_inv x
  have hqt : q (t, d x) = c (Φ t x) := by simp only [q, hdx]
  have hct : q (t, d x) ∈ c.target := by rw [hqt]; exact mem_extChartAt_target _
  have hd : Ql (𝓡 n) (𝓡 n) ∞ d.symm (d x) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)
  have acg : Ql 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => Φ z.1 (d.symm z.2)) (t, d x) := by
    have hp : Ql 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun z : ℝ × Qa ℝ (Fin n) => (z.1, d.symm z.2)) (t, d x) :=
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk
        (hd.comp (t, d x) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
    exact (hs _).comp (t, d x) hp
  have hc : Ql (𝓡 n) (𝓡 n) ∞ c (Φ t (d.symm (d x))) := by
    rw [hdx]
    exact contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : Qw ℝ ∞ q (t, d x) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp (t, d x) acg)
  have hG : Qp ℝ G (q (t, d x)) :=
    (g98 hf (Φ t x) hct).differentiableAt (by simp)
  have hB : Qp ℝ B (q (t, d x)) :=
    ((g.apf (Φ t x)).contDiffAt
      (extChartAt_target_mem_nhds' hct)).differentiableAt (by simp)
  have hF (s : ℝ) : Qg (𝓡 n) (𝓡 n) ∞ (Φ s) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hout : ∀ᶠ y in 𝓝 (d x), Φ t (d.symm y) ∈ c.source :=
    ((hF t _).comp (d x) hd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (Φ t x)).mem_nhds
        (by simpa only [Function.comp_apply, hdx] using mem_extChartAt_source (I := 𝓡 n) (Φ t x)))
  have htime : ∀ᶠ y in 𝓝 (d x),
      Qn (fun s => q (s, y)) (G (q (t, y))) t := by
    filter_upwards [hout] with y hy
    have hh := kNN (hΦ (d.symm y)) (Φ t x) t
      (by simpa only [c, extChartAt_source] using hy)
    have oR := kNO (D := D) (f := f)
      (Φ t x) (c.map_source hy)
    change G (c (Φ t (d.symm y))) =
      mfderiv (𝓡 n) (𝓡 n) c (c.symm (c (Φ t (d.symm y))))
        (D.gradient f (c.symm (c (Φ t (d.symm y))))) at oR
    rw [c.left_inv hy] at oR
    change HasDerivAt (fun s => c (Φ s (d.symm y))) (G (c (Φ t (d.symm y)))) t
    rw [oR]
    exact hh
  have hqx : Qp ℝ (fun y => q (t, y)) (d x) :=
    (hq.differentiableAt (by simp)).comp (d x)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hcomp := (hG.hasFDerivAt.comp (d x) hqx.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hcomp
  have hv := abq.fEV hq htime v
  have hw := abq.fEV hq htime w
  rw [hcomp] at hv hw
  have hBq : Qn (fun s => B (q (s, d x)))
      (fderiv ℝ B (q (t, d x)) (G (q (t, d x)))) t := by
    simpa only [Function.comp_def] using
      hB.hasFDerivAt.comp_hasDerivAt t htime.self_of_nhds
  have hm := (hBq.clm_apply hv).clm_apply hw
  have d7 := o9D (D := D) hf (Φ t x) hct
    (fderiv ℝ (fun y => q (t, y)) (d x) v)
    (fderiv ℝ (fun y => q (t, y)) (d x) w)
  have hpoint : c.symm (q (t, d x)) = Φ t x := by rw [hqt]; exact extChartAt_to_inv _
  have hderiv : (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x))).comp
      (fderiv ℝ (fun y => q (t, y)) (d x)) = mfderiv (𝓡 n) (𝓡 n) (Φ t) x := by
    have hcancel : c.symm ∘ (fun y => q (t, y)) =ᶠ[𝓝 (d x)] Φ t ∘ d.symm := by
      filter_upwards [hout] with y hy
      exact c.left_inv hy
    have hcs := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n)
      (n := ∞) (Φ t x) hct).contMDiffAt (extChartAt_target_mem_nhds' hct)
    have heq := hcancel.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
    rw [mfderiv_comp (d x) (hcs.mdifferentiableAt (by simp))
      hqx.mdifferentiableAt, mfderiv_eq_fderiv] at heq
    rw [mfderiv_comp (d x) ((hF t).mdifferentiable (by simp) _)
      (hd.mdifferentiableAt (by simp))] at heq
    have hdi : mfderiv (𝓡 n) (𝓡 n) d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
    rw [hdi, ContinuousLinearMap.comp_id] at heq
    change (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x)) :
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)).comp
        (fderiv ℝ (fun y => q (t, y)) (d x)) =
      (mfderiv (𝓡 n) (𝓡 n) (Φ t) (d.symm (d x)) :
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) at heq
    rw [hdx] at heq
    exact heq
  have gCp := congrArg (fun L => L v) hderiv
  have faV := congrArg (fun L => L w) hderiv
  simp only [ContinuousLinearMap.comp_apply] at gCp faV
  let H : M → Qa ℝ (Fin n) → Qa ℝ (Fin n) → ℝ := D.k8 f
  change fderiv ℝ B (q (t, d x)) (G (q (t, d x)))
      (fderiv ℝ (fun y => q (t, y)) (d x) v)
      (fderiv ℝ (fun y => q (t, y)) (d x) w) +
    B (q (t, d x)) (fderiv ℝ G (q (t, d x))
      (fderiv ℝ (fun y => q (t, y)) (d x) v))
      (fderiv ℝ (fun y => q (t, y)) (d x) w) +
    B (q (t, d x)) (fderiv ℝ (fun y => q (t, y)) (d x) v)
      (fderiv ℝ G (q (t, d x)) (fderiv ℝ (fun y => q (t, y)) (d x) w)) =
    2 * H (c.symm (q (t, d x)))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x))
        (fderiv ℝ (fun y => q (t, y)) (d x) v))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x))
        (fderiv ℝ (fun y => q (t, y)) (d x) w)) at d7
  erw [hpoint, gCp, faV] at d7
  have hm' : Qn (fun s => B (q (s, d x))
      (fderiv ℝ (fun y => q (s, y)) (d x) v)
      (fderiv ℝ (fun y => q (s, y)) (d x) w))
      (2 * D.k8 f (Φ t x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w)) t := by
    apply hm.congr_deriv
    simp only [ContinuousLinearMap.comp_apply, add_apply]
    exact d7
  apply hm'.congr_of_eventuallyEq
  have ht : Qz (fun s => Φ s x) t :=
    (hs.comp (contMDiff_id.prodMk contMDiff_const)).continuous.continuousAt
  filter_upwards [ht.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 n) (Φ t x)).mem_nhds
      (mem_extChartAt_source _))] with s hsx
  simpa +instances only [q, B, c, d, Function.comp_def, extChartAt_to_inv] using
    (eI0 (g := g) (hF s x) (Φ t x) hsx v w).symm
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
open bY.Splitting
variable {M : Type} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {N : Type u} [Qb N]
  [Qd (Qa ℝ (Fin 3)) N] [Qe (𝓡 3) ∞ N]
  [Qf N] [Qi N] [T2Space N] [T3Space N]
  [SecondCountableTopology N] [Qm N]
  {S : akq 3 M} {T : akq 3 N}
  (G : apL S) (H : apL T)
  (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
  (d7 : ∀ t, t < 0 → ∀ (x : M) (v w : Qc (𝓡 3) x),
    (G.flow.metric t).inner x v w = (H.flow.metric t).inner (e x)
      (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
def dFU.toSmallCarrier (C : dFU H) :
    dFU G := by
  letI := C.aFT
  letI := C.a0Z
  letI := C.a4F
  letI := C.aUV
  letI := C.aZ7
  let D := C.tobMS.eyA
  let f := D.trans (C.cTS.symm.trans e.symm)
  let s := Diffeomorph.refl (𝓡 2) aZ ∞
  apply qhS G s
    (brv.metric s) (brv.connection s)
    (fun t _ => brv.round s t) (brv.inner s) f
  intro t ht z v w
  rw [d7 t ht, C.jZF t ht]
  have heq : C.cTS ∘ (e ∘ f) = D := by
    funext z
    change C.cTS (e (e.symm (C.cTS.symm (D z)))) = D z
    rw [e.apply_symm_apply, C.cTS.apply_symm_apply]
  have hd (a : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      mfderiv (𝓡 3) (𝓡 3) C.cTS (e (f z))
        (mfderiv (𝓡 3) (𝓡 3) e (f z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z a)) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) D z a := by
    have h := mfderiv_comp z
      (C.cTS.contMDiff.mdifferentiable (by simp) _)
      ((e.contMDiff.comp f.contMDiff).mdifferentiable (by simp) z)
    rw [mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _)
      (f.contMDiff.mdifferentiable (by simp) z), heq] at h
    exact congrArg (fun L => L a) h.symm
  rw [hd, hd]
  have hp : C.cTS (e (f z)) = D z := congrFun heq z
  rw [hp, C.tobMS.jZH t ht,
    brv.inner s t ht]
  rfl
def a3l.toSmallCarrier (C : a3l H) :
    a3l G := by
  letI := C.a4E
  letI := C.a61
  letI := C.a62
  letI := C.product.aFT
  letI := C.product.a0Z
  letI := C.product.a4F
  letI := C.product.aUV
  letI := C.product.aZ7
  letI := C.bAN
  letI := C.bF1
  letI := C.bTy
  letI : Qd (Qa ℝ (Fin 3)) (aZ × ℝ) :=
    RiemannianMetric.aAN (n := 2) (M := aZ)
  letI : Qe (𝓡 3) ∞ (aZ × ℝ) :=
    RiemannianMetric.aKB (n := 2) (M := aZ)
  let a := RiemannianMetric.bN9 (n := 2) (M := aZ)
  let D := C.product.eyA
  let b := a.symm.trans D
  let τ : (C.product.surface × ℝ) ≃ₘ⟮𝓡 3, 𝓡 3⟯ (C.product.surface × ℝ) :=
    { toFun := C.involution
      invFun := C.involution
      left_inv := C.fqg
      right_inv := C.fqg
      contMDiff_toFun := C.cmR
      contMDiff_invFun := C.cmR }
  let a0O := b.trans (τ.trans b.symm)
  have av3 (z : aZ × ℝ) : a0O z = b.symm (C.involution (b z)) := rfl
  have mmv : Function.Involutive a0O := by
    intro z
    rw [av3, av3, b.apply_symm_apply, C.fqg, b.symm_apply_apply]
  have mmw (z : aZ × ℝ) : a0O z ≠ z := by
    intro hz
    have h := congrArg b hz
    rw [av3, b.apply_symm_apply] at h
    exact C.fSp (b z) h
  let eq := Classical.choose C.f0z
  have eaj := Classical.choose_spec C.f0z
  let projection : aZ × ℝ → M :=
    e.symm ∘ eq.symm ∘ C.quotient_map ∘ b
  have hp : Qg (𝓡 3) (𝓡 3) ∞ projection :=
    e.symm.contMDiff.comp (eq.symm.contMDiff.comp
      (C.do7.comp b.contMDiff))
  have hsurj : Function.Surjective projection :=
    e.symm.surjective.comp (eq.symm.surjective.comp
      (C.eR3.comp b.surjective))
  have aiS (z w : aZ × ℝ) :
      projection z = projection w ↔ w = z ∨ w = a0O z := by
    have hew : projection z = projection w ↔ C.quotient_map (b z) = C.quotient_map (b w) :=
      ⟨fun h => eq.symm.injective (e.symm.injective h),
        fun h => congrArg (fun q => e.symm (eq.symm q)) h⟩
    rw [hew, C.iB5]
    constructor
    · rintro (he | he)
      · exact Or.inl (b.injective he)
      · right
        apply b.injective
        change b w = b (a0O z)
        rw [av3, b.apply_symm_apply]
        exact he
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by rw [av3, b.apply_symm_apply])
  let s := Diffeomorph.refl (𝓡 2) aZ ∞
  apply mmx G s
    (brv.metric s) (brv.connection s)
    (fun t _ => brv.round s t) (brv.inner s)
    a a0O mmv mmw projection hp hsurj aiS
  intro t ht z v w
  let f : aZ × ℝ → M := projection ∘ a
  have hf : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f := hp.comp a.contMDiff
  have heq : eq ∘ (e ∘ f) = C.quotient_map ∘ D := by
    funext z
    change eq (e (e.symm (eq.symm (C.quotient_map (D (a.symm (a z))))))) =
      C.quotient_map (D z)
    rw [a.symm_apply_apply, e.apply_symm_apply, eq.apply_symm_apply]
  rw [d7 t ht, eaj t ht]
  have hd (u : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      mfderiv (𝓡 3) (𝓡 3) eq (e (f z))
        (mfderiv (𝓡 3) (𝓡 3) e (f z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z u)) =
      mfderiv (𝓡 3) (𝓡 3) C.quotient_map (D z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) D z u) := by
    have h := mfderiv_comp z (eq.contMDiff.mdifferentiable (by simp) _)
      ((e.contMDiff.comp hf).mdifferentiable (by simp) z)
    rw [mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _)
      (hf.mdifferentiable (by simp) z), heq,
      mfderiv_comp z (C.do7.mdifferentiable (by simp) _)
        (D.contMDiff.mdifferentiable (by simp) z)] at h
    exact congrArg (fun L => L u) h.symm
  change (C.cgZ t).inner (eq (e (f z))) _ _ = _
  rw [hd, hd]
  have hz : eq (e (f z)) = C.quotient_map (D z) := congrFun heq z
  rw [hz, ← C.eWA t ht,
    C.product.jZH t ht]
  rfl
include e d7 in
theorem cig.toSmallCarrier (C : cig H) :
    cig G := by
  let : CompactSpace N := C.compact
  refine ⟨e.toHomeomorph.symm.compactSpace, ?_⟩
  intro t ht
  obtain ⟨k, hk, aeV⟩ := C.gKY t ht
  refine ⟨k, hk, ?_⟩
  intro x v w hv hw hvw
  have kq := (G.flow.connection t).bdj
    (H.flow.connection t) isOpen_univ e.contMDiff.contMDiffOn
    (fun x _ v w => d7 t ht x v w) (Set.mem_univ x) v w v w
  have hr := aeV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
    (mfderiv (𝓡 3) (𝓡 3) e x w)
    ((d7 t ht x v v).symm.trans hv) ((d7 t ht x w w).symm.trans hw)
    ((d7 t ht x v w).symm.trans hvw)
  simpa only [aO.oH, d7 t ht, kq] using hr
def ezd.toSmallCarrier (C : ezd T H) :
    ezd S G :=
  match C with
  | .edK B => .edK (B.toSmallCarrier G H e d7)
  | .cSl B => .cSl (B.toSmallCarrier G H e d7)
  | .edL B => .edL (B.toSmallCarrier G H e d7)
end PoincareMT
end
end
section
set_option maxSynthPendingDepth 8
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
private theorem zd6 {g : RiemannianMetric 3 M}
    (D : aO g) {f : M → ℝ} (a : M)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hf : Ql (𝓡 3) 𝓘(ℝ, ℝ) 2 f ((extChartAt (𝓡 3) a).symm x))
    (v w : Qa ℝ (Fin 3)) :
    D.k8 f ((extChartAt (𝓡 3) a).symm x)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) a).symm x v)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) a).symm x w) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 3) a).symm)) x v w -
        fderiv ℝ (f ∘ (extChartAt (𝓡 3) a).symm) x
          (abq.aaZ
            (g.c7 (extChartAt (𝓡 3) a).symm) x v w) := by
  let c := extChartAt (𝓡 3) a
  have hc (y : Qa ℝ (Fin 3)) (hy : y ∈ c.target) :
      Ql (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) a hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin 3)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, V, hVo, hxV, _, hE⟩ :=
    RiemannianMetric.aIZ (isOpen_extChartAt_target a) hx
      (g.c7 c.symm) (g.apf a)
      (fun y _ b d => g.symm _ _ _)
      (fun y hy b hb => by
        apply g.pos (c.symm y)
        intro hzero
        apply hb
        apply (hi y hy).injective
        rw [map_zero]
        exact hzero)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 c.symm := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact hE y hy
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible :=
    Filter.mem_of_superset (extChartAt_target_mem_nhds' hx) hi
  have d7 : ∀ᶠ y in 𝓝 x, ∀ b d : Qa ℝ (Fin 3),
      gE.inner y b d = g.inner (c.symm y)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y b) (mfderiv (𝓡 3) (𝓡 3) c.symm y d) := by
    filter_upwards [heq] with y hy b d
    exact congrArg (fun B => B b d) hy
  have hΓ : abq.aaZ gE.jd x =
      abq.aaZ (g.c7 c.symm) x := by
    simp only [abq.aaZ, heq.self_of_nhds, heq.fderiv_eq]
  rw [← DE.gMU D (hc x hx) hinv d7 hf,
    DE.j3B
      (contMDiffAt_iff_contDiffAt.mp (hf.comp x ((hc x hx).of_le (by norm_cast)))),
    DE.glv,
    ← abq.cem, hΓ]
private theorem j3H {g : RiemannianMetric 3 M}
    (D : aO g) {f : M → ℝ}
    (hf : Qg (𝓡 3) 𝓘(ℝ, ℝ) 2 f)
    {γ : ℝ → M} {I : Set ℝ} (hγ : g.og γ I)
    {t : ℝ} (ht : t ∈ I) :
    Qn (deriv (f ∘ γ))
      (D.k8 f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) t := by
  obtain ⟨p, q, w, hlocal⟩ := hγ t ht
  let c := extChartAt (𝓡 3) p
  let F := f ∘ c.symm
  have hF (x : Qa ℝ (Fin 3)) (hx : x ∈ c.target) :
      Qw ℝ 2 F x := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (hf (c.symm x)).comp x
      (((contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hx).contMDiffAt
        (extChartAt_target_mem_nhds' hx)).of_le (by norm_cast))
  have fO : ∀ᶠ u in 𝓝 t,
      Qn (f ∘ γ) (fderiv ℝ F (q u) (w u)) u := by
    filter_upwards [hlocal, hlocal.eventually_nhds] with u hu hue
    have hd := ((hF (q u) hu.2.1).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt u hu.2.2.1
    apply hd.congr_of_eventuallyEq
    filter_upwards [hue] with v hv
    exact congrArg f hv.1
  have hqt := hlocal.self_of_nhds
  have kJ := (((hF (q t) hqt.2.1).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hqt.2.2.1
  have aaL := kJ.clm_apply hqt.2.2.2
  have hH := zd6 D p hqt.2.1 (hf _) (w t) (w t)
  have hL5 : Qn (deriv (f ∘ γ))
      (D.k8 f (c.symm (q t))
        (mfderiv (𝓡 3) (𝓡 3) c.symm (q t) (w t))
        (mfderiv (𝓡 3) (𝓡 3) c.symm (q t) (w t))) t := by
    rw [hH]
    have hd : Qn (fun u => fderiv ℝ F (q u) (w u))
        (fderiv ℝ (fderiv ℝ F) (q t) (w t) (w t) -
          fderiv ℝ F (q t)
            (abq.aaZ
              (g.c7 c.symm) (q t) (w t) (w t))) t := by
      simpa +instances only [Function.comp_def, map_neg, ← sub_eq_add_neg,
        abq.cem] using aaL
    exact hd.congr_of_eventuallyEq (fO.mono fun _ hu => hu.deriv)
  have aak : γ =ᶠ[𝓝 t] fun u => c.symm (q u) := hlocal.mono fun _ hu => hu.1
  have hc := ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hqt.2.1).contMDiffAt
    (extChartAt_target_mem_nhds' hqt.2.1)).mdifferentiableAt (by simp)
  have hv := congrArg (fun A => A (1 : ℝ))
    (mfderiv_comp t hc hqt.2.2.1.differentiableAt.mdifferentiableAt)
  rw [mfderiv_eq_fderiv] at hv
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => c.symm (q u)) t 1 =
    mfderiv (𝓡 3) (𝓡 3) c.symm (q t) (deriv q t) at hv
  rw [hqt.2.2.1.deriv] at hv
  rw [aak.mfderiv_eq, aak.self_of_nhds, hv]
  exact hL5
variable [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
theorem zd0
    (S : akq 3 M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ → M) (I : Set ℝ) (L : ℝ),
      IsOpen I → Icc 0 L ⊆ I → S.metric.og γ I → 0 ≤ L →
      (∀ s ∈ Icc 0 L, S.metric.cV (γ s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s 1) = 1) →
      S.metric.edist (γ 0) (γ L) = ENNReal.ofReal L →
      deriv (S.potential ∘ γ) 0 + L / 2 - C ≤ deriv (S.potential ∘ γ) L := by
  obtain ⟨K, hK, hRm⟩ := S.a72
  let B : ℝ := 27 * K
  refine ⟨6 + 4 * B, by dsimp [B]; positivity, ?_⟩
  intro γ I L hI hsub ow hL oM hmin
  let v := fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s 1
  let q := deriv (S.potential ∘ γ)
  let r := fun s => S.connection.e4 (γ s) (v s) (v s)
  have hunit (s : ℝ) (hs : s ∈ Icc 0 L) : S.metric.inner (γ s) (v s) (v s) = 1 := by
    have hn : 0 ≤ S.metric.inner (γ s) (v s) (v s) := by
      let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
        ⟨S.metric.toRiemannianMetric⟩
      change 0 ≤ inner ℝ (v s) (v s)
      exact real_inner_self_nonneg
    have h := Real.sq_sqrt hn
    change (S.metric.cV (γ s) (v s)) ^ 2 = _ at h
    rw [oM s hs] at h
    norm_num at h ⊢
    exact h.symm
  have hd (s : ℝ) (hs : s ∈ Icc 0 L) : Qn q ((1 / 2 : ℝ) - r s) s := by
    have heq := S.bMT (γ s) (v s) (v s)
    rw [hunit s hs, mul_one] at heq
    convert j3H S.connection S.b2G ow
      (hsub hs) using 1
    dsimp only [r]
    linarith
  have hqc : Qj q (Icc 0 L) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hF (s : ℝ) (hs : s ∈ I) : Qw ℝ 2 (S.potential ∘ γ) s :=
    contMDiffAt_iff_contDiffAt.mp ((S.b2G _).comp s
      ((Conjugate.Realization.aVh ow hs).of_le (by norm_cast)))
  have hrc : Qj r (Icc 0 L) := by
    have hder : Qj (deriv q) (Icc 0 L) := by
      intro s hs
      have hdq : Qw ℝ 1 q s :=
        (hF s (hsub hs)).derivWithin (m := 1) (by norm_num)
      exact (hdq.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    apply ((continuousOn_const (c := (1 / 2 : ℝ))).sub hder).congr
    intro s hs
    change r s = (1 / 2 : ℝ) - deriv q s
    rw [(hd s hs).deriv]
    ring
  have hri : IntervalIntegrable r volume 0 L := hrc.intervalIntegrable_of_Icc hL
  have avp : (∫ s in (0 : ℝ)..L, (1 / 2 : ℝ) - r s) = q L - q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hqc
      (fun s hs => hd s (Ioo_subset_Icc_self hs))
      (intervalIntegrable_const.sub hri)
  have m5 (s : ℝ) (hs : s ∈ Icc 0 L) : r s ≤ B := by
    have h := S.connection.bxt (γ s) (v s)
    have hdim : Module.finrank ℝ (Qc (𝓡 3) (γ s)) = 3 := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim, Nat.cast_ofNat, hunit s hs, mul_one] at h
    dsimp only [r, B]
    nlinarith [le_abs_self (S.connection.e4 (γ s) (v s) (v s)),
      le_abs_self (S.connection.iQ (γ s)), hRm (γ s)]
  have hInt := S.connection.woj hI hsub ow hL oM hmin
    (show 0 ≤ B by dsimp [B]; positivity) (by norm_num : (0 : ℝ) < 1) m5
  rw [intervalIntegral.integral_sub intervalIntegrable_const hri,
    intervalIntegral.integral_const] at avp
  simp only [sub_zero, smul_eq_mul] at avp
  change q 0 + L / 2 - (6 + 4 * B) ≤ q L
  dsimp only [r, v] at avp
  norm_num at hInt
  linarith
end PoincareMT.akq
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY.Splitting
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [CompactSpace M] {g : RiemannianMetric 2 M}
theorem ziD
    (D : aO g) {φ : M → ℝ} {lambda : ℝ}
    (hφ : Qg (𝓡 2) 𝓘(ℝ, ℝ) 2 φ)
    (adR : ∀ x, ∀ u v : Qc (𝓡 2) x,
      D.e4 x u v + D.k8 φ x u v = lambda * g.inner x u v)
    (aeV : aC7 g D)
    (x : M) (u v : Qc (𝓡 2) x)
    (acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0) :
    D.oH x u v = lambda := by
  rw [D.e8Q x u v acN,
    D.j38 hφ adR aeV]
  ring
end PoincareMT.bY.Splitting
end
section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
variable {M : Type*} [Qb M] [Qf M] [Qi M]
  [T3Space M] [Qv M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
omit [Qv M] in
theorem zkQ (D : aO g)
    (i : a5g D univ) :
    ∃ U : M → ℝ,
      Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ U ∧
      U =ᵐ[g.e6] (aWc D univ (by norm_num) isOpen_univ
        (by simpa using isCompact_univ) i : M → ℝ) ∧
      ∀ x, -D.laplacian U x = eigenvalue D univ i * U x := by
  obtain ⟨U, hU, bKY, hEq⟩ := nST D
    (by norm_num) isOpen_univ
    (eKl D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i) (eigenvalue D univ i)
    (n8X D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i)
  refine ⟨U, contMDiffOn_univ.mp hU, ?_, fun x => hEq x (mem_univ x)⟩
  have hdom := toDomainL2_ae
    (eKl D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i)
  rw [toDomainL2_energyEigenfunction] at hdom
  have hdom' : (aWc D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i : M → ℝ) =ᵐ[g.e6]
      (toL2 D univ (eKl D univ (by norm_num) isOpen_univ
        (by simpa using isCompact_univ) i) : M → ℝ) := by
    simpa only [Measure.restrict_univ] using hdom
  have g9b : U =ᵐ[g.e6]
      (toL2 D univ (eKl D univ (by norm_num) isOpen_univ
        (by simpa using isCompact_univ) i) : M → ℝ) := by
    simpa only [Measure.restrict_univ] using bKY
  filter_upwards [g9b, hdom'] with x hx hy
  exact hx.trans hy.symm
end PoincareMT.aO.Dirichlet
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [Qv M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem fql (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (p x : M) : D.aF x =
      D.aF p * Real.exp (f x - f p) := by
  obtain ⟨A, hA⟩ := D.qj4 hf adR
  calc
    D.aF x = (D.aF x * Real.exp (-f x)) * Real.exp (f x) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = (D.aF p * Real.exp (-f p)) * Real.exp (f x) := by rw [hA x, hA p]
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
theorem zlk (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p : M} (aqb : D.gradient f p = 0) (hR : D.aF p = 2 * lambda)
    (x : M) : f x = f p := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC⟩ := D.j4g hf adR
  have he := (hC x).trans (hC p).symm
  rw [aqb] at he
  simp only [map_zero, add_zero] at he
  rw [D.fql hf adR p x, hR] at he
  have hnorm : 0 ≤ g.inner x (D.gradient f x) (D.gradient f x) := by
    change 0 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
    exact real_inner_self_nonneg
  by_contra hne
  have hexp := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
  have hmul := mul_lt_mul_of_pos_left hexp (show 0 < 2 * lambda by positivity)
  nlinarith
theorem mnl (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p : M} (aqb : D.gradient f p = 0) (hR : D.aF p = 2 * lambda) :
    aC7 g D := by
  refine ⟨lambda, aaY, fun x u v hu hv huv => ?_⟩
  have hfx := D.zlk aaY hf adR aqb hR x
  have hRx := D.fql hf adR p x
  rw [hfx, sub_self, Real.exp_zero, mul_one, hR] at hRx
  rw [D.e8Q x u v (by simp [hu, hv, huv]), hRx]
  ring
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.bY.Splitting
open Poincare.bY.Splitting MaximumPrinciple
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def bcv (D : aO g) (x : M) :
    Submodule ℝ (Qc (𝓡 n) x) := (cgk D x).ker
def at3 (D : aO g) (x : M) : ℕ :=
  Module.finrank ℝ (bcv D x)
@[simp] theorem a9b (D : aO g) (x : M)
    (v : Qc (𝓡 n) x) :
    v ∈ bcv D x ↔ ∀ w : Qc (𝓡 n) x, D.e4 x v w = 0 := by
  change cgk D x v = 0 ↔ _
  constructor
  · intro h w
    simpa only [bS8, LinearMap.zero_apply] using congrArg (fun A => A w) h
  · intro h
    ext w
    simpa only [bS8, LinearMap.zero_apply] using h w
theorem vMz (D : aO g) (x : M) :
    (cRY D x).ker = bcv D x := by
  ext v
  rw [a9b]
  change cRY D x v = 0 ↔ _
  constructor
  · intro hv w
    rw [← eRa, hv, map_zero, zero_apply]
  · intro hv
    apply (g.akx x).injective
    ext w
    rw [map_zero, zero_apply, eRa]
    exact hv w
theorem lyo (D : aO g) (x : M) : at3 D x ≤ n := by
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := finrank_euclideanSpace_fin
  exact (Submodule.finrank_le (bcv D x)).trans_eq hdim
theorem jGJ (D : aO g)
    (hD : D.adt) (x : M)
    (m5 : ∀ v : Qc (𝓡 n) x, 0 ≤ D.e4 x v v)
    {k : ℕ} (hk : k ≤ n) : cBe D k x = 0 ↔ k ≤ at3 D x := by
  rw [vLl D hD x hk m5]
  rw [vMz]
  rfl
variable [T2Space M]
theorem vMf
    {U : Set M} (hU : IsOpen U) (hconn : IsConnected U)
    {g : ℝ → RiemannianMetric n M} (D : ∀ t, aO (g t))
    {a b : ℝ} (hg : RiemannianMetric.ahF g (Icc a b))
    (hD : ∀ t ∈ Icc a b, (D t).adt)
    (m5 : ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ v : Qc (𝓡 n) x,
      0 ≤ (D t).e4 x v v)
    (hv : ∀ k ≤ n, Qj
      (fun z : M × ℝ => cBe (D z.2) k z.1) (U ×ˢ Icc a b))
    (hvs : ∀ k ≤ n, dCJ D U (Ioo a b)
      (fun x t => cBe (D t) k x))
    {t : ℝ} (ht : t ∈ Ioc a b) {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
    at3 (D t) p = at3 (D t) q := by
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
  have ap3 (k : ℕ) (hk : k ≤ n) :
      k ≤ at3 (D t) p ↔ k ≤ at3 (D t) q := by
    rw [← jGJ (D t) (hD t ht') p (m5 t ht' p hp) hk,
      ← jGJ (D t) (hD t ht') q (m5 t ht' q hq) hk]
    exact vMy hU hconn D hg (hv k hk) (hvs k hk)
      (fun x hx s hs => o2H (D s) (hD s hs) x hk (m5 s hs x hx))
      ht hp hq
  exact le_antisymm
    ((ap3 _ (lyo (D t) p)).mp le_rfl)
    ((ap3 _ (lyo (D t) q)).mpr le_rfl)
theorem vMg
    {U : Set M} (hU : IsOpen U) (hconn : IsConnected U)
    {g : ℝ → RiemannianMetric n M} (D : ∀ t, aO (g t))
    {a b : ℝ} (hg : RiemannianMetric.ahF g (Icc a b))
    (hD : ∀ t ∈ Icc a b, (D t).adt)
    (m5 : ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ v : Qc (𝓡 n) x,
      0 ≤ (D t).e4 x v v)
    (hv : ∀ k ≤ n, Qj
      (fun z : M × ℝ => cBe (D z.2) k z.1) (U ×ˢ Icc a b))
    (hvs : ∀ k ≤ n, dCJ D U (Ioo a b)
      (fun x t => cBe (D t) k x))
    {p : M} (hp : p ∈ U) : AntitoneOn (fun t => at3 (D t) p) (Icc a b) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with heq | hlt
  · subst t
    exact le_rfl
  let k := at3 (D t) p
  have hk : k ≤ n := lyo (D t) p
  have hzero : cBe (D t) k p = 0 :=
    (jGJ (D t) (hD t ht) p (m5 t ht p hp) hk).mpr le_rfl
  apply (jGJ (D s) (hD s hs) p (m5 s hs p hp) hk).mp
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  exact lyn hU hconn D hlt (hg.mono (prod_mono_left hsub))
    ((hv k hk).mono (prod_mono_right hsub))
    (fun x hx r hr => hvs k hk x hx r ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩)
    (fun x hx r hr => o2H (D r) (hD r (hsub hr)) x hk
      (m5 r (hsub hr) x hx))
    hp hzero ⟨le_rfl, hlt.le⟩ hp
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem uZM
    (c0F : eOr.{u})
    (P02 : bLV.{u})
    (G53 : esr.{u})
    {g₀ : k5} (D : ayb.{u} g₀)
    (L : bIG D.flow)
    (P : dBn D.flow L)
    (K : aO9 D)
    (C : aRf D K) :
    Nonempty (∀ (T : ℝ) (hT : T ∈ D.flow.vO)
      (x : (D.flow.slice T).carrier),
      aUv D P.witness
        (P.aNP.cAs T hT x) K C) := by
  exact ⟨fun T hT x =>
    Classical.choice (c0F.pUk P02 G53 D L P K C T hT x)⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.je
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T3Space M]
theorem xyw {g : RiemannianMetric 3 M} (N : nJ g) :
    ∃ Lambda : ℝ, 1 < Lambda ∧ ∃ nu : ℝ, 0 < nu ∧
      ∀ s : ℝ, |s - aem g N.connection N.carrier| ≤ nu →
        0 < s ∧
        ENNReal.ofReal Lambda * aog g N.carrier <
          ENNReal.ofReal (N.aan * s ^ (-1 / 2 : ℝ)) ∧
        ENNReal.ofReal Lambda ^ 3 * m7 g N.carrier <
          ENNReal.ofReal N.aan * ENNReal.ofReal (s ^ (-3 / 2 : ℝ)) := by
  let S := aem g N.connection N.carrier
  let D := aog g N.carrier
  let V := m7 g N.carrier
  have hne : N.carrier.Nonempty := ⟨N.j9.center, N.aoh
    (N.j9.abQ N.j9.aay)⟩
  have hS : 0 < S := N.lOb subset_rfl hne
  have hD : D < ENNReal.ofReal (N.aan * S ^ (-1 / 2 : ℝ)) :=
    N.aPT
  have hV : V < ENNReal.ofReal (N.aan * S ^ (-3 / 2 : ℝ)) := by
    simpa only [ENNReal.ofReal_mul N.axN.le] using N.aUB
  have ivK : D ≠ ⊤ := ne_of_lt (hD.trans_le le_top)
  have ecn : V ≠ ⊤ := ne_of_lt (hV.trans_le le_top)
  have xHN : D.toReal < N.aan * S ^ (-1 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofReal (mul_pos N.axN
      (Real.rpow_pos_of_pos hS _)).le] using
      (ENNReal.toReal_lt_toReal ivK ENNReal.ofReal_ne_top).mpr hD
  have lZ8 : V.toReal < N.aan * S ^ (-3 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofReal (mul_pos N.axN
      (Real.rpow_pos_of_pos hS _)).le] using
      (ENNReal.toReal_lt_toReal ecn ENNReal.ofReal_ne_top).mpr hV
  have ldu : Qz (fun z : ℝ × ℝ =>
      N.aan * z.2 ^ (-1 / 2 : ℝ)) (1, S) :=
    continuousAt_const.mul (continuous_snd.continuousAt.rpow_const (Or.inl hS.ne'))
  have xHO : Qz (fun z : ℝ × ℝ =>
      N.aan * z.2 ^ (-3 / 2 : ℝ)) (1, S) :=
    continuousAt_const.mul (continuous_snd.continuousAt.rpow_const (Or.inl hS.ne'))
  have fI7 : ∀ᶠ z : ℝ × ℝ in 𝓝 (1, S),
      z.1 * D.toReal < N.aan * z.2 ^ (-1 / 2 : ℝ) :=
    (continuous_fst.continuousAt.mul continuousAt_const).eventually_lt ldu
      (by simpa only [Pi.mul_apply, Prod.fst, one_mul] using xHN)
  have xHP : ∀ᶠ z : ℝ × ℝ in 𝓝 (1, S),
      z.1 ^ 3 * V.toReal < N.aan * z.2 ^ (-3 / 2 : ℝ) :=
    ((continuous_fst.pow 3).continuousAt.mul continuousAt_const).eventually_lt xHO
      (by simpa only [Pi.mul_apply, Pi.pow_apply, Prod.fst, one_pow, one_mul] using lZ8)
  have dCw : ∀ᶠ z : ℝ × ℝ in 𝓝 (1, S), 0 < z.2 :=
    continuous_snd.continuousAt.eventually (Ioi_mem_nhds hS)
  obtain ⟨radius, aao, hball⟩ := Metric.mem_nhds_iff.mp
    (dCw.and (fI7.and xHP))
  let nu := radius / 2
  have hnu : 0 < nu := half_pos aao
  have xHQ : nu < radius := by dsimp [nu]; linarith
  have aA9 : 0 < 1 + nu := by linarith
  refine ⟨1 + nu, by linarith, nu, hnu, ?_⟩
  intro s lZ
  have azo : dist (1 + nu, s) (1, S) ≤ nu := by
    rw [Prod.dist_eq]
    apply max_le
    · simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_pos hnu] using le_refl nu
    · exact lZ
  obtain ⟨hs, hd, hv⟩ := hball (azo.trans_lt xHQ)
  refine ⟨hs, ?_, ?_⟩
  · have h := (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos N.axN (Real.rpow_pos_of_pos hs _))).mpr hd
    rw [ENNReal.ofReal_mul aA9.le, ENNReal.ofReal_toReal ivK] at h
    exact h
  · have h := (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos N.axN (Real.rpow_pos_of_pos hs _))).mpr hv
    rw [ENNReal.ofReal_mul (pow_nonneg aA9.le 3), ENNReal.ofReal_pow aA9.le,
      ENNReal.ofReal_toReal ecn, ENNReal.ofReal_mul N.axN.le] at h
    exact h
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
noncomputable def cCq (lambda c : ℝ) {r : ℕ}
    (T : n6 → (Fin r → Fin 3) → ℝ) :
    n6 → (Fin r → Fin 3) → ℝ :=
  fun p a => (∏ i, aNf lambda (a i)) * T (aCj lambda c p) a
theorem pHE
    (lambda c u : ℝ) (q : aZ) {r : ℕ}
    (T : n6 → (Fin r → Fin 3) → ℝ)
    (p : n6)
    (hT : ∀ a, Qp ℝ (fun y => T y a) (aCj lambda c p))
    (a : Fin (r + 1) → Fin 3) :
    awk u (chartAt E₂ q) (cCq lambda c T) p a =
      cCq lambda c
        (awk u (chartAt E₂ q) T) p a := by
  let tail : Fin r → Fin 3 := fun i => a i.succ
  have hd : fderiv ℝ (fun y => cCq lambda c T y tail) p
      (oK (a 0)) =
      (∏ i, aNf lambda (a i)) *
        fderiv ℝ (fun y => T y tail) (aCj lambda c p)
          (oK (a 0)) := by
    have h := ((hT tail).hasFDerivAt.comp p
      (xvN lambda c p)).const_mul
        (∏ i, aNf lambda (tail i))
    simp only [Function.comp_def] at h
    change fderiv ℝ (fun y => (∏ i, aNf lambda (tail i)) *
        T (aCj lambda c y) tail) p _ = _
    rw [h.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      xvO, map_smul, smul_eq_mul]
    rw [Fin.prod_univ_succ]
    dsimp only [tail]
    ring
  have bHJ (i : Fin r) (j : Fin 3) :
      akc u (chartAt E₂ q) p j (a 0) (a i.succ) *
          cCq lambda c T p (Function.update tail i j) =
        (∏ k, aNf lambda (a k)) *
          (akc u (chartAt E₂ q) (aCj lambda c p)
            j (a 0) (a i.succ) *
              T (aCj lambda c p) (Function.update tail i j)) := by
    rw [xvP]
    by_cases hzero : akc u (chartAt E₂ q) p j (a 0) (a i.succ) = 0
    · rw [hzero]
      ring
    have hj : j ≠ 2 := fun h => hzero
      (jTG u q p j (a 0) (a i.succ) (Or.inl h))
    have h0 : a 0 ≠ 2 := fun h => hzero
      (jTG u q p j (a 0) (a i.succ) (Or.inr (Or.inl h)))
    have hi : a i.succ ≠ 2 := fun h => hzero
      (jTG u q p j (a 0) (a i.succ) (Or.inr (Or.inr h)))
    have hprod : (∏ k, aNf lambda (Function.update tail i j k)) =
        ∏ k, aNf lambda (tail k) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k = i
      · subst k
        simp [aNf, tail, hj, hi]
      · rw [Function.update_of_ne hk]
    dsimp only [cCq]
    rw [hprod, Fin.prod_univ_succ]
    simp only [aNf, if_neg h0, one_mul]
    dsimp only [tail]
    ring
  change fderiv ℝ (fun y => cCq lambda c T y tail) p
        (oK (a 0)) -
      ∑ i : Fin r, ∑ j : Fin 3,
        akc u (chartAt E₂ q) p j (a 0) (a i.succ) *
          cCq lambda c T p (Function.update tail i j) =
    (∏ i, aNf lambda (a i)) *
      (fderiv ℝ (fun y => T y tail) (aCj lambda c p)
          (oK (a 0)) -
        ∑ i : Fin r, ∑ j : Fin 3,
          akc u (chartAt E₂ q) (aCj lambda c p)
              j (a 0) (a i.succ) *
            T (aCj lambda c p) (Function.update tail i j))
  rw [hd, mul_sub]
  simp_rw [Finset.mul_sum, bHJ]
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold
theorem z2f
    (d : Diffeomorph (𝓡 2) (𝓡 2)
      PoincareMT.aZ PoincareMT.aZ ∞) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3)
        (Qa ℝ (Fin 3)) (Qa ℝ (Fin 3)) ∞,
      F '' Metric.closedBall 0 1 = Metric.closedBall 0 1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ∀ (p : PoincareMT.aZ) (r : ℝ),
          r ∈ Ioo (1 - δ) (1 + δ) →
            F (r • (p : Qa ℝ (Fin 3))) =
              r • (d p : Qa ℝ (Fin 3)) := by
  obtain ⟨A, f, hf, _, hzero, hone⟩ := z12 d
  obtain ⟨F, hball, ads⟩ :=
    qtB d A f hf hzero hone
  refine ⟨F, hball, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro p r hr
  exact ads p r (by linarith [hr.1])
end Poincare.Manifold
end
