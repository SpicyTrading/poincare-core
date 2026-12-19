/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Subpath
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Field
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Convex.Join
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Polygon.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Projection
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.Order.ProjIcc
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Segment
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Commensurable
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Order.Preorder.Finite
import PoincareCore.Part003
import PoincareCore.Part007
import PoincareCore.Part008
import PoincareCore.Part009
import PoincareCore.Part006
import PoincareCore.Part001
import PoincareCore.Part005
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => AddCircle
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => Continuous
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => IsCompact
local notation:max "Qi" => AffineSubspace
local notation:max "Qj" => AffineIndependent
local notation:max "Qk" => DecidableEq
local notation:max "Ql" => EuclideanSpace
local notation:max "Qm" => SignType
local notation:max "Qn" => LipschitzWith
local notation:max "Qo" => FundamentalGroup
local notation:max "Qp" => ContinuousAt
local notation:max "Qq" => IsStrictOrderedRing
local notation:max "Qr" => ContMDiffOn
local notation:max "Qs" => LinearIndependent
local notation:max "Qt" => LocallyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Ql Real (Fin 2)
private abbrev E3 := Ql Real (Fin 3)
private abbrev axis : E3 := EuclideanSpace.single 2 1
theorem qrH {v : E3} (hv : ‖v‖ = 1)
    (c : Real) {s : Real} (hs : 0 < s)
    (J₀ : E2 ≃ₗᵢ[Real] (Real ∙ axis)ᗮ) (J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ) :
    ∃ H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y : E3, inner Real v (H y) = c+s*(y 2+1)) ∧
      ∀ (t : Real) (x : E2),
        H ((J₀ x : E3) + t • axis) =
          (J (Real.sqrt s • x) : E3) + (c+s*(t+1)) • v := by
  have yT : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  let P : Diffeomorph 𝓘(Real, Real × E2) 𝓘(Real, Real × E2)
      (Real × E2) (Real × E2) ∞ := {
    toEquiv := {
      toFun := fun z => (c+s*(z.1+1), Real.sqrt s • z.2)
      invFun := fun z => ((z.1-c)/s-1, (Real.sqrt s)⁻¹ • z.2)
      left_inv := by
        intro z
        apply Prod.ext
        · dsimp
          field_simp [hs.ne']
          ring
        · simp [smul_smul, yT]
      right_inv := by
        intro z
        apply Prod.ext
        · dsimp
          field_simp [hs.ne']
          ring
        · simp [smul_smul, yT] }
    contMDiff_toFun := by
      apply ContDiff.contMDiff
      change ContDiff Real ∞ (fun z : Real × E2 =>
        (c+s*(z.1+1), Real.sqrt s • z.2))
      fun_prop
    contMDiff_invFun := by
      apply ContDiff.contMDiff
      change ContDiff Real ∞ (fun z : Real × E2 =>
        ((z.1-c)/s-1, (Real.sqrt s)⁻¹ • z.2))
      fun_prop }
  let L₀ : (Real × E2) ≃L[Real] E3 :=
    ((ContinuousLinearEquiv.refl Real Real).prodCongr J₀.toContinuousLinearEquiv).trans
      (Poincare.Geometry.Euclidean.aDg (show ‖axis‖ = 1 by simp [axis]))
  let L : (Real × E2) ≃L[Real] E3 :=
    ((ContinuousLinearEquiv.refl Real Real).prodCongr J.toContinuousLinearEquiv).trans
      (Poincare.Geometry.Euclidean.aDg hv)
  have hL (t : Real) (x : E2) : L (t, x) = t • v + (J x : E3) := rfl
  have hL₀ (t : Real) (x : E2) : L₀ (t, x) = t • axis + (J₀ x : E3) := rfl
  let H := (L₀.symm.toDiffeomorph.trans P).trans L.toDiffeomorph
  have hH (y : E3) : H y = L (P (L₀.symm y)) := rfl
  refine ⟨H, ?_, ?_⟩
  · intro y
    rw [hH]
    change inner Real v (L (c+s*((L₀.symm y).1+1), Real.sqrt s • (L₀.symm y).2)) = _
    rw [hL]
    have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (J (Real.sqrt s • (L₀.symm y).2)).property
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hv, one_pow, mul_one, horth, add_zero]
    have fO : (L₀.symm y).1 = y 2 := by
      change inner Real axis y = y 2
      simp [axis, PiLp.inner_apply]
    rw [fO]
  · intro t x
    rw [add_comm (J₀ x : E3), ← hL₀, hH, L₀.symm_apply_apply]
    change L (c+s*(t+1), Real.sqrt s • x) = _
    rw [hL, add_comm]
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Ql Real (Fin 2)
private abbrev E3 := Ql Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zHn
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (e : Qd E2 S2)
    (he : Qr (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qr (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {r R : Real} (_hr : 0 < r) (hrR : r < R)
    (hsource : closedBall 0 R ⊆ e.source)
    (g : E2 -> E3) (hg : ContDiff Real ∞ g)
    (hginj : InjOn g (closedBall 0 r))
    (cCG : ∀ x ∈ closedBall 0 r, Injective (fderiv Real g x))
    (aFy : ∀ x, r ≤ ‖x‖ -> ‖x‖ ≤ R -> g x = f (e x))
    (hdisjoint : Disjoint (g '' ball 0 r) (f '' (e '' ball 0 r)ᶜ)) :
    ∃ f' : S2 -> E3,
      _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f' ∧
      (∀ x ∈ closedBall 0 r, f' (e x) = g x) ∧
      (∀ y ∉ e '' ball 0 r, f' y = f y) ∧
      range f' = g '' closedBall 0 r ∪ f '' (e '' ball 0 r)ᶜ := by
  classical
  let U := e '' ball (0 : E2) r
  let V := e '' ball (0 : E2) R
  let K := e '' closedBall (0 : E2) r
  have hsr : closedBall (0 : E2) r ⊆ e.source :=
    (closedBall_subset_closedBall hrR.le).trans hsource
  have hV : IsOpen V :=
    e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsource)
  have hK : IsClosed K :=
    ((isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn.mono hsr)).isClosed
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hKV : K ⊆ V := image_mono (closedBall_subset_ball hrR)
  have hVT : V ⊆ e.target := by
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hsource (ball_subset_closedBall hx))
  have aae (y : S2) (hy : y ∈ V) : e.symm y ∈ ball (0 : E2) R := by
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [e.left_inv (hsource (ball_subset_closedBall hx))]
  let f' : S2 -> E3 := V.piecewise (g ∘ e.symm) f
  have lU (y : S2) (hy : y ∈ V) : f' y = g (e.symm y) :=
    piecewise_eq_of_mem V _ _ hy
  have hoff (y : S2) (hy : y ∉ U) : f' y = f y := by
    by_cases hyV : y ∈ V
    · rw [lU y hyV]
      have hlo : r ≤ ‖e.symm y‖ := by
        by_contra hn
        exact hy ⟨e.symm y, mem_ball_zero_iff.mpr (lt_of_not_ge hn), e.right_inv (hVT hyV)⟩
      rw [aFy _ hlo (mem_ball_zero_iff.mp (aae y hyV)).le, e.right_inv (hVT hyV)]
    · exact piecewise_eq_of_notMem V _ _ hyV
  have amm (x : E2) (hx : x ∈ closedBall 0 r) : f' (e x) = g x := by
    rw [lU (e x) ⟨x, closedBall_subset_ball hrR hx, rfl⟩, e.left_inv (hsr hx)]
  have qtp (y : S2) (hy : y ∈ V) : f' =ᶠ[𝓝 y] g ∘ e.symm := by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact lU z hz
  have qtq (y : S2) (hy : y ∉ K) : f' =ᶠ[𝓝 y] f := by
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz
    exact hoff z (fun hzU => hz (hUK hzU))
  have hgs (y : S2) (hy : y ∈ V) : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (g ∘ e.symm) y :=
    hg.contMDiff.contMDiffAt.comp y
      (hei.contMDiffAt (e.open_target.mem_nhds (hVT hy)))
  have zHo : ContMDiff (𝓡 2) (𝓡 3) ∞ f' := by
    intro y
    by_cases hy : y ∈ K
    · exact (hgs y (hKV hy)).congr_of_eventuallyEq (qtp y (hKV hy))
    · exact (hf.contMDiff y).congr_of_eventuallyEq (qtq y hy)
  have zHp : Injective f' := by
    intro y z hyz
    by_cases hy : y ∈ U
    · obtain ⟨x, hx, rfl⟩ := hy
      by_cases hz : z ∈ U
      · obtain ⟨w, hw, rfl⟩ := hz
        rw [amm _ (ball_subset_closedBall hx), amm _ (ball_subset_closedBall hw)] at hyz
        exact congrArg e (hginj (ball_subset_closedBall hx) (ball_subset_closedBall hw) hyz)
      · rw [amm _ (ball_subset_closedBall hx), hoff z hz] at hyz
        exact (disjoint_left.mp hdisjoint (mem_image_of_mem g hx) ⟨z, hz, hyz.symm⟩).elim
    · by_cases hz : z ∈ U
      · obtain ⟨w, hw, rfl⟩ := hz
        rw [hoff y hy, amm _ (ball_subset_closedBall hw)] at hyz
        exact (disjoint_left.mp hdisjoint (mem_image_of_mem g hw) ⟨y, hy, hyz⟩).elim
      · rw [hoff y hy, hoff z hz] at hyz
        exact hf.isEmbedding.injective hyz
  have zHq (y : S2) : Injective (mfderiv (𝓡 2) (𝓡 3) f' y) := by
    by_cases hy : y ∈ K
    · have hyV := hKV hy
      have hxy : e.symm y ∈ closedBall (0 : E2) r := by
        obtain ⟨x, hx, rfl⟩ := hy
        rwa [e.left_inv (hsr hx)]
      have hem : e.MDifferentiable (𝓡 2) (𝓡 2) :=
        ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
      rw [(qtp y hyV).mfderiv_eq, mfderiv_comp y
        (hg.contMDiff.mdifferentiable (by simp) (e.symm y))
        (hem.mdifferentiableAt_symm (hVT hyV)), mfderiv_eq_fderiv]
      exact (cCG _ hxy).comp (hem.symm.mfderiv_injective (hVT hyV))
    · rw [(qtq y hy).mfderiv_eq]
      exact ccE hf y
  refine ⟨f', Poincare.Geometry.Manifold.bj0
    zHo zHp zHq, amm, hoff, ?_⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : z ∈ U
    · obtain ⟨x, hx, rfl⟩ := hz
      exact Or.inl ⟨x, ball_subset_closedBall hx, (amm x (ball_subset_closedBall hx)).symm⟩
    · exact Or.inr ⟨z, hz, (hoff z hz).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨e x, amm x hx⟩
    · exact ⟨z, hoff z hz⟩
end Poincare.Manifold.kG
end
end
section
open Set
namespace AffineSubspace
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem q8z [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] (A : ι → Qi ℝ E)
    (hA : ∀ i, A i ≠ ⊤) :
    ∃ u : E, ∀ i, (A i : Set E).Nonempty → u ∉ (A i).direction := by
  let T := {i : ι // (A i : Set E).Nonempty}
  let B : T → Qi ℝ E := fun i => (A i.val).direction.toAffineSubspace
  have hB : ∀ i, B i ≠ ⊤ := by
    intro i hi
    have hd : (A i.val).direction = ⊤ := by
      apply top_unique
      intro x _
      change x ∈ B i
      rw [hi]
      trivial
    exact hA i.val ((direction_eq_top_iff_of_nonempty i.property).mp hd)
  obtain ⟨u, hu⟩ := (eg1 B hB).nonempty
  refine ⟨u, ?_⟩
  intro i hi hui
  exact hu (mem_iUnion.mpr ⟨⟨i, hi⟩, hui⟩)
theorem abhN (A : Qi ℝ E) (v u : E)
    (hu : (A : Set E).Nonempty → u ∉ A.direction) :
    {t : ℝ | v + t • u ∈ A}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  apply hu ⟨v + a • u, ha⟩
  have hsub : (a - b) • u ∈ A.direction := by
    simpa only [vsub_eq_sub, add_sub_add_left_eq_sub, ← sub_smul] using
      vsub_mem_direction ha hb
  exact (A.direction.smul_mem_iff (sub_ne_zero.mpr hab)).mp hsub
theorem q8A
    {ι : Type*} [Finite ι] (A : ι → Qi ℝ E) (v u : E)
    (hu : ∀ i, (A i : Set E).Nonempty → u ∉ (A i).direction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, a ∈ Ioo 0 ε ∧ ∀ i, v + a • u ∉ A i := by
  have hfinite : (⋃ i, {t : ℝ | v + t • u ∈ A i}).Finite :=
    finite_iUnion (fun i => ((A i).abhN v u (hu i)).finite)
  obtain ⟨a, ha, kO⟩ := (Ioo_infinite hε).exists_notMem_finite hfinite
  exact ⟨a, ha, fun i hi => kO (mem_iUnion.mpr ⟨i, hi⟩)⟩
end AffineSubspace
end
section
open Set
namespace AddCircle
variable {p : ℝ} [Fact (0 < p)]
omit [Fact (0 < p)] in
theorem aa9W (q : Qb p ≃ₜ Qb p)
    (b : ℝ) (hb : (b : Qb p) = q 0) :
    ∃ L : ℝ ≃ₜ ℝ, L 0 = b ∧ ∀ t, (L t : Qb p) = q (t : Qb p) := by
  let cov := isCoveringMap_coe p
  obtain ⟨L, ⟨hL0, hL⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    ⟨fun t : ℝ ↦ q (t : Qb p), q.continuous.comp (AddCircle.continuous_mk' p)⟩
    0 b (by exact hb)
  have hLt (t : ℝ) : (L t : Qb p) = q (t : Qb p) := congrFun hL t
  obtain ⟨K, ⟨hK0, hK⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    ⟨fun t : ℝ ↦ q.symm (t : Qb p), q.symm.continuous.comp (AddCircle.continuous_mk' p)⟩
    b 0 (by change (0 : AddCircle p) = q.symm (b : AddCircle p); rw [hb, q.symm_apply_apply])
  have hKt (t : ℝ) : (K t : Qb p) = q.symm (t : Qb p) := congrFun hK t
  have hKL : (fun t ↦ K (L t)) = id := cov.eq_of_comp_eq
    (K.continuous.comp L.continuous) continuous_id (by ext t; simp [hKt, hLt])
    0 (by rw [hL0, hK0]; rfl)
  have hLK : (fun t ↦ L (K t)) = id := cov.eq_of_comp_eq
    (L.continuous.comp K.continuous) continuous_id (by ext t; simp [hKt, hLt])
    b (by rw [hK0, hL0]; rfl)
  exact ⟨{
    toFun := L
    invFun := K
    left_inv := congrFun hKL
    right_inv := congrFun hLK
    continuous_toFun := L.continuous
    continuous_invFun := K.continuous }, hL0, hLt⟩
theorem q4C {L : ℝ → ℝ}
    (hL : Qf L) (hm : StrictMono L)
    (p8 : ∀ t, (L (t + p) : Qb p) = (L t : Qb p))
    (hinj : ∀ s t, (L s : Qb p) = (L t : Qb p) →
      (s : Qb p) = (t : Qb p)) :
    ∀ t, L (t + p) = L t + p := by
  have hp := Fact.out (p := 0 < p)
  intro t
  have hz : ((L (t + p) - L t : ℝ) : Qb p) = 0 := by
    rw [coe_sub, p8, sub_self]
  obtain ⟨n, hn⟩ := (coe_eq_zero_iff p).mp hz
  rw [zsmul_eq_mul] at hn
  have hnpos : (0 : ℝ) < n := by
    have hlt := hm (show t < t + p by linarith)
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (show (1 : ℤ) ≤ n by
      exact Int.add_one_le_iff.mpr (by exact_mod_cast hnpos))
  have nW : L t + p ≤ L (t + p) := by nlinarith
  apply le_antisymm _ nW
  by_contra h
  have tW : L t + p < L (t + p) := lt_of_not_ge h
  obtain ⟨u, hu, hLu⟩ := intermediate_value_Ioo
    (show t ≤ t + p by linarith) hL.continuousOn
    (show L t + p ∈ Ioo (L t) (L (t + p)) from ⟨by linarith, tW⟩)
  have hueq : (u : Qb p) = (t : Qb p) := hinj u t (by
    rw [hLu, coe_add, coe_period, add_zero])
  have huz : ((u - t : ℝ) : AddCircle p) = 0 := by rw [coe_sub, hueq, sub_self]
  obtain ⟨k, hk⟩ := (coe_eq_zero_iff p).mp huz
  rw [zsmul_eq_mul] at hk
  have hk0 : (0 : ℝ) < k := by nlinarith [hu.1]
  have hk1 : (k : ℝ) < 1 := by nlinarith [hu.2]
  have : (0 : ℤ) < k := by exact_mod_cast hk0
  have : (k : ℤ) < 1 := by exact_mod_cast hk1
  omega
theorem aa9Y (q : Qb p ≃ₜ Qb p)
    (L : ℝ ≃ₜ ℝ) (hL : ∀ t, (L t : Qb p) = q (t : Qb p)) :
    (StrictMono L ∧ ∀ t, L (t + p) = L t + p) ∨
      (StrictAnti L ∧ ∀ t, L (t + p) = L t - p) := by
  have p8 (t : ℝ) : (L (t + p) : Qb p) = (L t : Qb p) := by
    rw [hL, hL, coe_add, coe_period, add_zero]
  have hinj (s t : ℝ) (h : (L s : Qb p) = (L t : Qb p)) :
      (s : Qb p) = (t : Qb p) := by
    rw [hL, hL] at h
    exact q.injective h
  rcases L.continuous.strictMono_of_inj L.injective with hm | hm
  · exact Or.inl ⟨hm, q4C L.continuous hm p8 hinj⟩
  · right
    refine ⟨hm, ?_⟩
    have hper (t : ℝ) : (L (-(t + p)) : Qb p) = (L (-t) : Qb p) := by
      simp only [hL, neg_add, coe_add, coe_neg, coe_period, neg_zero, add_zero]
    have hinv (s t : ℝ) (h : (L (-s) : Qb p) = (L (-t) : Qb p)) :
        (s : Qb p) = (t : Qb p) := by
      have hh := hinj (-s) (-t) h
      simpa only [coe_neg, neg_inj] using hh
    have hpos := q4C (L.continuous.comp continuous_neg)
      (show StrictMono (fun t : ℝ ↦ L (-t)) from fun _ _ hab ↦ hm (neg_lt_neg hab)) hper hinv
    intro t
    have hh := hpos (-(t + p))
    have heq : - (-(t + p) + p) = t := by ring
    simp only [Function.comp_apply] at hh
    rw [heq, neg_neg] at hh
    linarith
end AddCircle
end
section
open Set Relation
namespace PoincareMT.aY.dO.Annuli
private theorem abdI
    {X ι : Type*} [Qa X] [Finite ι] (S : ι → Set X)
    (hc : IsPreconnected (⋃ i, S i)) (hclosed : ∀ i, IsClosed (S i))
    (i j : ι) (hi : (S i).Nonempty) (hj : (S j).Nonempty) :
    TransGen (fun a b ↦ (S a ∩ S b).Nonempty) i j := by
  classical
  by_contra hnot
  let P := fun k ↦ TransGen (fun a b ↦ (S a ∩ S b).Nonempty) i k
  let U := ⋃ k : {k // P k}, S k.val
  let V := ⋃ k : {k // ¬ P k}, S k.val
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun k ↦ hclosed k.val)
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun k ↦ hclosed k.val)
  have hcover : (⋃ k, S k) ⊆ U ∪ V := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases hp : P k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, hp⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, hp⟩, hk⟩)
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hip : P i := TransGen.single ⟨a, ha, ha⟩
  have hUne : ((⋃ k, S k) ∩ U).Nonempty :=
    ⟨a, mem_iUnion.mpr ⟨i, ha⟩, mem_iUnion.mpr ⟨⟨i, hip⟩, ha⟩⟩
  have hVne : ((⋃ k, S k) ∩ V).Nonempty :=
    ⟨b, mem_iUnion.mpr ⟨j, hb⟩, mem_iUnion.mpr ⟨⟨j, hnot⟩, hb⟩⟩
  obtain ⟨x, _, hxU, hxV⟩ := (isPreconnected_closed_iff.mp hc) U V hU hV hcover hUne hVne
  obtain ⟨k, hk⟩ := mem_iUnion.mp hxU
  obtain ⟨l, hl⟩ := mem_iUnion.mp hxV
  exact l.property (k.property.tail ⟨x, hk, hl⟩)
theorem abdJ
    {X C : Type*} [Qa X] [Finite C]
    (D : C → Set X) (N : Bool → Set X) (r : Bool → Bool → C)
    (hD : ∀ i, IsClosed (D i)) (hN : ∀ b, IsClosed (N b))
    (hne : ∀ i, (D i).Nonempty)
    (hDD : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (hNN : Disjoint (N false) (N true))
    (kS : ∀ i b, (D i ∩ N b).Nonempty → i = r b false ∨ i = r b true)
    (hconn : IsPreconnected ((⋃ i, D i) ∪ ⋃ b, N b)) :
    (dZc r).Connected := by
  classical
  let S : C ⊕ Bool → Set X := Sum.elim D N
  let g : C ⊕ Bool → C := Sum.elim id (fun b ↦ r b false)
  have rP (b : Bool) : (dZc r).Reachable (r b false) (r b true) := by
    by_cases he : r b false = r b true
    · exact he ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨he, b, false, rfl, rfl⟩
  have nZ (i j : C ⊕ Bool) (h : (S i ∩ S j).Nonempty) :
      (dZc r).Reachable (g i) (g j) := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hij : i = j := by
          by_contra hn
          obtain ⟨x, hx, hy⟩ := h
          exact disjoint_left.mp (hDD hn) hx hy
        exact hij ▸ SimpleGraph.Reachable.refl _
      | inr b =>
        rcases kS i b h with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact (rP b).symm
    | inr b =>
      cases j with
      | inl j =>
        rcases kS j b (by simpa only [S, Sum.elim_inl, Sum.elim_inr, inter_comm] using h)
          with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact rP b
      | inr c =>
        have hbc : b = c := by
          cases b <;> cases c
          · rfl
          · obtain ⟨x, hx, hy⟩ := h
            exact (disjoint_left.mp hNN hx hy).elim
          · obtain ⟨x, hx, hy⟩ := h
            exact (disjoint_left.mp hNN hy hx).elim
          · rfl
        exact hbc ▸ SimpleGraph.Reachable.refl _
  have hclosed : ∀ i, IsClosed (S i) := by
    intro i
    cases i with
    | inl i => exact hD i
    | inr b => exact hN b
  have hc : IsPreconnected (⋃ i, S i) := by
    simpa only [S, iUnion_sum, Sum.elim_inl, Sum.elim_inr] using hconn
  let : Nonempty C := ⟨r false false⟩
  apply SimpleGraph.Connected.mk
  intro i j
  have H := abdI S hc hclosed
    (Sum.inl i) (Sum.inl j) (hne i) (hne j)
  have H' : ∀ a b, TransGen (fun a b ↦ (S a ∩ S b).Nonempty) a b →
      (dZc r).Reachable (g a) (g b) := by
    intro a b hab
    induction hab with
    | single h => exact nZ _ _ h
    | tail _ h ih => exact ih.trans (nZ _ _ h)
  exact H' _ _ H
theorem abdK {C : Type*} (r : Bool → Bool → C)
    (hconn : (dZc r).Connected) (c : C) : ∃ b s, r b s = c := by
  obtain ⟨w⟩ := hconn.preconnected (r false false) c
  have H : ∀ a b, (dZc r).Walk a b →
      (∃ i s, r i s = a) → ∃ i s, r i s = b := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      intro _
      obtain ⟨_, i, s, _, hs⟩ := h
      exact ih ⟨i, !s, hs⟩
  exact H _ _ w ⟨false, false, rfl⟩
end PoincareMT.aY.dO.Annuli
end
section
namespace PoincareMT.aY.dO
variable {X : Type*} [Qa X] {b x y z : X}
noncomputable def awt (p : Path b x) (q : Path b y) (a : Path x y) :
    Qo X b :=
  (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans a).trans q.symm)))⁻¹
theorem aV0 (p : Path b x) (q : Path b y) (r : Path b z)
    (a : Path x y) (c : Path y z) :
    awt p r (a.trans c) = awt p q a * awt q r c := by
  apply inv_injective
  rw [mul_inv_rev]
  simp only [awt, inv_inv, FundamentalGroup.mul_def,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk q).symm (Path.Homotopic.Quotient.mk q),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
theorem aa4G (p : Path b x) :
    awt p p (Path.refl x) = 1 := by
  change (p.auX (Path.refl x))⁻¹ = 1
  rw [Path.qVg, inv_one]
theorem fu5 (p : Path b x) (q : Path b y)
    {a c : Path x y} (h : a.Homotopic c) :
    awt p q a = awt p q c := by
  unfold awt
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr h]
theorem dg4 (p : Path b x) (q : Path b y) (a : Path x y) :
    awt q p a.symm = (awt p q a)⁻¹ := by
  have h : awt p q a * awt q p a.symm = 1 := by
    rw [← aV0]
    exact (fu5 p p (Path.Homotopic.trans_symm a)).trans
      (aa4G p)
  exact eq_inv_of_mul_eq_one_right h
theorem q1S (p : Path b x) (a : Path x x) :
    awt p p a = (p.auX a)⁻¹ := rfl
theorem khY (p : Path b x) (a : Path x y) :
    awt p (p.trans a) a = 1 := by
  unfold awt
  change (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk (p.trans a)).trans
      (Path.Homotopic.Quotient.mk (p.trans a)).symm))⁻¹ = 1
  rw [Path.Homotopic.Quotient.trans_symm]
  rfl
theorem aa4H {x' y' : X}
    (p : Path b x) (q : Path b y) (r : Path x x') (s : Path y y') (a : Path x' y') :
    awt (p.trans r) (q.trans s) a =
      awt p q ((r.trans a).trans s.symm) := by
  rw [aV0 p (q.trans s) q,
    aV0 p (p.trans r) (q.trans s),
    dg4, khY, khY,
    inv_one, one_mul, mul_one]
theorem bEd {x' y' : X}
    (p : Path b x) (r : Path x x') (s : Path x y') (a : Path x' y')
    (ha : a.Homotopic (r.symm.trans s)) :
    awt (p.trans r) (p.trans s) a = 1 := by
  rw [fu5 _ _ ha, aV0 (p.trans r) p (p.trans s),
    dg4, khY, khY, inv_one, one_mul]
end PoincareMT.aY.dO
end
section
namespace PoincareMT.aY.dO
variable {X Y : Type*} [Qa X] [Qa Y]
noncomputable def iRk (f : C(X, Y)) {x : X} {b : Y}
    (q : Path b (f x)) : Qo X x →* Qo Y b :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath q.symm).toMonoidHom.comp
    (FundamentalGroup.map f x)
theorem mQB (f : C(X, Y)) {x : X} {b : Y}
    (q : Path b (f x)) (l : Path x x) :
    iRk f q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      q.auX (l.map f.continuous) := by
  change (Path.Homotopic.Quotient.mk q.symm.symm).trans
      ((Path.Homotopic.Quotient.mk (l.map f.continuous)).trans
        (Path.Homotopic.Quotient.mk q.symm)) = _
  simp only [Path.symm_symm, Path.auX,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
theorem q1u (f : C(X, Y)) {x z : X} {b : Y}
    (q : Path b (f x)) (p : Path x z) (l : Path z z) :
    iRk f q (p.auX l) =
      (q.trans (p.map f.continuous)).auX (l.map f.continuous) := by
  rw [Path.auX, mQB]
  simp only [Path.map_trans, ← Path.map_symm, Path.auX,
    Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]
theorem aa7t (f : C(X, Y)) {x : X} {b : Y}
    (q : Path b (f x)) (l : Path x x) :
    iRk f q ((Path.refl x).auX l) =
      q.auX (l.map f.continuous) := by
  have heq : (Path.refl x).auX l =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) := by
    change ((Path.Homotopic.Quotient.refl x).trans (Path.Homotopic.Quotient.mk l)).trans
      (Path.Homotopic.Quotient.refl x) = _
    rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  rw [heq, mQB]
theorem aa7u {b x y : Y} (h : x = y)
    (q : Path b y) (l : Path y y) :
    (q.cast rfl h).auX (l.cast h h) = q.auX l := by
  cases h
  rfl
end PoincareMT.aY.dO
end
section
open Set Topology
namespace PoincareMT.aY.dO
theorem abqr
    {E : Type*} [Qa E] {K U : Set E} (hUK : U ⊆ K)
    (hc : Qh U) (hn : IsConnected U) :
    Qh ((Subtype.val : K → E) ⁻¹' U) ∧
      IsConnected ((Subtype.val : K → E) ⁻¹' U) := by
  have hr : (Subtype.val : K → E) '' ((Subtype.val : K → E) ⁻¹' U) = U :=
    image_preimage_eq_iff.mpr (by simpa using hUK)
  refine ⟨IsEmbedding.subtypeVal.isCompact_iff.mpr (hr.symm ▸ hc), ?_⟩
  refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.mp (hr.symm ▸ hn.isPreconnected)⟩
  obtain ⟨x, hx⟩ := hn.nonempty
  exact ⟨⟨x, hUK hx⟩, hx⟩
theorem rcz
    {E Y I : Type*} [Qa E] [Qa Y]
    {K Q : Set E} {Q' : Set Y} (U : I → Set E) (P : I → Prop)
    (j : K → Y) (hj : Function.Injective j) (hc : Qf j)
    (hcompact : ∀ i, Qh (U i)) (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (alI : ∀ i, P i → U i ⊆ K) (hmark : ∀ x : K, j x ∈ Q' ↔ (x : E) ∈ Q) :
    let V (i : {i // P i}) := j '' ((Subtype.val : K → E) ⁻¹' U i.val)
    (∀ i, Qh (V i) ∧ IsConnected (V i)) ∧
      Pairwise (fun i l ↦ Disjoint (V i) (V l)) ∧
      (∀ i, (V i ∩ Q').Nonempty ↔ (U i.val ∩ Q).Nonempty) ∧
      (∀ i, Disjoint (V i) Q' ↔ Disjoint (U i.val) Q) := by
  dsimp only
  have nZ (i : {i // P i}) :
      (j '' ((Subtype.val : K → E) ⁻¹' U i.val) ∩ Q').Nonempty ↔
        (U i.val ∩ Q).Nonempty := by
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hq⟩
      exact ⟨x, hx, (hmark x).mp hq⟩
    · rintro ⟨x, hx, hq⟩
      let xK : K := ⟨x, alI i.val i.property hx⟩
      exact ⟨j xK, ⟨xK, hx, rfl⟩, (hmark xK).mpr hq⟩
  refine ⟨?_, ?_, nZ, ?_⟩
  · intro i
    obtain ⟨bBP, c7w⟩ := abqr
      (alI i.val i.property) (hcompact i.val) (hconn i.val)
    exact ⟨bBP.image hc, c7w.image _ hc.continuousOn⟩
  · intro i l hil
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy : y = x := hj heq
    subst y
    exact disjoint_left.mp (hdisj (fun h ↦ hil (Subtype.ext h))) hx hy
  · intro i
    rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty,
      ← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, nZ]
end PoincareMT.aY.dO
end
section
open Set
namespace PoincareMT.aY.dO
theorem mZL
    {E X I : Type*} {S G K : Set E} {f : E → X}
    (U : I → Set E) (mate : I → I) (ae4 : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (bYS : ∀ x : G, f x = f (ae4 x))
    (hne : ∀ x : G, (x : E) ≠ ae4 x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (ae4 x : E))
    (avi : ∀ (i : I) (x : G), (x : E) ∈ U i → (ae4 x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (oL : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) :
    {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} =
      (Subtype.val : K → E) ⁻¹'
        (⋃ i : {i : I // U i ⊆ K ∧ U (mate i) ⊆ K}, U i.val) := by
  have hsub (i : I) : U i ⊆ G := by
    rw [← hcover]
    exact subset_iUnion U i
  have alI (i : I) {x : E} (hx : x ∈ U i) (hxK : x ∈ K) : U i ⊆ K := by
    rcases oL i with h | h
    · exact h
    · exact False.elim (disjoint_left.mp h hx hxK)
  ext x
  constructor
  · rintro ⟨y, hxy, hne'⟩
    have hxG : (x : E) ∈ G := hG.symm ▸ ⟨hKS x.property, y, hKS y.property, hxy, hne'⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm ▸ hxG)
    have hpy : (ae4 ⟨x, hxG⟩ : E) = y := (hunique ⟨x, hxG⟩ y
      (hKS y.property) hxy hne').symm
    have hym : (y : E) ∈ U (mate i) := hpy ▸ avi i ⟨x, hxG⟩ hxi
    exact mem_iUnion.mpr ⟨⟨i, alI i hxi x.property, alI (mate i) hym y.property⟩, hxi⟩
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    let xG : G := ⟨x, hsub i.val hxi⟩
    have hpK : (ae4 xG : E) ∈ K := i.property.2 (avi i.val xG hxi)
    exact ⟨⟨ae4 xG, hpK⟩, bYS xG, hne xG⟩
theorem abpX
    {E X I : Type*} {S G K : Set E} {f : E → X}
    (U : I → Set E) (mate : I → I) (ae4 : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (bYS : ∀ x : G, f x = f (ae4 x))
    (hne : ∀ x : G, (x : E) ≠ ae4 x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (ae4 x : E))
    (avi : ∀ (i : I) (x : G), (x : E) ∈ U i → (ae4 x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (oL : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) :
    (Subtype.val : K → E) '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} =
      ⋃ i : {i : I // U i ⊆ K ∧ U (mate i) ⊆ K}, U i.val := by
  rw [mZL U mate ae4 hG hcover
    bYS hne hunique avi hKS oL]
  apply image_preimage_eq_iff.mpr
  simpa only [Subtype.range_coe_subtype, ofPred_mem_eq] using
    (iUnion_subset fun i : {i : I // U i ⊆ K ∧ U (mate i) ⊆ K} ↦ i.property.1)
end PoincareMT.aY.dO
end
section
open Set Topology
namespace Geometry.aaU
variable {X Y E : Type*} [Qa X] [Qa Y]
  [Qa E] {p : X → Y}
theorem khh
    (w : a3z p) (Q : Qd Y E)
    {J : Set E} {V : Set Y} (hJ : J ⊆ Q.target)
    (hQw : Q.source ⊆ w.target) (hQV : Q.source ⊆ V) :
    (w.right.trans Q).symm '' J ⊆ p ⁻¹' V := by
  rintro x ⟨z, hz, rfl⟩
  have hzQ : Q.symm z ∈ Q.source := Q.map_target (hJ hz)
  have hzW : Q.symm z ∈ w.right.target := w.bG6.symm ▸ hQw hzQ
  change p (w.right.symm (Q.symm z)) ∈ V
  have heq : p (w.right.symm (Q.symm z)) = Q.symm z :=
    (congrFun w.arF _).symm.trans (w.right.right_inv hzW)
  rw [heq]
  exact hQV hzQ
theorem gTB
    (w : a3z p) (Q : Qd Y E)
    {J : Set E} {V : Set Y} (hJ : J ⊆ Q.target)
    (hQw : Q.source ⊆ w.target) (hQV : Q.source ⊆ V)
    {g : X → X} (hfix : EqOn g id ((w.right.trans Q).symm '' J)ᶜ) :
    EqOn g id (p ⁻¹' V)ᶜ := by
  intro x hx
  exact hfix (fun hmem ↦ hx (khh w Q hJ hQw hQV hmem))
end Geometry.aaU
end
section
namespace SimpleGraph.Walk
variable {V X : Type*} [Qa X] {G : SimpleGraph V}
theorem abk3 (a : V → X)
    (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    (ano : ∀ {u v : V} (h : G.Adj u v), (edge h.symm).Homotopic (edge h).symm)
    {b : X} (J : Subgroup (Qo X b))
    {v : V} (w : G.Walk v v) (p : _root_.Path b (a v))
    (abY : p.auX (bpC a edge w) ∉ J) :
    ∃ (u : V) (c : G.Walk u u) (q : _root_.Path b (a u)),
      c.IsCycle ∧ q.auX (bpC a edge c) ∉ J := by
  classical
  have main : ∀ (n : ℕ) (v : V) (w : G.Walk v v), w.length = n →
      ∀ p : _root_.Path b (a v), p.auX (bpC a edge w) ∉ J →
        ∃ (u : V) (c : G.Walk u u) (q : _root_.Path b (a u)),
          c.IsCycle ∧ q.auX (bpC a edge c) ∉ J := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v w hn p hw
      by_cases tO : w.length < 3
      · exfalso
        apply hw
        change ((Path.Homotopic.Quotient.mk p).trans
          (Path.Homotopic.Quotient.mk (bpC a edge w))).trans
          (Path.Homotopic.Quotient.mk p).symm ∈ J
        rw [abla a edge ano w tO,
          Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
        exact J.one_mem
      by_cases bap : w.IsCycle
      · exact ⟨v, w, p, bap, hw⟩
      cases w with
      | nil => simp only [length_nil] at tO; omega
      | cons h t =>
        have ht : ¬t.IsPath := by
          intro ht
          apply bap
          apply isCycle_iff_isPath_tail_and_le_length.mpr
          refine ⟨?_, by omega⟩
          rw [tail_cons]
          exact (isPath_copy t _ _).mpr ht
        have hclosed : ∃ (u : V) (q : G.Walk u u), q.IsSubwalk t ∧ ¬q.Nil := by
          by_contra hnone
          apply ht
          apply isPath_iff_isSubwalk_imp_nil.mpr
          intro u q hq
          by_contra hnonempty
          exact hnone ⟨u, q, hq, hnonempty⟩
        obtain ⟨u, q, ⟨left, right, heq⟩, hq⟩ := hclosed
        subst t
        let first := cons h left
        have hqn : q.length < n := by
          simp only [length_cons, length_append] at hn
          omega
        have b0R : (first.append right).length < n := by
          have mo := not_nil_iff_lt_length.mp hq
          simp only [length_cons, length_append] at hn
          dsimp [first]
          simp only [length_append]
          omega
        change p.auX
          (bpC a edge ((first.append q).append right)) ∉ J at hw
        have hsplit : p.auX
            (((bpC a edge first).trans (bpC a edge q)).trans
              (bpC a edge right)) ∉ J := by
          simpa only [Path.auX, Path.Homotopic.Quotient.mk_trans,
            mYh] using hw
        rcases Path.aa3a J p
            (bpC a edge first) (bpC a edge q)
            (bpC a edge right) hsplit with bDc | ablb
        · exact ih q.length hqn u q rfl (p.trans (bpC a edge first)) bDc
        · apply ih (first.append right).length b0R v (first.append right) rfl p
          simpa only [Path.auX, Path.Homotopic.Quotient.mk_trans,
            mYh] using ablb
  exact main w.length v w rfl p abY
end SimpleGraph.Walk
end
section
namespace SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V} {n : ℕ}
def dJv (p : Fin (n + 1) → V)
    (w : (i : Fin n) → G.Walk (p i.castSucc) (p i.succ)) :
    G.Walk (p 0) (p (Fin.last n)) :=
  Fin.dfoldl n (fun i => G.Walk (p 0) (p i)) (fun i ih => ih.append (w i)) .nil
theorem mYf (p : Fin 1 → V)
    (w : (i : Fin 0) → G.Walk (p i.castSucc) (p i.succ)) :
    dJv p w = .nil := by
  rw [dJv, Fin.dfoldl_zero]
theorem mYg (p : Fin (n + 2) → V)
    (w : (i : Fin (n + 1)) → G.Walk (p i.castSucc) (p i.succ)) :
    dJv p w =
      (dJv (p ∘ Fin.castSucc) (fun i => w i.castSucc)).append (w (Fin.last n)) := by
  rw [dJv, Fin.dfoldl_succ_last]
  rfl
theorem mXu {X : Type*} [Qa X]
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    (p : Fin (n + 1) → V)
    (w : (i : Fin n) → G.Walk (p i.castSucc) (p i.succ)) :
    Path.Homotopic.Quotient.mk (bpC a edge (dJv p w)) =
      Path.Homotopic.Quotient.mk
        (_root_.Path.concat (a ∘ p) (fun i => bpC a edge (w i))) := by
  induction n with
  | zero => rw [mYf, Path.concat_zero]; rfl
  | succ n ih =>
    erw [mYg,
      mYh a edge
        (dJv (p ∘ Fin.castSucc) (fun i => w i.castSucc)) (w (Fin.last n)),
      Path.concat_succ,
      Path.Homotopic.Quotient.mk_trans, ih]
    rfl
end SimpleGraph.Walk
end
section
namespace ContinuousMap.Homotopy
theorem mOX {X Y : Type*}
    [Qa X] [Qa Y] {f g : C(X, Y)}
    (H : f.Homotopy g) {x : X} {b : Y}
    (p : Path b (f x)) (rho : Path x x) :
    p.auX (rho.map f.continuous) =
      (p.trans (H.evalAt x)).auX (rho.map g.continuous) := by
  simp only [Path.auX, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [H.mOV rho]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
end ContinuousMap.Homotopy
end
section
open Set
namespace AffineSubspace
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem mOk (P : Qi ℝ E)
    (hdim : Module.finrank ℝ P.direction + 1 = Module.finrank ℝ E)
    {p : E} (hp : p ∈ P) :
    ∃ ell : E →ₗ[ℝ] ℝ, ell ≠ 0 ∧ ∀ x, x ∈ P ↔ ell (x - p) = 0 := by
  have kZ : P.direction ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hdim
    omega
  obtain ⟨ell, hell, hle⟩ :=
    P.direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr kZ)
  have hker : P.direction = ell.ker := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    omega
  refine ⟨ell, hell, ?_⟩
  intro x
  rw [← vsub_right_mem_direction_iff_mem hp x, hker]
  rfl
theorem aaZ1 (P Q : Qi ℝ E)
    (hdim : Module.finrank ℝ E = 3)
    (hP : Module.finrank ℝ P.direction = 2)
    (hQ : Module.finrank ℝ Q.direction = 2) (hjoin : P ⊔ Q = ⊤)
    {p : E} (hpP : p ∈ P) (hpQ : p ∈ Q) :
    ∃ F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
      F 0 = p ∧ (∀ z, F z ∈ P ↔ z.2 = 0) ∧
      ∀ z, F z ∈ Q ↔ z.1.1 = 0 := by
  have hnot : ¬(P : Set E) ⊆ Q := by
    intro hPQ
    have mOl : P ≤ Q := hPQ
    have iur : Q = ⊤ := by
      rw [sup_eq_right.mpr mOl] at hjoin
      exact hjoin
    rw [iur, direction_top, finrank_top] at hQ
    omega
  obtain ⟨u, huP, huQ⟩ := Set.not_subset.mp hnot
  obtain ⟨ell, _, oW⟩ := Q.mOk (by omega) hpQ
  let A : E →ᵃ[ℝ] ℝ := ell.toAffineMap - AffineMap.const ℝ E (ell p)
  have hAx (x : E) : A x = ell (x - p) := by
    change ell x - ell p = ell (x - p)
    rw [map_sub]
  have hAp : A p = 0 := by rw [hAx, sub_self, map_zero]
  have huA : A u ≠ 0 := by
    intro hu
    exact huQ ((oW u).mpr ((hAx u).symm.trans hu))
  have hA : ∃ u ∈ P, ∃ v ∈ P, A u ≠ A v :=
    ⟨u, huP, p, hpP, fun h => huA (h.trans hAp)⟩
  obtain ⟨F, avB, hFA, hFP⟩ :=
    P.eBV hdim hP A hA hpP
  refine ⟨F, avB, hFP, ?_⟩
  intro z
  calc
    F z ∈ Q ↔ A (F z) = 0 := by rw [hAx]; exact oW (F z)
    _ ↔ z.1.1 = 0 := by rw [hFA, hAp, zero_add]
end AffineSubspace
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (by7 bgf bhV dsz dHg f4i mxw j8S gPk)
end PoincareMT.Proofs.M02.Topology
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (aJm c33 eZj bQB f4o a3o)
end PoincareMT.Proofs.M02.Topology
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02
export Poincare.Topology (rdC rdD rdE m0z fZx c2N)
end PoincareMT.Proofs.M02
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (edG gbb eyu fos b8J fwJ gbc)
end PoincareMT.Proofs.M02.Topology
end
section
open Set
open scoped BigOperators
namespace Finset
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem fs8 (s : Finset E) (hs : s.Nonempty)
    (A : E →ᵃ[ℝ] ℝ)
    (kH : (∀ v ∈ s, A v ≤ 0) ∨ (∀ v ∈ s, 0 ≤ A v))
    (aWL : A (s.centroid ℝ id) ≤ 0) :
    ∀ x ∈ convexHull ℝ (s : Set E), A x ≤ 0 := by
  have aeu : ∀ v ∈ s, A v ≤ 0 := by
    rcases kH with h | h
    · exact h
    · have hws := s.sum_centroidWeights_eq_one_of_nonempty ℝ hs
      have hav : A (s.centroid ℝ id) = (s.card : ℝ)⁻¹ * ∑ v ∈ s, A v := by
        rw [centroid_def, map_affineCombination _ _ _ hws,
          affineCombination_eq_linear_combination _ _ _ hws]
        simp only [centroidWeights_apply, Function.comp_apply, id_eq, smul_eq_mul, mul_sum]
      have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
      have hsum : ∑ v ∈ s, A v = 0 := by
        have hle : ∑ v ∈ s, A v ≤ 0 := by
          rw [hav] at aWL
          have hle : (s.card : ℝ)⁻¹ * ∑ v ∈ s, A v ≤ (s.card : ℝ)⁻¹ * 0 := by
            simpa only [mul_zero] using aWL
          exact (mul_le_mul_iff_right₀ (inv_pos.mpr hcard)).mp hle
        exact le_antisymm hle (sum_nonneg h)
      exact fun v hv => ((sum_eq_zero_iff_of_nonneg h).mp hsum v hv).le
  exact convexHull_min aeu ((convex_Iic (0 : ℝ)).affine_preimage A)
end Finset
end
section
namespace ContinuousAffineEquiv
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem ac1Q
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (A : E →ₗ[ℝ] ℝ)
    {p : E} (hf0 : f 0 = p) (hp : p ≠ 0)
    (ju : ∀ x, A (f x) = x.1.1)
    (cMO : (f.symm 0).2 = 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ (k : ℝ) (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)),
      k = σ / (-(f.symm 0).1.2) ∧ k ≠ 0 ∧
      e p = ((0, σ), 0) ∧
      (∀ x : (ℝ × ℝ) × ℝ,
        e (f x) = ((x.1.1, k * (x.1.2 - (f.symm 0).1.2)), x.2)) ∧
      (∀ x : E, (e x).1.1 = A x) ∧
      ∀ t z : ℝ, e (f ((t, 0), z)) = ((t, σ), z) := by
  let s : ℝ := (f.symm 0).1.2
  have fO : (f.symm 0).1.1 = 0 := by
    have h := ju (f.symm 0)
    rw [f.apply_symm_apply, map_zero] at h
    exact h.symm
  have yQ : f.symm 0 = ((0, s), 0) := by
    exact Prod.ext (Prod.ext fO rfl) cMO
  have hs : s ≠ 0 := by
    intro hs
    have hz : f.symm 0 = 0 := by
      rw [yQ, hs]
      rfl
    apply hp
    rw [← hf0, ← hz, f.apply_symm_apply]
  let k : ℝ := σ / (-s)
  have hk : k ≠ 0 := div_ne_zero hσ (neg_ne_zero.mpr hs)
  let L := f.symm.toAffineEquiv.linear
  have hL (x : E) : L x = f.symm x - f.symm 0 := by
    have h := f.symm.toAffineEquiv.toAffineMap.linearMap_vsub x 0
    change L (x - 0) = f.symm x - f.symm 0 at h
    simpa only [sub_zero] using h
  let S : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    ((LinearEquiv.refl ℝ ℝ).prodCongr
      (LinearEquiv.smulOfNeZero ℝ ℝ k hk)).prodCongr (LinearEquiv.refl ℝ ℝ)
  let e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ) := (L.trans S).toContinuousLinearEquiv
  have oA (x : (ℝ × ℝ) × ℝ) :
      e (f x) = ((x.1.1, k * (x.1.2 - s)), x.2) := by
    change S (L (f x)) = _
    rw [hL, f.symm_apply_apply, yQ]
    ext <;> simp [S]
  have hks : k * (-s) = σ := by
    exact div_mul_cancel₀ σ (neg_ne_zero.mpr hs)
  have ahi (t z : ℝ) : e (f ((t, 0), z)) = ((t, σ), z) := by
    rw [oA]
    simp only [zero_sub, hks]
  refine ⟨k, e, rfl, hk, ?_, oA, ?_, ahi⟩
  · rw [← hf0]
    exact ahi 0 0
  · intro x
    have h := congrArg (fun y : (ℝ × ℝ) × ℝ => y.1.1) (oA (f.symm x))
    have hh := ju (f.symm x)
    rw [f.apply_symm_apply] at h
    rw [f.apply_symm_apply] at hh
    exact h.trans hh.symm
end ContinuousAffineEquiv
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.rGh (hf : K.n9 f)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (z : F) {B : ℝ} (hB : ∀ v ∈ s, ‖f v - z‖ ≤ B) : ‖f x - z‖ ≤ B := by
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨w, hw, hsum, hval⟩ := Finset.mem_convexHull'.mp hx
  have hmap := Finset.map_affineCombination (s := s) id w hsum a.toAffineMap
  simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    id_eq, Function.comp_apply] at hmap
  rw [hval] at hmap
  change a x = ∑ v ∈ s, w v • a v at hmap
  have hfx : f x = ∑ v ∈ s, w v • f v := by
    rw [ha hx, hmap]
    apply Finset.sum_congr rfl
    intro v hv
    rw [ha (subset_convexHull ℝ _ hv)]
  have he : f x - z = ∑ v ∈ s, w v • (f v - z) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, hfx]
  rw [he]
  calc
    ‖∑ v ∈ s, w v • (f v - z)‖ ≤ ∑ v ∈ s, ‖w v • (f v - z)‖ := norm_sum_le _ _
    _ = ∑ v ∈ s, w v * ‖f v - z‖ := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw v hv)]
    _ ≤ ∑ v ∈ s, w v * B :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hB v hv) (hw v hv)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
  {K : SimplicialComplex ℝ E} {f g : E → F}
theorem n9.c5b (hf : K.n9 f)
    (hg : K.n9 g) (hfg : EqOn f g K.vertices) : EqOn f g K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨b, hb⟩ := hg s hs
  have hv : (s : Set E) ⊆ K.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs
  have hab : EqOn a.toAffineMap b.toAffineMap (s : Set E) := by
    intro y hy
    exact (ha (subset_convexHull ℝ _ hy)).symm.trans
      ((hfg (hv hy)).trans (hb (subset_convexHull ℝ _ hy)))
  exact (ha hxs).trans
    ((AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hxs)).trans (hb hxs).symm)
variable [FiniteDimensional ℝ E]
theorem cMj (K : SimplicialComplex ℝ E) (v : E → F) :
    ∃ f : E → F, K.n9 f ∧ EqOn f v K.vertices := by
  classical
  choose a ha using fun s : K.faces => (K.indep s.property).eBT v
  have lV (s t : K.faces) : EqOn (a s) (a t)
      (convexHull ℝ (s.val : Set E) ∩ convexHull ℝ (t.val : Set E)) := by
    have hab : EqOn (a s).toAffineMap (a t).toAffineMap
        ((s.val : Set E) ∩ (t.val : Set E)) := by
      intro x hx
      exact (ha s hx.1).trans (ha t hx.2).symm
    intro x hx
    rw [K.convexHull_inter_convexHull s.property t.property] at hx
    exact AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hx)
  choose s hs hxs using fun x : K.space => mem_space_iff.mp x.property
  let face : K.space → K.faces := fun x => ⟨s x, hs x⟩
  have n8 (x : K.space) : (x : E) ∈ convexHull ℝ ((face x).val : Set E) := hxs x
  let f : E → F := fun x => if hx : x ∈ K.space then a (face ⟨x, hx⟩) x else 0
  have oA (t : K.faces) : EqOn f (a t) (convexHull ℝ (t.val : Set E)) := by
    intro x hx
    have hxK := convexHull_subset_space t.property hx
    dsimp only [f]
    rw [dif_pos hxK]
    exact lV _ t ⟨n8 ⟨x, hxK⟩, hx⟩
  refine ⟨f, fun t ht => ⟨a ⟨t, ht⟩, oA ⟨t, ht⟩⟩, ?_⟩
  intro x hx
  exact (oA ⟨{x}, hx⟩ (by simp)).trans (ha ⟨{x}, hx⟩ (by simp))
end Geometry.SimplicialComplex
end
section
open Set Topology
namespace IsLocallyInjective
theorem ac1w
    {U V E : Type*} [Qc U] [Qe ℝ U]
    [Qc V] [Qe ℝ V] [Qa E] [T2Space E]
    {p : E → V} (hp : IsLocallyInjective p)
    {s : Set U} (hs : Qh s) (hsconv : Convex ℝ s)
    (F : U →ᴬ[ℝ] V) (g : C(s, E)) (hg : ∀ u, p (g u) = F u) :
    ∃ k : C(F '' s, E), (∀ v, p (k v) = (v : V)) ∧
      (∀ u : s, k ⟨F u, ⟨u, u.property, rfl⟩⟩ = g u) ∧ range k = range g := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let a : C(s, F '' s) :=
    ⟨fun u => ⟨F u, ⟨u, u.property, rfl⟩⟩,
      (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have njg : Function.Surjective a := by
    rintro ⟨v, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have hquot : IsQuotientMap a := .of_surjective_continuous njg a.continuous
  have aiS (v : F '' s) : IsPreconnected (a ⁻¹' {v}) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have heq : ((↑) : s → U) '' (a ⁻¹' {v}) = s ∩ F ⁻¹' {(v : V)} := by
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, congrArg Subtype.val (show a z = v from hz)⟩
      · rintro ⟨hu, hFu⟩
        exact ⟨⟨u, hu⟩, Subtype.ext hFu, rfl⟩
    rw [heq]
    exact (hsconv.inter ((convex_singleton (v : V)).affine_preimage F.toAffineMap)).isPreconnected
  exact hp.ac1x a hquot aiS
    (fun v : F '' s => (v : V)) g hg
end IsLocallyInjective
end
section
open Set NormedSpace
open scoped Topology
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem AffineIndependent.njn {ι : Type*} {v : ι → E}
    (hv : Qj ℝ v) (L : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ i, L (v i) = c) : Qs ℝ v := by
  rw [linearIndependent_iff']
  intro s w hw
  have hsum : ∑ i ∈ s, w i = 0 := by
    have h := congrArg L hw
    simp only [map_sum, map_smul, hL, smul_eq_mul, map_zero, ← Finset.sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hc
  exact hv s w hsum (by rw [Finset.weightedVSub_eq_linear_combination _ hsum]; exact hw)
theorem Convex.ac2f {s t : Set E}
    (hs : Convex ℝ s) (hzero : (0 : E) ∈ interior s) (ht : Convex ℝ t)
    (hts : t ⊆ frontier s) :
    ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), 0 < c ∧ ∀ x ∈ t, L x = c := by
  have hdisj : Disjoint (interior s) t := disjoint_left.mpr fun x hx hxt =>
    (hts hxt).2 hx
  obtain ⟨L, c, hLi, hLt⟩ := geometric_hahn_banach_open hs.interior isOpen_interior ht hdisj
  have hcl : ∀ x ∈ closure (interior s), L x ≤ c :=
    fun x hx => le_on_closure (fun y hy => (hLi y hy).le)
      L.continuous.continuousOn continuousOn_const hx
  have heq : closure (interior s) = closure s :=
    hs.closure_interior_eq_closure_of_nonempty_interior ⟨0, hzero⟩
  refine ⟨L.toLinearMap, c, by simpa using hLi 0 hzero, ?_⟩
  intro x hx
  exact le_antisymm (hcl x (heq.symm ▸ (hts hx).1)) (hLt x hx)
theorem AffineIndependent.ac16 {s t : Set E}
    (ht : Qj ℝ ((↑) : t → E)) (hs : Convex ℝ s)
    (hzero : (0 : E) ∈ interior s) (hts : convexHull ℝ t ⊆ frontier s) :
    Qs ℝ ((↑) : t → E) := by
  obtain ⟨L, c, hc, hL⟩ := hs.ac2f
    hzero (convex_convexHull ℝ t) hts
  exact ht.njn L hc.ne'
    (fun x => hL x (subset_convexHull ℝ t x.property))
theorem Convex.bNb {s : Set E} (hs : Convex ℝ s)
    (hzero : (0 : E) ∈ interior s) : InjOn (normalize : E → E) (frontier s) := by
  intro x hx y hy hxy
  have hnhds : s ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hzero
  have hgx := (gauge_eq_one_iff_mem_frontier hs hnhds).mpr hx
  have hgy := (gauge_eq_one_iff_mem_frontier hs hnhds).mpr hy
  have hnorm : ‖x‖ = ‖y‖ := by
    have h := congrArg (gauge s) hxy
    simp only [NormedSpace.normalize, gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      smul_eq_mul, hgx, hgy, mul_one] at h
    exact inv_injective h
  calc
    x = ‖x‖ • normalize x := (norm_smul_normalize x).symm
    _ = ‖y‖ • normalize y := by rw [hnorm, hxy]
    _ = y := norm_smul_normalize y
theorem IsCompact.fxN {s : Set E} (hs : Qh s)
    (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s) {x : E}
    (hx : x ∈ s) (hx0 : x ≠ 0) :
    ∃ y ∈ frontier s, ∃ r ∈ Ioc (0 : ℝ) 1, x = r • y := by
  have hnhds : s ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hzero
  have hpos : 0 < gauge s x := (gauge_pos (absorbent_nhds_zero hnhds)
    (isVonNBounded_of_isBounded ℝ hs.isBounded)).mpr hx0
  have hle : gauge s x ≤ 1 := (gauge_le_one_iff_mem_closure hcv hnhds).mpr (subset_closure hx)
  refine ⟨(gauge s x)⁻¹ • x, ?_, gauge s x, ⟨hpos, hle⟩, ?_⟩
  · apply (gauge_eq_one_iff_mem_frontier hcv hnhds).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul,
      inv_mul_cancel₀ hpos.ne']
  · rw [smul_inv_smul₀ hpos.ne']
end
section
open Set
variable {X : Type*} [Qa X]
theorem IsClosed.ac2g {C D : Set X} (hD : IsClosed D) (hDC : D ⊆ C) :
    (C \ interior D) ∩ D = frontier D := by
  rw [frontier, hD.closure_eq]
  ext x
  constructor
  · exact fun hx => ⟨hx.2, hx.1.2⟩
  · exact fun hx => ⟨⟨hDC hx.1, hx.2⟩, hx.1⟩
theorem ac2h {C D : Set X} (hDC : D ⊆ C) :
    (C \ interior D) ∪ D = C := by
  ext x
  constructor
  · exact fun hx => hx.elim And.left (fun h => hDC h)
  · intro hx
    by_cases hxd : x ∈ D
    · exact Or.inr hxd
    · exact Or.inl ⟨hx, fun hxi => hxd (interior_subset hxi)⟩
variable [AddCommGroup X] [Module ℝ X] [T2Space X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
theorem IsCompact.acHR {C U : Set X} (hC : Qh C)
    (hc : Convex ℝ C) (hi : (interior C).Nonempty) (hU : IsOpen U)
    (cW : frontier C ⊆ U) :
    ∃ D : Set X, Qh D ∧ Convex ℝ D ∧ (interior D).Nonempty ∧
      D ⊆ interior C ∧ Qh (C \ interior D) ∧ C \ interior D ⊆ U ∧
      (C \ interior D) ∩ D = frontier D ∧ (C \ interior D) ∪ D = C := by
  obtain ⟨D, hD, hDc, hDi, hDC, ad6⟩ := hC.rHE hc hi hU cW
  have fwS : D ⊆ C := hDC.trans interior_subset
  exact ⟨D, hD, hDc, hDi, hDC, hC.diff isOpen_interior, ad6,
    hD.isClosed.ac2g fwS, ac2h fwS⟩
end
section
open Set
variable {E ι : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem Convex.f6F
    {s : Set E} (hcv : Convex ℝ s) (hne : s.Nonempty)
    (A : ι → Qi ℝ E) (hcover : s ⊆ ⋃ i, (A i : Set E)) :
    ∃ i, s ⊆ A i := by
  classical
  by_contra h
  have hnot : ∀ i, ¬s ⊆ A i := not_exists.mp h
  obtain ⟨p, hp⟩ := hne
  let W := affineSpan ℝ s
  let p' : W := ⟨p, subset_affineSpan ℝ s hp⟩
  let : Nonempty W := ⟨p'⟩
  let e := (AffineIsometryEquiv.constVSub ℝ p').symm
  let f : W.direction →ᵃ[ℝ] E := W.subtype.comp e.toAffineEquiv.toAffineMap
  let B : ι → Qi ℝ W.direction := fun i => (A i).comap f
  have hB (i : ι) : B i ≠ ⊤ := by
    intro heq
    apply hnot i
    intro x hx
    let x' : W := ⟨x, subset_affineSpan ℝ s hx⟩
    have hmem : e.symm x' ∈ B i := by
      rw [heq]
      trivial
    change ((e (e.symm x') : W) : E) ∈ A i at hmem
    rw [AffineIsometryEquiv.apply_symm_apply] at hmem
    exact hmem
  have hU : (interior ((↑) ⁻¹' s : Set W)).Nonempty := by
    simpa only [_root_.intrinsicInterior, image_nonempty] using
      Set.Nonempty.intrinsicInterior hcv ⟨p, hp⟩
  have hU' : (interior (f ⁻¹' s)).Nonempty := by
    change (interior (e.toHomeomorph ⁻¹' ((↑) ⁻¹' s : Set W))).Nonempty
    rw [← e.toHomeomorph.preimage_interior]
    obtain ⟨x, hx⟩ := hU
    exact ⟨e.symm x, by simpa using hx⟩
  have hdense := AffineSubspace.eg1 B hB
  obtain ⟨x, hx, hxB⟩ := hdense.inter_open_nonempty _ isOpen_interior hU'
  have hxS : x ∈ f ⁻¹' s := interior_subset hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hxS)
  exact hxB (mem_iUnion.mpr ⟨i, hi⟩)
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qe ℝ E]
def aVZ (K : SimplicialComplex ℝ E) (s : Set E) :
    SimplicialComplex ℝ E where
  faces := {t | t ∈ K.faces ∧ convexHull ℝ (t : Set E) ⊆ frontier s}
  indep ht := K.indep ht.1
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, ?_⟩
    intro r hrt hr
    exact ⟨K.down_closed ht.1 hrt hr, (convexHull_mono hrt).trans ht.2⟩
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1
theorem a8i (K : SimplicialComplex ℝ E) (s : Set E)
    (hK : K.faces.Finite) : (K.aVZ s).faces.Finite :=
  hK.subset (fun _ ht => ht.1)
theorem a8j (K : SimplicialComplex ℝ E) {s : Set E}
    (hs : IsClosed s) (hcv : Convex ℝ s) (hne : (interior s).Nonempty)
    (oD : K.space = s) : (K.aVZ s).space = frontier s := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    exact ht.2 hxt
  · intro x hx
    obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hx.2
    have hle : ∀ y ∈ s, L y ≤ L x := by
      intro y hy
      apply le_on_closure (fun z hz => (hL z hz).le)
        L.continuous.continuousOn continuousOn_const
      rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne, hs.closure_eq]
      exact hy
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (oD.symm ▸ hs.frontier_subset hx)
    let A : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (L x) - L.toLinearMap.toAffineMap
    let r := t.filter (fun v => A v = 0)
    have hxr : x ∈ convexHull ℝ (r : Set E) := by
      have hr : (r : Set E) = (t : Set E) ∩ {v | A v = 0} := by
        ext v
        simp only [r, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      rw [hr]
      apply t.ciY A
      · intro v hv
        exact sub_nonneg.mpr (hle v (oD ▸ K.subset_space ht hv))
      · exact hxt
      · change L x - L x = 0
        exact sub_self _
    have hrne := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxr⟩)
    have hrK := K.down_closed ht (Finset.filter_subset _ _) hrne
    refine mem_space_iff.mpr ⟨r, ⟨hrK, ?_⟩, hxr⟩
    intro y hy
    have hAy : A y = 0 :=
      (AffineMap.eqOn_affineSpan (f := A) (g := AffineMap.const ℝ E 0)
        (fun v hv => (Finset.mem_filter.mp hv).2)) (convexHull_subset_affineSpan _ hy)
    have hyS : y ∈ s := oD ▸ K.convexHull_subset_space hrK hy
    refine ⟨subset_closure hyS, fun hyi => ?_⟩
    have hlt := hL y hyi
    change L x - L y = 0 at hAy
    linarith
end Geometry.SimplicialComplex
end
section
open Set
namespace IsLocallyInjective
theorem ac1r
    {V E : Type*} [Qc V] [Qe ℝ V]
    [Qa E] [T2Space E]
    {p : E → V} (hp : IsLocallyInjective p)
    {s t : Set V} (hs : Convex ℝ s) (ht : Convex ℝ t)
    (f : C(s, E)) (g : C(t, E))
    (hf : ∀ a, p (f a) = (a : V)) (hg : ∀ a, p (g a) = (a : V))
    (nZ : (range f ∩ range g).Nonempty) :
    (∀ a : (s ∩ t : Set V), f ⟨a, a.property.1⟩ = g ⟨a, a.property.2⟩) ∧
      range f ∩ range g = range (fun a : (s ∩ t : Set V) => f ⟨a, a.property.1⟩) := by
  let fs : (s ∩ t : Set V) → E := fun a => f ⟨a, a.property.1⟩
  let gt : (s ∩ t : Set V) → E := fun a => g ⟨a, a.property.2⟩
  have hfs : Qf fs := f.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hgt : Qf gt := g.continuous.comp (continuous_subtype_val.subtype_mk _)
  have jU (a : s) (b : t) (hab : f a = g b) : (a : V) = b :=
    (hf a).symm.trans ((congrArg p hab).trans (hg b))
  obtain ⟨y, ⟨a, hay⟩, ⟨b, hby⟩⟩ := nZ
  have hab : f a = g b := hay.trans hby.symm
  have he := jU a b hab
  let a0 : (s ∩ t : Set V) := ⟨a, a.property, he.symm ▸ b.property⟩
  have hbase : fs a0 = gt a0 := by
    have hb : (⟨(a : V), he.symm ▸ b.property⟩ : t) = b := Subtype.ext he
    change f a = g ⟨(a : V), he.symm ▸ b.property⟩
    rw [hb]
    exact hab
  let : PreconnectedSpace (s ∩ t : Set V) :=
    isPreconnected_iff_preconnectedSpace.mp (hs.inter ht).isPreconnected
  have r8 : p ∘ fs = p ∘ gt := by
    funext x
    exact (hf ⟨x, x.property.1⟩).trans (hg ⟨x, x.property.2⟩).symm
  have heq : fs = gt :=
    (T2Space.isSeparatedMap p).eq_of_comp_eq hp hfs hgt r8 a0 hbase
  refine ⟨fun x => congrFun heq x, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨u, huz⟩, ⟨v, hvz⟩⟩
    have huv := jU u v (huz.trans hvz.symm)
    exact ⟨⟨u, u.property, huv.symm ▸ v.property⟩, huz⟩
  · rintro ⟨x, hxz⟩
    refine ⟨⟨⟨x, x.property.1⟩, hxz⟩, ⟨⟨x, x.property.2⟩, ?_⟩⟩
    exact (congrFun heq x).symm.trans hxz
end IsLocallyInjective
end
section
open Set
open scoped BigOperators
namespace LinearMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rM6 (L : E →ₗ[ℝ] ℝ)
    {s : Set E} (hs : ∀ x ∈ s, 0 < 1 + L x) :
    ∀ x ∈ convexHull ℝ s, 0 < 1 + L x :=
  convexHull_min hs ((convex_Ioi (0 : ℝ)).affine_preimage
    (AffineMap.const ℝ E 1 + L.toAffineMap))
private theorem rM7 (L : E →ₗ[ℝ] ℝ)
    {s : Set E} (hs : ∀ x ∈ s, 0 < 1 + L x) :
    L.bNP '' convexHull ℝ s ⊆ convexHull ℝ (L.bNP '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  have hdx := L.rM6 hs x hx
  obtain ⟨ι, _, w, z, hw, ac1U, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let d := 1 + L (∑ i, w i • z i)
  have hd : 0 < d := hdx
  have ac1V : (∑ i, w i * (1 + L (z i))) = d := by
    simp only [d, mul_add, mul_one, Finset.sum_add_distrib, ac1U,
      map_sum, map_smul, smul_eq_mul]
  apply mem_convexHull_of_exists_fintype
    (fun i => w i * (1 + L (z i)) / d) (fun i => L.bNP (z i))
  · intro i
    exact div_nonneg (mul_nonneg (hw i) (hs (z i) (hz i)).le) hd.le
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, ac1V, mul_inv_cancel₀ hd.ne']
  · intro i
    exact mem_image_of_mem _ (hz i)
  · change (∑ i, (w i * (1 + L (z i)) / d) • L.bNP (z i)) =
      d⁻¹ • (∑ i, w i • z i)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [bNP, smul_smul, smul_smul]
    congr 1
    field_simp [(hs (z i) (hz i)).ne', hd.ne']
theorem acKw (L : E →ₗ[ℝ] ℝ)
    {s : Set E} (hs : ∀ x ∈ s, 0 < 1 + L x) :
    L.bNP '' convexHull ℝ s = convexHull ℝ (L.bNP '' s) := by
  apply Subset.antisymm (L.rM7 hs)
  have hneg : ∀ y ∈ L.bNP '' s, 0 < 1 + (-L) y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [L.rHz (hs x hx).ne']
    exact inv_pos.mpr (hs x hx)
  have himage : (-L).bNP '' (L.bNP '' s) = s := by
    rw [image_image]
    exact image_congr (fun x hx => L.rHA (hs x hx).ne') |>.trans
      (image_id s)
  intro y hy
  have hx := (-L).rM7 hneg
    (mem_image_of_mem (-L).bNP hy)
  rw [himage] at hx
  refine ⟨(-L).bNP y, hx, ?_⟩
  have hd := (-L).rM6 hneg y hy
  simpa only [neg_neg] using (-L).rHA hd.ne'
end LinearMap
end
section
open Set NormedSpace
namespace ConvexCone
section Algebra
variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [Qq 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
omit [Qq 𝕜] in
theorem e5N (s : Set E) : hull 𝕜 (convexHull 𝕜 s) = hull 𝕜 s := by
  apply le_antisymm
  · exact hull_min (convexHull_min subset_hull (hull 𝕜 s).convex)
  · exact hull_min ((subset_convexHull 𝕜 s).trans subset_hull)
theorem rM9 (s : Set E) (r : E → 𝕜) (hr : ∀ x ∈ s, 0 < r x) :
    hull 𝕜 ((fun x => r x • x) '' s) = hull 𝕜 s := by
  apply le_antisymm
  · apply hull_min
    rintro _ ⟨x, hx, rfl⟩
    exact (hull 𝕜 s).smul_mem (hr x hx) (subset_hull hx)
  · apply hull_min
    intro x hx
    have hmem : r x • x ∈ hull 𝕜 ((fun y => r y • y) '' s) :=
      subset_hull ⟨x, hx, rfl⟩
    have h := (hull 𝕜 ((fun y => r y • y) '' s)).smul_mem (inv_pos.mpr (hr x hx)) hmem
    rw [inv_smul_smul₀ (hr x hx).ne'] at h
    exact h
theorem rNa (s : Set E) : (0 : E) ∉ hull 𝕜 s ↔ 0 ∉ convexHull 𝕜 s := by
  constructor
  · intro h hzero
    apply h
    rw [← e5N s]
    exact subset_hull hzero
  · intro h hzero
    rw [← e5N s] at hzero
    obtain ⟨r, hr, y, hy, hry⟩ := (mem_hull_of_convex (convex_convexHull 𝕜 s)).mp hzero
    have hy0 : y = 0 := (smul_eq_zero.mp hry).resolve_left hr.ne'
    exact h (hy0 ▸ hy)
end Algebra
end ConvexCone
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem rNb {s : Set E}
    (hs : (0 : E) ∉ convexHull ℝ s) :
    NormedSpace.normalize '' convexHull ℝ s =
      Metric.sphere (0 : E) 1 ∩ (ConvexCone.hull ℝ s : Set E) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h => hs (h ▸ hx)
    refine ⟨by simpa [Metric.mem_sphere] using norm_normalize hx0, ?_⟩
    have hxc : x ∈ ConvexCone.hull ℝ s := by
      rw [← ConvexCone.e5N s]
      exact ConvexCone.subset_hull hx
    exact (ConvexCone.hull ℝ s).smul_mem (inv_pos.mpr (norm_pos_iff.mpr hx0)) hxc
  · rintro x ⟨eSe, dpp⟩
    rw [← ConvexCone.e5N s] at dpp
    obtain ⟨r, hr, y, hy, hry⟩ :=
      (ConvexCone.mem_hull_of_convex (convex_convexHull ℝ s)).mp dpp
    refine ⟨y, hy, ?_⟩
    calc
      NormedSpace.normalize y = NormedSpace.normalize (r • y) :=
        (normalize_smul_of_pos hr y).symm
      _ = NormedSpace.normalize x := congrArg NormedSpace.normalize hry
      _ = x := normalize_eq_self_of_norm_eq_one (by simpa [Metric.mem_sphere] using eSe)
theorem i3L {s : Set E} (hs : (0 : E) ∉ convexHull ℝ s)
    (r : E → ℝ) (hr : ∀ x ∈ s, 0 < r x) :
    NormedSpace.normalize '' convexHull ℝ ((fun x => r x • x) '' s) =
      NormedSpace.normalize '' convexHull ℝ s := by
  have hs' : (0 : E) ∉ convexHull ℝ ((fun x => r x • x) '' s) := by
    rw [← ConvexCone.rNa, ConvexCone.rM9 s r hr]
    exact (ConvexCone.rNa s).mpr hs
  rw [rNb hs',
    rNb hs, ConvexCone.rM9 s r hr]
end
section
open Set NormedSpace
namespace Complex
theorem acZB {theta : ℝ} (lX : theta ∈ Ioo (0 : ℝ) Real.pi) :
    Qs ℝ ((↑) : ↥({(1 : ℂ), (Circle.exp theta : ℂ)} : Set ℂ) → ℂ) := by
  change LinearIndepOn ℝ id {(1 : ℂ), (Circle.exp theta : ℂ)}
  apply linearIndepOn_id_pair one_ne_zero
  intro a ha
  have hi := congrArg Complex.im ha
  have hsin := Real.sin_pos_of_pos_of_lt_pi lX.1 lX.2
  simp only [smul_im, one_im, smul_zero, Circle.coe_exp, exp_ofReal_mul_I_im] at hi
  linarith
theorem acZC (theta : ℝ) (z : ℂ) :
    ((Circle.exp (-theta) : ℂ) * z).im = ‖z‖ * Real.sin (z.arg - theta) := by
  calc
    ((Circle.exp (-theta) : ℂ) * z).im = Real.cos theta * z.im - Real.sin theta * z.re := by
      simp only [mul_im, Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg]
      ring
    _ = ‖z‖ * Real.sin (z.arg - theta) := by
      rw [← norm_mul_sin_arg z, ← norm_mul_cos_arg z, Real.sin_sub]
      ring
theorem acZD {theta : ℝ} (lX : theta ∈ Ioo (0 : ℝ) Real.pi)
    {z : ℂ} (hz : z ≠ 0) (him : 0 ≤ z.im)
    (alH : ((Circle.exp (-theta) : ℂ) * z).im ≤ 0) : z.arg ∈ Icc (0 : ℝ) theta := by
  refine ⟨arg_nonneg_iff.mpr him, ?_⟩
  rw [acZC] at alH
  by_contra hle
  have acZE : theta < z.arg := lt_of_not_ge hle
  have hsin : 0 < Real.sin (z.arg - theta) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr acZE) (by
      have harg := arg_le_pi z
      linarith [lX.1])
  exact (not_lt_of_ge alH) (mul_pos (norm_pos_iff.mpr hz) hsin)
theorem kvL {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) :
    segment ℝ (1 : ℂ) (Circle.exp theta) ⊆ slitPlane := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simp [hb0, ha1, mem_slitPlane_iff]
  · apply Or.inr
    have hsin := Real.sin_pos_of_pos_of_lt_pi lX.1 lX.2
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    simpa only [add_im, smul_im, one_im, smul_zero, zero_add, Circle.coe_exp,
      exp_ofReal_mul_I_im, smul_eq_mul, mul_zero] using (mul_pos hbpos hsin).ne'
theorem rMq {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) {z : ℂ}
    (hz : z ∈ segment ℝ (1 : ℂ) (Circle.exp theta)) : z.arg ∈ Icc (0 : ℝ) theta := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (kvL lX hz)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  apply acZD lX hz0
  · simpa only [add_im, smul_im, one_im, smul_zero, zero_add, Circle.coe_exp,
      exp_ofReal_mul_I_im, smul_eq_mul, mul_zero] using
      mul_nonneg hb (Real.sin_nonneg_of_nonneg_of_le_pi lX.1.le lX.2.le)
  · have he : ((Circle.exp (-theta) : ℂ) *
        (a • (1 : ℂ) + b • (Circle.exp theta : ℂ))).im = -a * Real.sin theta := by
      simp only [mul_im, add_im, smul_im, one_im, add_re, smul_re, one_re, smul_eq_mul,
        Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (Real.sin_nonneg_of_nonneg_of_le_pi lX.1.le lX.2.le)
theorem acZF {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) :
    Complex.arg '' segment ℝ (1 : ℂ) (Circle.exp theta) = Icc (0 : ℝ) theta := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact rMq lX hz
  · intro phi jw
    let f : ℝ → ℂ := fun t => (1 - t) • (1 : ℂ) + t • (Circle.exp theta : ℂ)
    have rMr : MapsTo f (Icc (0 : ℝ) 1) (segment ℝ (1 : ℂ) (Circle.exp theta)) := by
      intro t ht
      exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
    have hf : Continuous f := by fun_prop
    have harg : Qg (Complex.arg ∘ f) (Icc (0 : ℝ) 1) :=
      continuousOn_arg.comp hf.continuousOn
        (fun t ht => kvL lX (rMr ht))
    have rP : phi ∈ Icc ((Complex.arg ∘ f) 0) ((Complex.arg ∘ f) 1) := by
      simpa only [Function.comp_apply, f, sub_zero, one_smul, zero_smul, add_zero, arg_one,
        sub_self, zero_add, Circle.arg_exp (by linarith [Real.pi_pos, lX.1]) lX.2.le]
        using jw
    obtain ⟨t, ht, htf⟩ := intermediate_value_Icc zero_le_one harg rP
    exact ⟨f t, rMr ht, htf⟩
theorem rMs {z : ℂ} (hz : z ≠ 0) :
    NormedSpace.normalize z = (Circle.exp z.arg : ℂ) := by
  have aA8 : ‖z‖ • (Circle.exp z.arg : ℂ) = z := by
    simpa only [Circle.coe_exp, real_smul] using norm_mul_exp_arg_mul_I z
  calc
    NormedSpace.normalize z = ‖z‖⁻¹ • (‖z‖ • (Circle.exp z.arg : ℂ)) :=
      congrArg (fun x : ℂ => ‖z‖⁻¹ • x) aA8.symm
    _ = (Circle.exp z.arg : ℂ) := inv_smul_smul₀ (norm_ne_zero_iff.mpr hz) _
theorem acZG {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) :
    NormedSpace.normalize '' segment ℝ (1 : ℂ) (Circle.exp theta) =
      (fun phi => (Circle.exp phi : ℂ)) '' Icc (0 : ℝ) theta := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.arg, rMq lX hz,
      (rMs
        (slitPlane_ne_zero (kvL lX hz))).symm⟩
  · rintro _ ⟨phi, jw, rfl⟩
    obtain ⟨z, hz, harg⟩ := (acZF lX).symm.subset jw
    refine ⟨z, hz, ?_⟩
    rw [rMs
      (slitPlane_ne_zero (kvL lX hz)), harg]
theorem acZH (a : Circle) (z : ℂ) :
    NormedSpace.normalize ((a : ℂ) * z) = (a : ℂ) * NormedSpace.normalize z := by
  simp only [NormedSpace.normalize, norm_mul, Circle.norm_coe, one_mul, mul_smul_comm]
theorem acZI (a b : ℝ) :
    (fun z : ℂ => (Circle.exp a : ℂ) * z) ''
      segment ℝ (1 : ℂ) (Circle.exp (b - a)) =
        segment ℝ (Circle.exp a : ℂ) (Circle.exp b) := by
  have h := image_segment ℝ (_root_.rotation (Circle.exp a)).toLinearEquiv.toAffineMap
    (1 : ℂ) (Circle.exp (b - a))
  change (fun z : ℂ => (Circle.exp a : ℂ) * z) '' _ =
    segment ℝ ((Circle.exp a : ℂ) * 1)
      ((Circle.exp a : ℂ) * (Circle.exp (b - a) : ℂ)) at h
  simpa only [mul_one, ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel] using h
theorem abTF {a b : ℝ} (hab : a < b) (hba : b - a < Real.pi) :
    Qs ℝ ((↑) : ↥({(Circle.exp a : ℂ), (Circle.exp b : ℂ)} : Set ℂ) → ℂ) := by
  change LinearIndepOn ℝ id ({(Circle.exp a : ℂ), (Circle.exp b : ℂ)} : Set ℂ)
  have h : LinearIndepOn ℝ id ({(1 : ℂ), (Circle.exp (b - a) : ℂ)} : Set ℂ) :=
    acZB ⟨sub_pos.mpr hab, hba⟩
  have hr := h.id_imageₛ (f := (_root_.rotation (Circle.exp a)).toLinearEquiv.toLinearMap)
    (_root_.rotation (Circle.exp a)).injective.injOn
  simpa only [image_pair, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    rotation_apply, mul_one, ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel] using hr
theorem koM {a b : ℝ} (hab : a < b)
    (hba : b - a < Real.pi) :
    NormedSpace.normalize '' segment ℝ (Circle.exp a : ℂ) (Circle.exp b) =
      (fun phi => (Circle.exp phi : ℂ)) '' Icc a b := by
  rw [← acZI a b, image_image]
  simp_rw [acZH]
  rw [← image_image, acZG ⟨sub_pos.mpr hab, hba⟩,
    image_image]
  simp only [← Circle.coe_mul, ← Circle.exp_add]
  apply Subset.antisymm
  · rintro _ ⟨phi, jw, rfl⟩
    exact ⟨a + phi, ⟨by linarith [jw.1], by linarith [jw.2]⟩, rfl⟩
  · rintro _ ⟨phi, jw, rfl⟩
    refine ⟨phi - a, ⟨sub_nonneg.mpr jw.1, sub_le_sub_right jw.2 a⟩, ?_⟩
    simp only [add_sub_cancel]
end Complex
end
section
open Set Metric
open scoped unitInterval
namespace Path
theorem acW9
    {E : Type*} [Qc E] [Qe ℝ E]
    {U : Set E} (hU : IsOpen U) {a b : U} (p : Path a b) :
    ∃ (n : ℕ) (t : Fin (n + 2) → unitInterval) (s : Fin (n + 1) → Set E),
      t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧ Monotone t ∧
      ∀ i, Convex ℝ (s i) ∧ s i ⊆ U ∧
        ∀ u, (p.subpath (t i.castSucc) (t i.succ) u : E) ∈ s i := by
  classical
  choose r hr hrU using fun u : unitInterval =>
    Metric.isOpen_iff.mp hU (p u : E) (p u).property
  let C : unitInterval → Set unitInterval :=
    fun u => (fun v => (p v : E)) ⁻¹' ball (p u : E) (r u)
  have hCo (u : unitInterval) : IsOpen (C u) :=
    isOpen_ball.preimage (continuous_subtype_val.comp p.continuous)
  have hCc : univ ⊆ ⋃ u, C u := by
    intro u _
    exact mem_iUnion.mpr ⟨u, mem_ball_self (hr u)⟩
  obtain ⟨T, hT0, hTm, ⟨n, hTn⟩, hTC⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hCo hCc
  choose j hj using hTC
  let t : Fin (n + 2) → unitInterval := fun i => T i.val
  let s : Fin (n + 1) → Set E := fun i => ball (p (j i.val) : E) (r (j i.val))
  refine ⟨n, t, s, hT0, hTn (n + 1) (by omega), ?_, ?_⟩
  · intro i k hik
    exact hTm hik
  · intro i
    refine ⟨convex_ball _ _, hrU (j i.val), ?_⟩
    intro u
    change (p (Icc.convexComb (T i.val) (T (i.val + 1)) u) : E) ∈ s i
    apply hj i.val
    rw [← uIcc_of_le (hTm (Nat.le_succ i.val)), ← Path.range_subpathAux]
    exact mem_range_self u
end Path
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
structure aqi (K L : SimplicialComplex ℝ E) : Prop where
  aaN : K.space = L.space
  bDU : ∀ s ∈ K.faces, ∃ t ∈ L.faces,
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)
theorem aqi.refl (K : SimplicialComplex ℝ E) : K.aqi K :=
  ⟨rfl, fun s hs => ⟨s, hs, Subset.rfl⟩⟩
theorem aqi.trans {K L N : SimplicialComplex ℝ E}
    (hKL : K.aqi L) (hLN : L.aqi N) : K.aqi N := by
  refine ⟨hKL.aaN.trans hLN.aaN, fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := hKL.bDU s hs
  obtain ⟨u, hu, htu⟩ := hLN.bDU t ht
  exact ⟨u, hu, hst.trans htu⟩
theorem aqi.a50 {K L : SimplicialComplex ℝ E}
    (hKL : K.aqi L) {f : E → F} (hf : L.n9 f) : K.n9 f :=
  hf.cVI hKL.bDU
end Geometry.SimplicialComplex
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem kuy
    {B T s : Set E} {upper A : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    {x : E} (hx : x ∈ B) (hpos : 0 < upper x)
    (kH : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 = x → 0 < (p : E × ℝ).2 → (C p : E) ∈ s) :
    x ∈ closure (s ∩ {y | 0 < A y}) := by
  let I := Icc (0 : ℝ) (upper x)
  let V : Set I := {z | 0 < (z : ℝ)}
  let z₀ : I := ⟨0, le_rfl, hpos.le⟩
  let P : I → {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} :=
    fun z => ⟨(x, z), hx, z.property⟩
  let f : I → E := fun z => C (P z)
  have hP : Qf P :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hf : Qf f := continuous_subtype_val.comp (C.continuous.comp hP)
  have hV : (Subtype.val : I → ℝ) '' V = Ioc 0 (upper x) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.property.2⟩
    · intro hz
      exact ⟨⟨z, hz.1.le, hz.2⟩, hz.1, rfl⟩
  have hz₀ : z₀ ∈ closure V := by
    rw [closure_subtype, hV, closure_Ioc hpos.ne]
    exact ⟨le_rfl, hpos.le⟩
  have hmap : MapsTo f V (s ∩ {y | 0 < A y}) := by
    intro z hz
    refine ⟨kH (P z) rfl hz, ?_⟩
    change 0 < A (C (P z))
    rw [ju]
    exact hz
  have hzero : f z₀ = x := acR (P z₀) rfl
  rw [← hzero]
  exact hf.continuousWithinAt.mem_closure hz₀ hmap
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem rJE
    {B T d b k R s₀ s₁ Y : Set E} {upper g A : E → ℝ} {q : E}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ T = b)
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (hcover : T ⊆ s₀ ∪ s₁)
    (hinter : s₀ ∩ s₁ ⊆ b) (aDA : b ⊆ {x | A x = 0})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ b → (C p : E) ∈ s₀)
    (H : E ≃ₜ E) (hfix : ∀ x ∈ R, H x = x)
    (hB : B = b ∪ k) (ayF : b ∩ k ⊆ {q}) (ajO : upper q = 0)
    (hgk : ∀ x ∈ k, g x = 0) {t c : ℝ} (hc : 0 < c) (f : E → E)
    (hfp : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ f x = H (C p))
    (F : ((T ∪ R) ∩ {x | A x = c} : Set E) ≃ₜ Y)
    (hFR : ∀ x : (R ∩ {x | A x = c} : Set E),
      (F ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : E) = x)
    (i4w : ∀ (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)})
        (_hb : (p : E × ℝ).1 ∈ b) (hz : (p : E × ℝ).2 = c),
      (F ⟨C p, ⟨Or.inl (C p).property, (ju p).trans hz⟩⟩ : E) ∈ H '' (s₀ ∪ d))
    (dJt : ∀ (x : E) (hxk : x ∈ k) (hxu : c ≤ upper x),
      ∃ z : ((T ∪ R) ∩ {x | A x = c} : Set E),
        (z : E) = C ⟨(x, c), hB.symm.subset (Or.inr hxk), hc.le, hxu⟩ ∧
        (F z : E) = f x) :
    ∀ y : ((T ∪ R) ∩ {x | A x = c} : Set E),
      (y : E) ∈ s₀ ↔ (F y : E) ∈ H '' (s₀ ∪ d) := by
  intro y
  rcases y.property.1 with hyT | hyR
  · let p := C.symm ⟨y, hyT⟩
    have hCp : (C p : E) = y := congrArg Subtype.val (C.apply_symm_apply _)
    have hpc : (p : E × ℝ).2 = c :=
      (ju p).symm.trans ((congrArg A hCp).trans y.property.2)
    rcases hB.subset p.property.1 with hpb | hpk
    · let z : ((T ∪ R) ∩ {x | A x = c} : Set E) :=
        ⟨C p, ⟨Or.inl (C p).property, (ju p).trans hpc⟩⟩
      have hzy : z = y := Subtype.ext hCp
      rw [← hzy]
      exact iff_of_true (aeG p hpb) (i4w p hpb hpc)
    · have aZf : c ≤ upper (p : E × ℝ).1 := hpc ▸ p.property.2.2
      have cMX : (p : E × ℝ).1 ∉ b := by
        intro hb
        have heq : (p : E × ℝ).1 = q := ayF ⟨hb, hpk⟩
        have hbad : c ≤ 0 := by simpa only [heq, ajO] using aZf
        exact (not_le_of_gt hc) hbad
      have hsrc : (p : E × ℝ).1 ∈
          {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)} := by
        refine ⟨p.property.1, ?_, aZf⟩
        rw [hgk _ hpk, mul_zero]
        exact hc.le
      obtain ⟨p', aVK, anH⟩ := hfp ⟨(p : E × ℝ).1, hsrc⟩
      have rJX : (p' : E × ℝ).1 ∉ b := by rwa [aVK]
      have nkV : (C p' : E) ∉ d := by
        intro hd
        have hCb : (C p' : E) ∈ b := hcap.subset ⟨hd, (C p').property⟩
        have hp0 : (p' : E × ℝ).2 = 0 := (ju p').symm.trans (aDA hCb)
        exact rJX ((acR p' hp0) ▸ hCb)
      have hnew : f (p : E × ℝ).1 ∈ H '' (s₀ ∪ d) ↔ (p : E × ℝ).1 ∈ s₀ := by
        rw [anH, H.injective.mem_set_image, mem_union, or_iff_left nkV]
        exact (C.fy7 ju acR hs₀ hs₁ hcover
          hinter aDA p' rJX).1.trans (by rw [aVK])
      obtain ⟨z, hz, hFz⟩ := dJt (p : E × ℝ).1 hpk aZf
      have hzy : z = y := by
        apply Subtype.ext
        refine hz.trans ((congrArg (fun p => (C p : E)) ?_).trans hCp)
        exact Subtype.ext (Prod.ext rfl hpc.symm)
      rw [hzy] at hFz
      rw [hFz]
      have hold := (C.fy7 ju acR hs₀ hs₁ hcover
        hinter aDA p cMX).1
      rw [hCp] at hold
      exact hold.trans hnew.symm
  · have hFy : (F y : E) = y := hFR ⟨y, hyR, y.property.2⟩
    have nkV : (y : E) ∉ d :=
      fun hy => hc.ne' (y.property.2.symm.trans (aiW hy))
    rw [hFy, ← hfix y hyR, H.injective.mem_set_image, mem_union, or_iff_left nkV,
      hfix y hyR]
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem acTr
    {B T s : Set E} {upper : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (hs : IsPreconnected s) (hsB : s ⊆ B) (hu : Qg upper s)
    (hpos : ∀ x ∈ s, 0 < upper x) :
    IsPreconnected ((fun p => (C p : E)) ''
      {p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} |
        (p : E × ℝ).1 ∈ s ∧ 0 < (p : E × ℝ).2}) := by
  let I := Ioc (0 : ℝ) 1
  let P : s × I → {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} :=
    fun z => ⟨((z.1 : E), (z.2 : ℝ) * upper z.1), hsB z.1.property,
      (mul_pos z.2.property.1 (hpos z.1 z.1.property)).le,
      mul_le_of_le_one_left (hpos z.1 z.1.property).le z.2.property.2⟩
  have huc : Qf (fun x : s => upper x) :=
    continuousOn_iff_continuous_domRestrict.mp hu
  have hP : Qf P :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).mul (huc.comp continuous_fst))).subtype_mk _
  let f : s × I → E := fun z => C (P z)
  have hf : Qf f := continuous_subtype_val.comp (C.continuous.comp hP)
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have himage : range f = (fun p => (C p : E)) ''
      {p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} |
        (p : E × ℝ).1 ∈ s ∧ 0 < (p : E × ℝ).2} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨P z, ⟨z.1.property, mul_pos z.2.property.1 (hpos z.1 z.1.property)⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      let x : s := ⟨(p : E × ℝ).1, hp.1⟩
      let z : I := ⟨(p : E × ℝ).2 / upper x,
        div_pos hp.2 (hpos x x.property), (div_le_one (hpos x x.property)).mpr p.property.2.2⟩
      refine ⟨(x, z), ?_⟩
      apply congrArg (fun p => (C p : E))
      apply Subtype.ext
      exact Prod.ext rfl (div_mul_cancel₀ _ (hpos x x.property).ne')
  rw [← himage]
  exact isPreconnected_range hf
theorem acTs
    {B T s s₀ s₁ : Set E} {upper A : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (hs : IsPreconnected s) (hsB : s ⊆ B) (hu : Qg upper s)
    (hpos : ∀ x ∈ s, 0 < upper x) (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (hcover : T ⊆ s₀ ∪ s₁) (hzero : s₀ ∩ s₁ ⊆ {x | A x = 0}) :
    (∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ s → 0 < (p : E × ℝ).2 → (C p : E) ∈ s₀ \ s₁) ∨
    (∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ s → 0 < (p : E × ℝ).2 → (C p : E) ∈ s₁ \ s₀) := by
  let S := (fun p => (C p : E)) ''
    {p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} |
      (p : E × ℝ).1 ∈ s ∧ 0 < (p : E × ℝ).2}
  have hS : IsPreconnected S := C.acTr hs hsB hu hpos
  have hSc : S ⊆ s₀ ∪ s₁ := by
    rintro y ⟨p, _, rfl⟩
    exact hcover (C p).property
  have hSn : S ∩ (s₀ ∩ s₁) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨p, hp, rfl⟩, hy⟩
    exact hp.2.ne' ((ju p).symm.trans (hzero hy))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS s₀ s₁ hs₀ hs₁ hSc hSn
    with h | h
  · left
    intro p hp ht
    have hm : (C p : E) ∈ S := ⟨p, ⟨hp, ht⟩, rfl⟩
    exact ⟨h hm, fun hy => (hSn.subset ⟨hm, h hm, hy⟩).elim⟩
  · right
    intro p hp ht
    have hm : (C p : E) ∈ S := ⟨p, ⟨hp, ht⟩, rfl⟩
    exact ⟨h hm, fun hy => (hSn.subset ⟨hm, hy, h hm⟩).elim⟩
end Homeomorph
end
section
open Set
namespace Geometry
variable {ι : Type*}
def ap1 (J : Finset ι) : Set (ι → ℝ) :=
  {x | ∀ i ∈ J, |x i| ≤ 1}
theorem fxK (J : Finset ι) : IsClosed (ap1 J) := by
  have he : ap1 J = ⋂ i ∈ J, {x : ι → ℝ | |x i| ≤ 1} := by
    ext x
    simp [ap1]
  rw [he]
  exact isClosed_biInter fun i _ => isClosed_le (continuous_apply i).abs continuous_const
theorem gXl (J : Finset ι) : Convex ℝ (ap1 J) := by
  have he : ap1 J = ⋂ i ∈ J, {x : ι → ℝ | |x i| ≤ 1} := by
    ext x
    simp [ap1]
  rw [he]
  apply convex_iInter
  intro i
  apply convex_iInter
  intro _
  simpa only [preimage, mem_Icc, LinearMap.proj_apply, ← abs_le] using
    (convex_Icc (-1 : ℝ) 1).linear_preimage (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
theorem acZS (J : Finset ι) {x : ι → ℝ}
    (hx : x ∈ ap1 J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x ∈ ap1 J := by
  intro i hi
  change |t * x i| ≤ 1
  rw [abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left (hx i hi) ht.1).trans (by simpa using ht.2)
theorem abRS [Fintype ι] (J : Finset ι) {x : ι → ℝ}
    (hx : x ∈ ap1 J) : NormedSpace.aU7 x ∈ ap1 J := by
  apply acZS J hx
  have hd : 0 < 1 + max 1 ‖x‖ := by positivity
  refine ⟨(div_pos (by norm_num) hd).le, (div_le_one hd).mpr ?_⟩
  have h := le_max_left (1 : ℝ) ‖x‖
  linarith
noncomputable def koH (J : Finset ι) : Finset ((ι → ℝ) →ᵃ[ℝ] ℝ) := by
  classical
  exact (J.image fun i => (LinearMap.proj i).toAffineMap - AffineMap.const ℝ (ι → ℝ) 1) ∪
    (J.image fun i => -(LinearMap.proj i).toAffineMap - AffineMap.const ℝ (ι → ℝ) 1)
theorem rmQ (J : Finset ι) (x : ι → ℝ) :
    x ∈ ap1 J ↔ ∀ A ∈ koH J, A x ≤ 0 := by
  classical
  constructor
  · intro hx A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      change x i - 1 ≤ 0
      exact sub_nonpos.mpr (abs_le.mp (hx i hi)).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      change -x i - 1 ≤ 0
      have h := (abs_le.mp (hx i hi)).1
      linarith
  · intro h i hi
    have hp := h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    have hn := h _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    change x i - 1 ≤ 0 at hp
    change -x i - 1 ≤ 0 at hn
    exact abs_le.mpr ⟨by linarith, by linarith⟩
end Geometry
end
section
open Set
private theorem rMI :
    Qj ℝ ![((-1 : ℝ), (1 : ℝ)), (0, 0), (1, 1)] := by
  let S : Qi ℝ (ℝ × ℝ) :=
    (affineSpan ℝ {(1 : ℝ)}).comap (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
  · norm_num
  · simp [S]
  · simp [S]
  · simp [S]
theorem AffineIndependent.acJ2 {a b c : ℝ × ℝ}
    (h : Qj ℝ ![a, b, c]) :
    ∃ e : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ), e a = (-1, 1) ∧ e b = (0, 0) ∧ e c = (1, 1) := by
  let B : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨![a, b, c], h,
    h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let C : AffineBasis (Fin 3) ℝ (ℝ × ℝ) :=
    ⟨![(-1, 1), (0, 0), (1, 1)], rMI,
      rMI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp [Module.finrank_prod])⟩
  obtain ⟨e, he⟩ := B.nlh C 1
  exact ⟨e.toContinuousAffineEquiv, he 0, he 1, he 2⟩
theorem acJ3 {q : ℝ × ℝ} (hq : |q.1| < 1) :
    q ∈ segment ℝ (-1, 1) (0, 0) ∪ segment ℝ (0, 0) (1, 1) ↔ q.2 = |q.1| := by
  rw [mem_union, bbn.ccR (by norm_num : (-1 : ℝ) ≠ 0),
    bbn.ccR (by norm_num : (0 : ℝ) ≠ 1)]
  have hx := abs_lt.mp hq
  norm_num [bbn.height, AffineMap.lineMap_apply_module', uIcc_of_le] at ⊢
  by_cases hneg : q.1 ≤ 0
  · rw [abs_of_nonpos hneg]
    constructor
    · rintro (h | h)
      · linarith [h.2]
      · have hz : q.1 = 0 := le_antisymm hneg h.1.1
        simpa only [hz, neg_zero] using h.2
    · intro h
      exact Or.inl ⟨⟨hx.1.le, hneg⟩, by linarith⟩
  · have hpos := lt_of_not_ge hneg
    rw [abs_of_nonneg hpos.le]
    constructor
    · rintro (h | h)
      · exact (hneg h.1.2).elim
      · exact h.2
    · intro h
      exact Or.inr ⟨⟨hpos.le, hx.2.le⟩, h⟩
end
section
open Set Filter
open scoped Topology NNReal
namespace HasStrictFDerivAt
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [Qc E] [Qe 𝕜 E]
  [Qc F] [Qe 𝕜 F] [CompleteSpace F]
theorem ac0b {C : Set E} {a : C}
    {f : E → F} {Q : E →L[𝕜] F} (hf : HasStrictFDerivAt f Q (a : E))
    {S : Set C} (hS : S ∈ 𝓝 a) {K : ℝ≥0}
    (hbound : ∀ x ∈ S, ∀ y ∈ S, ‖(x : E) - (y : E)‖ ≤ K * ‖Q x - Q y‖)
    (himage : Q a ∈ interior ((fun x : C => Q x) '' S))
    {V : Set C} (hV : V ∈ 𝓝 a) :
    ∃ e : Qd C F, a ∈ e.source ∧ e.source ⊆ S ∩ V ∧
      ∀ x ∈ e.source, e x = f x := by
  let : Nonempty C := ⟨a⟩
  let c : ℝ≥0 := (2 * (K + 1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have cQ : c * K < 1 := by
    change (2 * (K + 1))⁻¹ * K < 1
    rw [inv_mul_eq_div, div_lt_one (by positivity)]
    calc
      K < K + 1 := lt_add_one K
      _ ≤ (K + 1) + (K + 1) := le_add_of_nonneg_right zero_le
      _ = 2 * (K + 1) := by ring
  obtain ⟨W, hW, happ⟩ := hf.approximates_deriv_on_nhds (Or.inr hc)
  have eZa : (Subtype.val ⁻¹' W : Set C) ∈ 𝓝 a :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW
  have dOW : Qf (fun x : C => Q x) := Q.continuous.comp continuous_subtype_val
  have hdist : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ K * dist (Q x) (Q y) := by
    intro x hx y hy
    simpa only [Subtype.dist_eq, dist_eq_norm] using hbound x hx y hy
  obtain ⟨e, he, ha, b9E⟩ := dOW.acZU
    hS hdist himage (inter_mem hV eZa)
  let g : F → E := fun y => (e.symm y : E)
  have hgW : MapsTo g e.target W := fun y hy => (b9E (e.map_target hy)).2.2
  have hQg : ∀ y ∈ e.target, Q (g y) = y := by
    intro y hy
    simpa only [he] using e.right_inv hy
  have aUM : ∀ x ∈ e.target, ∀ y ∈ e.target, ‖g x - g y‖ ≤ K * ‖x - y‖ := by
    intro x hx y hy
    have h := hbound (e.symm x) (b9E (e.map_target hx)).1
      (e.symm y) (b9E (e.map_target hy)).1
    change ‖g x - g y‖ ≤ K * ‖Q (g x) - Q (g y)‖ at h
    rwa [hQg x hx, hQg y hy] at h
  have ac0C := happ.acPm g hgW hQg aUM
  let A := ContinuousLinearEquiv.refl 𝕜 F
  have hnorm : Subsingleton F ∨ c * K < ‖(A.symm : F →L[𝕜] F)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial F with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [A] using cQ)
  let d := ac0C.toOpenPartialHomeomorph (f' := A) (f ∘ g) e.target hnorm e.open_target
  refine ⟨e.trans d, ⟨ha, e.map_source ha⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨(b9E hx.1).1, (b9E hx.1).2.1⟩
  · intro x hx
    change f (e.symm (e x) : E) = f (x : E)
    rw [e.left_inv hx.1]
end HasStrictFDerivAt
end
section
open Set
namespace Set
variable {E : Type*}
theorem acM6 {S s T R : Set E} {A : E → ℝ} {β a b : ℝ}
    (hs : s ⊆ S) (abC : T ∪ R = S ∩ {x | A x ∈ Icc 0 β})
    (ha : 0 ≤ a) (hb : b ≤ β) :
    ((T ∩ s) ∪ (R ∩ s)) ∩ {x | A x ∈ Icc a b} =
      s ∩ {x | A x ∈ Icc a b} := by
  ext x
  constructor
  · rintro ⟨hx | hx, hxA⟩ <;> exact ⟨hx.2, hxA⟩
  · intro hx
    have h := (i3H hs abC
      ⟨ha.trans hx.2.1, hx.2.2.trans hb⟩).symm.subset ⟨hx.1, rfl⟩
    exact ⟨h.1, hx.2⟩
theorem acM7
    {S s d T R : Set E} {A : E → ℝ} {β a b : ℝ}
    (hs : s ⊆ S) (abC : T ∪ R = S ∩ {x | A x ∈ Icc 0 β})
    (f : E → E) (aD3 : ∀ x ∈ s, A x ≤ A (f x))
    (hneg : ∀ x ∈ s, A x < 0 → f x = x) (hR : ∀ x ∈ R, f x = x)
    (ha : 0 < a) (hb : b ≤ β) (hcap : ∀ x ∈ d, A (f x) < a) :
    (f '' (s ∪ d)) ∩ {x | A x ∈ Icc a b} =
      ((f '' (T ∩ s)) ∪ (R ∩ s)) ∩ {x | A x ∈ Icc a b} := by
  ext x
  constructor
  · intro hx
    have h := (gZZ hs abC f aD3 hneg hR
      ⟨ha.trans_le hx.2.1, hx.2.2.trans hb⟩).subset ⟨hx.1, rfl⟩
    refine ⟨?_, hx.2⟩
    rcases h.1 with h | h
    · obtain ⟨y, hyd | hyT, hyx⟩ := h
      · exact ((hyx ▸ hcap y hyd).not_ge hx.2.1).elim
      · exact Or.inl ⟨y, hyT, hyx⟩
    · exact Or.inr h
  · rintro ⟨hxT | hxR, hxA⟩
    · exact ⟨image_mono (inter_subset_right.trans subset_union_left) hxT, hxA⟩
    · exact ⟨⟨x, Or.inl hxR.2, hR x hxR.1⟩, hxA⟩
end Set
end
section
open Function Set unitInterval
namespace IsCoveringMap
variable {E X : Type*} [Qa E] [Qa X]
  {p : E → X} (hp : IsCoveringMap p)
theorem ac5i {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f)
    (d : C(E, E)) (hd : p ∘ d = p) (t : I) (e : E) :
    hp.cXl H (t, d e) = d (hp.cXl H (t, e)) := by
  let L := hp.cXl H
  have arf : (fun s : I => L (s, d e)) = fun s => d (L (s, e)) := by
    refine hp.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (d.continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
      ?_ 0 ?_
    · funext s
      change p (L (s, d e)) = p (d (L (s, e)))
      calc
        p (L (s, d e)) = H (s, p (d e)) := hp.e52 H s (d e)
        _ = H (s, p e) := congrArg (fun x => H (s, x)) (congrFun hd e)
        _ = p (L (s, e)) := (hp.e52 H s e).symm
        _ = p (d (L (s, e))) := (congrFun hd (L (s, e))).symm
    · rw [hp.gfJ, hp.gfJ]
  exact congrFun arf t
theorem kv6 {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) {e : E}
    (he : ∀ t, H (t, p e) = p e) (t : I) :
    hp.cXl H (t, e) = e := by
  have h := hp.const_of_comp (g := fun s : I => hp.cXl H (s, e))
    ((hp.cXl H).continuous.comp
      (continuous_id.prodMk continuous_const))
    (fun s s' => by
      simp only [e52, he]) t 0
  exact h.trans (hp.gfJ H e)
include hp in
theorem ac5j (g : X ≃ₜ X) (S : Set X)
    (H : (ContinuousMap.id X).HomotopyRel ⟨g, g.continuous⟩ S) :
    ∃ G : E ≃ₜ E,
      (∀ e, p (G e) = g (p e)) ∧
      (∀ e, p e ∈ S → G e = e) ∧
      (∀ (d : C(E, E)), p ∘ d = p → ∀ e, G (d e) = d (G e)) ∧
      Nonempty ((ContinuousMap.id E).HomotopyRel ⟨G, G.continuous⟩ (p ⁻¹' S)) := by
  obtain ⟨G, hG⟩ := hp.ac5k g H.toHomotopy
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [hG, hp.e52]
    exact H.apply_one _
  · intro e he
    rw [hG]
    exact hp.kv6 H.toHomotopy (fun t => H.eq_fst t he) 1
  · intro d hd e
    rw [hG, hG]
    exact hp.ac5i H.toHomotopy d hd 1 e
  · exact ⟨{ toContinuousMap := hp.cXl H.toHomotopy
             map_zero_left := hp.gfJ H.toHomotopy
             map_one_left := fun e => (hG e).symm
             prop' := fun t e he =>
               hp.kv6 H.toHomotopy (fun s => H.eq_fst s he) t }⟩
end IsCoveringMap
end
section
open Set
namespace PreAbstractSimplicialComplex
variable {V : Type*} [Qk V]
def i45 (A : PreAbstractSimplicialComplex V) (c : V → Bool) :
    SimpleGraph {e : Finset V | e ∈ A.faces ∧ e.cwz c} where
  Adj e f := e ≠ f ∧ ∃ t ∈ A.faces, t.card = 3 ∧ e.val ⊆ t ∧ f.val ⊆ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hcard, he, hf⟩ => ⟨hne.symm, t, ht, hcard, hf, he⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem qRl (A : PreAbstractSimplicialComplex V) (c : V → Bool)
    (k9 : ∀ e ∈ A.faces, e.cwz c →
      {t : Finset V | t ∈ A.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (e : {e : Finset V | e ∈ A.faces ∧ e.cwz c}) :
    ((A.i45 c).neighborSet e).ncard = 2 := by
  classical
  obtain ⟨t, u, htu, hset⟩ := Set.ncard_eq_two.mp
    (k9 e.val e.property.1 e.property.2)
  have ht : t ∈ A.faces ∧ t.card = 3 ∧ e.val ⊆ t := by
    change t ∈ {t : Finset V | t ∈ A.faces ∧ t.card = 3 ∧ e.val ⊆ t}
    rw [hset]
    exact mem_insert _ _
  have hu : u ∈ A.faces ∧ u.card = 3 ∧ e.val ⊆ u := by
    change u ∈ {t : Finset V | t ∈ A.faces ∧ t.card = 3 ∧ e.val ⊆ t}
    rw [hset]
    exact mem_insert_of_mem _ (mem_singleton _)
  obtain ⟨f, hf, i4P⟩ := e.property.2.i4L ht.2.1 ht.2.2
  obtain ⟨g, hg, ac4z⟩ := e.property.2.i4L hu.2.1 hu.2.2
  have hfA : f ∈ A.faces := (A.isRelLowerSet_faces ht.1).2 hf.2.1
    (Finset.card_pos.mp (by rw [hf.1.card]; decide))
  have hgA : g ∈ A.faces := (A.isRelLowerSet_faces hu.1).2 hg.2.1
    (Finset.card_pos.mp (by rw [hg.1.card]; decide))
  let f' : {e : Finset V | e ∈ A.faces ∧ e.cwz c} := ⟨f, hfA, hf.1⟩
  let g' : {e : Finset V | e ∈ A.faces ∧ e.cwz c} := ⟨g, hgA, hg.1⟩
  have hfg : f' ≠ g' := by
    intro heq
    have ac4A : f = g := congrArg Subtype.val heq
    have htf := Finset.gfe e.property.2.card hf.1.card ht.2.1
      ht.2.2 hf.2.1 hf.2.2.symm
    have hug := Finset.gfe e.property.2.card hg.1.card hu.2.1
      hu.2.2 hg.2.1 hg.2.2.symm
    exact htu (htf.symm.trans (ac4A ▸ hug))
  have hef : (A.i45 c).Adj e f' :=
    ⟨fun heq => hf.2.2 (congrArg Subtype.val heq).symm, t, ht.1, ht.2.1, ht.2.2, hf.2.1⟩
  have heg : (A.i45 c).Adj e g' :=
    ⟨fun heq => hg.2.2 (congrArg Subtype.val heq).symm, u, hu.1, hu.2.1, hu.2.2, hg.2.1⟩
  have ccA : (A.i45 c).neighborSet e = {f', g'} := by
    ext k
    constructor
    · rintro ⟨hne, w, hw, dgL, hew, hkw⟩
      have kv3 : w ∈ {t : Finset V | t ∈ A.faces ∧ t.card = 3 ∧ e.val ⊆ t} :=
        ⟨hw, dgL, hew⟩
      rw [hset] at kv3
      have cIE : k.val ≠ e.val := fun h => hne (Subtype.ext h.symm)
      rcases mem_insert_iff.mp kv3 with rfl | kv3
      · exact Or.inl (Subtype.ext (i4P k.val ⟨k.property.2, hkw, cIE⟩))
      · have hwU : w = u := mem_singleton_iff.mp kv3
        subst w
        exact Or.inr (Subtype.ext (ac4z k.val ⟨k.property.2, hkw, cIE⟩))
    · rintro (rfl | rfl)
      · exact hef
      · exact heg
  rw [ccA]
  exact ncard_pair hfg
end PreAbstractSimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace bbn
noncomputable def b8k (a : ℝ) (q : ℝ × ℝ) : ℤ :=
  if a ≤ q.1 then 1 else 0
noncomputable def ekw (a b q : ℝ × ℝ) : ℤ :=
  if q.2 < height a b q.1 then 1 else 0
noncomputable def b8l (a b q : ℝ × ℝ) : ℤ :=
  (b8k a.1 q - b8k b.1 q) * ekw a b q
theorem ac4w {a : ℝ} {q : ℝ × ℝ} (h : q.1 ≠ a) :
    ∀ᶠ z in 𝓝 q, b8k a z = b8k a q := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [continuous_fst.continuousAt.eventually_lt_const h] with z hz
    simp [b8k, not_le_of_gt h, not_le_of_gt hz]
  · filter_upwards [continuous_fst.continuousAt.eventually_const_lt h] with z hz
    simp [b8k, h.le, hz.le]
theorem ac4x {a b q : ℝ × ℝ} (h : q.2 ≠ height a b q.1) :
    ∀ᶠ z in 𝓝 q, ekw a b z = ekw a b q := by
  have hc := ((eA6 a b).comp continuous_fst).continuousAt (x := q)
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [continuous_snd.continuousAt.eventually_lt hc h] with z hz
    change z.2 < height a b z.1 at hz
    simp [ekw, h, hz]
  · filter_upwards [hc.eventually_lt continuous_snd.continuousAt h] with z hz
    change height a b z.1 < z.2 at hz
    simp [ekw, not_lt_of_ge h.le, not_lt_of_ge hz.le]
theorem rNV {a b q : ℝ × ℝ}
    (hab : a.1 ≠ b.1) (hq : q ∉ segment ℝ a b) :
    ∀ᶠ z in 𝓝 q, b8l a b z =
      (b8k a.1 z - b8k b.1 z) * ekw a b q := by
  by_cases heq : q.2 = height a b q.1
  · have hx : q.1 ∉ uIcc a.1 b.1 :=
      fun h => hq ((ccR hab).mpr ⟨h, heq⟩)
    have hout : q.1 < min a.1 b.1 ∨ max a.1 b.1 < q.1 := by
      simpa only [uIcc, mem_Icc, not_and_or, not_le] using hx
    rcases hout with h | h
    · filter_upwards [continuous_fst.continuousAt.eventually_lt_const h] with z hz
      have ha := hz.trans_le (min_le_left _ _)
      have hb := hz.trans_le (min_le_right _ _)
      simp [b8l, b8k, not_le_of_gt ha, not_le_of_gt hb]
    · filter_upwards [continuous_fst.continuousAt.eventually_const_lt h] with z hz
      have ha := (le_max_left _ _).trans hz.le
      have hb := (le_max_right _ _).trans hz.le
      simp [b8l, b8k, ha, hb]
  · filter_upwards [ac4x heq] with z hz
    simp only [b8l, hz]
end bbn
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem aJR.card (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : A.aJR e) : e.card = 2 := by
  classical
  obtain ⟨u, v, hu, hv, he⟩ := he
  have ac4v : e = {u, v} := by
    apply Finset.coe_injective
    simpa only [Finset.coe_pair] using he
  rw [ac4v]
  exact Finset.card_pair (fun h => by subst v; exact hu.not_gt hv)
noncomputable def bum (A : E →ᵃ[ℝ] ℝ) (e : Finset E)
    (he : A.aJR e) : E :=
  (aJR.existsUnique A he).exists.choose
theorem dix (A : E →ᵃ[ℝ] ℝ) (e : Finset E)
    (he : A.aJR e) :
    A.bum e he ∈ convexHull ℝ (e : Set E) ∧ A (A.bum e he) = 0 :=
  (aJR.existsUnique A he).exists.choose_spec
end AffineMap
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem ac4g (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) {e f : Finset E}
    (he : e ∈ K.faces) (hf : f ∈ K.faces) (bgi : e.card = 2) (kvG : f.card = 2)
    {x : E} (hxe : x ∈ convexHull ℝ (e : Set E))
    (hxf : x ∈ convexHull ℝ (f : Set E)) (hAx : A x = 0) : e = f := by
  classical
  by_contra hne
  have hx : x ∈ convexHull ℝ ((e ∩ f : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull he hf]
    exact ⟨hxe, hxf⟩
  have gfv : e ∩ f ≠ e := by
    intro hi
    have hef : e ⊆ f := hi ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hef (by omega))
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, gfv⟩)
  have hpos := (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)).card_pos
  have hcard : (e ∩ f).card = 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hve : v ∈ e := Finset.inter_subset_left (by rw [hv]; exact Finset.mem_singleton_self v)
  have hvK : v ∈ K.vertices := K.down_closed he (Finset.singleton_subset_iff.mpr hve)
    (Finset.singleton_nonempty v)
  rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
  exact hreg v hvK (hx ▸ hAx)
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
theorem dZ1 {X : Type*}
    [Qa X] (s : Set X) (e : s ≃ₜ Circle) (q : X) :
    IsConnected (s \ {q}) := by
  classical
  by_cases hq : q ∈ s
  · let x : s := ⟨q, hq⟩
    have hc := (Circle.kuf (e x)).image e.symm
      e.symm.continuous.continuousOn
    rw [e.symm.image_compl, image_singleton, e.symm_apply_apply] at hc
    have h := hc.image ((↑) : s → X) continuous_subtype_val.continuousOn
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective,
      Subtype.range_coe, image_singleton] at h
    exact h
  · rw [sdiff_singleton_eq_self hq]
    let : ConnectedSpace s := e.connectedSpace_iff.mpr inferInstance
    simpa only [image_univ, Subtype.range_coe] using
      (isConnected_univ : IsConnected (univ : Set s)).image
        ((↑) : s → X) continuous_subtype_val.continuousOn
end Set
end
section
namespace NormedSpace
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem acL3 (x y : E) :
    ‖aU7 x - aU7 y‖ ≤ 4 * ‖x - y‖ / (1 + max 1 ‖x‖) := by
  let a := 1 + max 1 ‖x‖
  let b := 1 + max 1 ‖y‖
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have fKp : ‖y‖ ≤ b := by
    have h := le_max_right (1 : ℝ) ‖y‖
    dsimp [b]
    linarith
  have hab : |b - a| ≤ ‖x - y‖ := by
    have h := abs_max_sub_max_le_max (1 : ℝ) ‖y‖ 1 ‖x‖
    have h' : |max 1 ‖y‖ - max 1 ‖x‖| ≤ ‖x - y‖ := h.trans
      (max_le (by simp) (by simpa only [abs_sub_comm] using abs_norm_sub_norm_le x y))
    simpa only [b, a, add_sub_add_left_eq_sub] using h'
  have hinv : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  have hterm : |a⁻¹ - b⁻¹| * ‖y‖ ≤ ‖x - y‖ / a := by
    rw [hinv, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hb]
    calc
      |b - a| / (a * b) * ‖y‖ ≤ |b - a| / (a * b) * b :=
        mul_le_mul_of_nonneg_left fKp (by positivity)
      _ = |b - a| / a := by field_simp
      _ ≤ ‖x - y‖ / a := div_le_div_of_nonneg_right hab ha.le
  have hbase : ‖a⁻¹ • x - b⁻¹ • y‖ ≤ 2 * ‖x - y‖ / a := by
    calc
      ‖a⁻¹ • x - b⁻¹ • y‖ = ‖a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y‖ := by
        congr 1
        module
      _ ≤ ‖a⁻¹ • (x - y)‖ + ‖(a⁻¹ - b⁻¹) • y‖ := norm_add_le _ _
      _ = a⁻¹ * ‖x - y‖ + |a⁻¹ - b⁻¹| * ‖y‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
      _ ≤ a⁻¹ * ‖x - y‖ + ‖x - y‖ / a := add_le_add le_rfl hterm
      _ = 2 * ‖x - y‖ / a := by ring
  have he : aU7 x - aU7 y =
      (2 : ℝ) • (a⁻¹ • x - b⁻¹ • y) := by
    simp only [aU7, smul_sub, smul_smul, div_eq_mul_inv, a, b]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * ‖a⁻¹ • x - b⁻¹ • y‖ ≤ 2 * (2 * ‖x - y‖ / a) :=
      mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = 4 * ‖x - y‖ / (1 + max 1 ‖x‖) := by dsimp [a]; ring
theorem acL4 (x : E) :
    2 / (1 + max 1 ‖x‖) ≤ 2 - ‖aU7 x‖ := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [max_eq_left hx, fwH hx]
    norm_num
    linarith
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hd : 0 < 1 + ‖x‖ := by positivity
    rw [max_eq_right hx1, gZ8 hx1, norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hd)]
    have he : 2 - 2 / (1 + ‖x‖) * ‖x‖ = 2 / (1 + ‖x‖) := by
      field_simp
      ring
    rw [he]
theorem rGi (x y : E) :
    ‖aU7 x - aU7 y‖ ≤
      2 * ‖x - y‖ * (2 - ‖aU7 x‖) := by
  calc
    ‖aU7 x - aU7 y‖ ≤
        4 * ‖x - y‖ / (1 + max 1 ‖x‖) := acL3 x y
    _ = 2 * ‖x - y‖ * (2 / (1 + max 1 ‖x‖)) := by ring
    _ ≤ 2 * ‖x - y‖ * (2 - ‖aU7 x‖) :=
      mul_le_mul_of_nonneg_left (acL4 x) (by positivity)
end NormedSpace
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qe ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → E}
theorem n9.rhA (hf : K.n9 f)
    (aus : ∀ s ∈ K.faces,
      (∀ x ∈ convexHull ℝ (s : Set E), ‖x‖ ≤ 1) ∨
      ∃ L : E →ₗ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (s : Set E), 1 ≤ L x ∧ ‖x‖ = L x)
    (hfix : ∀ v ∈ K.vertices, ‖v‖ ≤ 1 → f v = v) :
    ∀ x ∈ K.space, ‖x‖ ≤ 1 → f x = x := by
  intro x hx hxnorm
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  have aeu : (s : Set E) ⊆ K.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs
  have nT {T : Set E} (hTs : T ⊆ (s : Set E))
      (lZn : ∀ v ∈ T, ‖v‖ ≤ 1) (hxT : x ∈ convexHull ℝ T) : f x = x := by
    have hEq : EqOn a.toAffineMap (AffineMap.id ℝ E) T := by
      intro v hv
      exact (ha (subset_convexHull ℝ _ (hTs hv))).symm.trans
        (hfix v (aeu (hTs hv)) (lZn v hv))
    exact (ha hxs).trans (AffineMap.eqOn_affineSpan hEq (convexHull_subset_affineSpan _ hxT))
  rcases aus s hs with lP | ⟨L, hL⟩
  · exact nT Subset.rfl (fun v hv => lP v (subset_convexHull ℝ _ hv)) hxs
  · let A : E →ᵃ[ℝ] ℝ := L.toAffineMap - AffineMap.const ℝ E 1
    have hA (v : E) (hv : v ∈ s) : 0 ≤ A v :=
      sub_nonneg.mpr (hL v (subset_convexHull ℝ _ hv)).1
    have hAx : A x = 0 := by
      change L x - 1 = 0
      obtain ⟨hxL, he⟩ := hL x hxs
      linarith
    apply nT inter_subset_left _ (s.ciY A hA hxs hAx)
    intro v hv
    have he : L v - 1 = 0 := hv.2
    rw [(hL v (subset_convexHull ℝ _ hv.1)).2]
    linarith
end Geometry.SimplicialComplex
end
section
namespace Geometry
variable (E : Type*) [Qc E] [InnerProductSpace ℝ E]
@[ext] structure aLx where
  subspace : Submodule ℝ E
variable [FiniteDimensional ℝ E]
noncomputable instance aLx.instTopologicalSpace :
    Qa (aLx E) :=
  TopologicalSpace.induced (fun K : aLx E => K.subspace.starProjection)
    inferInstance
theorem aLx.rHU :
    Qf (fun K : aLx E => K.subspace.starProjection) :=
  continuous_induced_dom
variable {E}
theorem aLx.niC {X : Type*} [Qa X]
    {f : X → aLx E} :
    Qf f ↔ Qf (fun x => (f x).subspace.starProjection) :=
  continuous_induced_rng
end Geometry
end
section
namespace ContinuousLinearMap
variable {E F : Type*} [Qc E] [InnerProductSpace ℝ E]
  [Qc F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem njF (J : F →L[ℝ] E)
    (hJ : Function.Injective J) : ((adjoint J).comp J).IsInvertible := by
  have hker : ((adjoint J).comp J).ker = ⊥ := by
    rw [ker_adjoint_comp_self, LinearMap.ker_eq_bot.mpr hJ]
  have hinj : Function.Injective ((adjoint J).comp J) := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective ((adjoint J).comp J) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective ((adjoint J).comp J) hker
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
def cdF (J : F →L[ℝ] E) (P : E →L[ℝ] E) : F →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - P).comp J
noncomputable def eEZ (J : F →L[ℝ] E) (P : E →L[ℝ] E) : E →L[ℝ] F :=
  (((adjoint (cdF J P)).comp (cdF J P)).inverse.comp
    (adjoint (cdF J P))).comp (ContinuousLinearMap.id ℝ E - P)
omit [FiniteDimensional ℝ F] in
theorem njH (Q : E →L[ℝ] F) (J : F →L[ℝ] E)
    (hJ : Function.RightInverse J Q) :
    Function.Injective (cdF J Q.ker.starProjection) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  change J x - Q.ker.starProjection (J x) = 0 at hx
  have hmem : J x ∈ Q.ker := by
    rw [sub_eq_zero.mp hx]
    exact Q.ker.starProjection_apply_mem _
  have he : Q (J x) = 0 := hmem
  simpa only [hJ x] using he
theorem rHu (Q : E →L[ℝ] F) (J : F →L[ℝ] E)
    (hJ : Function.RightInverse J Q) :
    eEZ J Q.ker.starProjection = Q := by
  let P := Q.ker.starProjection
  let A := cdF J P
  have hA : Function.Injective A := Q.njH J hJ
  have hG := A.njF hA
  ext x
  have hmem : x - J (Q x) ∈ Q.ker := by
    change Q (x - J (Q x)) = 0
    rw [map_sub, hJ, sub_self]
  have hzero : (ContinuousLinearMap.id ℝ E - P) (x - J (Q x)) = 0 := by
    change (x - J (Q x)) - Q.ker.starProjection (x - J (Q x)) = 0
    rw [Q.ker.starProjection_eq_self_iff.mpr hmem, sub_self]
  have he : (ContinuousLinearMap.id ℝ E - P) x = A (Q x) := by
    change (ContinuousLinearMap.id ℝ E - P) x =
      (ContinuousLinearMap.id ℝ E - P) (J (Q x))
    exact sub_eq_zero.mp (by simpa only [map_sub] using hzero)
  change ((adjoint A).comp A).inverse ((adjoint A) ((ContinuousLinearMap.id ℝ E - P) x)) = Q x
  rw [he]
  exact hG.inverse_apply_self (Q x)
theorem acMv (J : F →L[ℝ] E) (P : E →L[ℝ] E)
    (hP : Function.Injective (cdF J P)) :
    Qp (eEZ J) P := by
  have hD : Qp (fun R : E →L[ℝ] E => ContinuousLinearMap.id ℝ E - R) P :=
    continuousAt_const.sub continuousAt_id
  have hA : Qp (cdF J) P := hD.clm_comp continuousAt_const
  have i33 : Qp (fun R => adjoint (cdF J R)) P :=
    adjoint.continuous.continuousAt.comp hA
  have hG : Qp (fun R => (adjoint (cdF J R)).comp
      (cdF J R)) P := i33.clm_comp hA
  have yQ : Qp (inverse : (F →L[ℝ] F) → F →L[ℝ] F)
      ((adjoint (cdF J P)).comp (cdF J P)) := by
    have hInv := (cdF J P).njF hP
    exact (hInv.contDiffAt_map_inverse (n := 0)).continuousAt
  have hi : Qp (fun R => ((adjoint (cdF J R)).comp
      (cdF J R)).inverse) P :=
    yQ.comp (f := fun R => (adjoint (cdF J R)).comp
      (cdF J R)) hG
  exact (hi.clm_comp i33).clm_comp hD
end ContinuousLinearMap
end
section
open Set Topology
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
theorem ni1 (K : SimplicialComplex ℝ E)
    (e : Qd E F) (hsource : K.space ⊆ e.source)
    (hind : ∀ s ∈ K.faces, Qj ℝ ((↑) : ↥(e '' (s : Set E)) → F))
    (aJQ : ∀ s ∈ K.faces,
      e '' convexHull ℝ (s : Set E) = convexHull ℝ (e '' (s : Set E)))
    (hK : ∀ x ∈ K.space, ∃ U ∈ 𝓝 x,
      {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite) :
    ∀ y ∈ (K.eEW e (e.injOn.mono hsource) hind aJQ).space, ∃ V ∈ 𝓝 y,
      {t : (K.eEW e (e.injOn.mono hsource) hind aJQ).faces |
        (convexHull ℝ (t.val : Set F) ∩ V).Nonempty}.Finite := by
  classical
  intro y hy
  rw [K.kt8] at hy
  obtain ⟨x, hxK, rfl⟩ := hy
  obtain ⟨U, hxU, hU⟩ := hK x hxK
  have hx := hsource hxK
  have hy := e.map_source hx
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.continuousAt_symm hy).preimage_mem_nhds (by simpa only [e.left_inv hx] using hxU)
  refine ⟨e.target ∩ e.symm ⁻¹' U,
    Filter.inter_mem (e.open_target.mem_nhds hy) hpre, ?_⟩
  have hfinite := hU.image (fun s : K.faces => s.val.image e)
  apply (hfinite.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
  intro t ht
  have cPq := (K.gZ1 e (e.injOn.mono hsource) hind aJQ).subset t.property
  obtain ⟨s, hs, he⟩ := cPq
  refine ⟨⟨s, hs⟩, ?_, he⟩
  obtain ⟨z, hzT, hzV⟩ := ht
  change s.image e = t.val at he
  rw [← he, Finset.coe_image, ← aJQ s hs] at hzT
  obtain ⟨w, hw, hwz⟩ := hzT
  refine ⟨w, hw, ?_⟩
  have c0c := hsource (K.convexHull_subset_space hs hw)
  simpa only [mem_preimage, ← hwz, e.left_inv c0c] using hzV.2
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
variable {X : Type*} [Qa X]
theorem Homeomorph.acLa
    {A : Set X} {a : X} (e : X ≃ₜ (ℝ × ℝ)) (ha : (e a).2 = 0)
    (hlocal : ∀ᶠ x in 𝓝 a, x ∈ A ↔ (e x).2 = 0) :
    ∃ U L R : Set X, IsOpen U ∧ a ∈ U ∧ IsPreconnected L ∧ IsPreconnected R ∧
      U \ A = L ∪ R ∧ A ∩ U ⊆ closure L ∧ A ∩ U ⊆ closure R := by
  have ht : ∀ᶠ y in 𝓝 (e a), e.symm y ∈ A ↔ y.2 = 0 := by
    have he : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
      simpa only [Homeomorph.symm_apply_apply] using e.symm.continuous.tendsto (e a)
    simpa only [Homeomorph.apply_symm_apply] using
      he.eventually hlocal
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht
  let J := Ioo ((e a).1 - δ) ((e a).1 + δ)
  let U := e ⁻¹' (J ×ˢ Ioo (-δ) δ)
  let L := e ⁻¹' (J ×ˢ Ioo (-δ) 0)
  let R := e ⁻¹' (J ×ˢ Ioo 0 δ)
  have oq (x : X) (hx : x ∈ U) : x ∈ A ↔ (e x).2 = 0 := by
    have hmem : e x ∈ Metric.ball (e a) δ := by
      rw [← Prod.eta (e a), ← ball_prod_same, Real.ball_eq_Ioo,
        Real.ball_eq_Ioo, ha, zero_sub, zero_add]
      exact hx
    simpa only [mem_ofPred_eq, Homeomorph.symm_apply_apply] using hball hmem
  have hleft : L ⊆ U := by
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans hδ⟩
  have hright : R ⊆ U := by
    intro x hx
    exact ⟨hx.1, (neg_lt_zero.mpr hδ).trans hx.2.1, hx.2.2⟩
  refine ⟨U, L, R, (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous, ?_,
    e.isPreconnected_preimage.mpr (isPreconnected_Ioo.prod isPreconnected_Ioo),
    e.isPreconnected_preimage.mpr (isPreconnected_Ioo.prod isPreconnected_Ioo), ?_, ?_, ?_⟩
  · change (e a).1 ∈ J ∧ (e a).2 ∈ Ioo (-δ) δ
    rw [ha]
    exact ⟨⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩, neg_lt_zero.mpr hδ, hδ⟩
  · ext x
    constructor
    · rintro ⟨hxU, hxA⟩
      have hne : (e x).2 ≠ 0 := fun h => hxA ((oq x hxU).mpr h)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inl ⟨hxU.1, hxU.2.1, hneg⟩
      · exact Or.inr ⟨hxU.1, hpos, hxU.2.2⟩
    · rintro (hxL | hxR)
      · exact ⟨hleft hxL, fun hxA => hxL.2.2.ne ((oq x (hleft hxL)).mp hxA)⟩
      · exact ⟨hright hxR, fun hxA => hxR.2.1.ne' ((oq x (hright hxR)).mp hxA)⟩
  · intro x hx
    have heq := (oq x hx.2).mp hx.1
    change x ∈ closure (e ⁻¹' (J ×ˢ Ioo (-δ) 0))
    rw [← e.preimage_closure]
    change e x ∈ closure (J ×ˢ Ioo (-δ) 0)
    rw [closure_prod_eq, closure_Ioo (neg_ne_zero.mpr hδ.ne')]
    exact ⟨subset_closure hx.2.1, by rw [heq]; exact ⟨neg_nonpos.mpr hδ.le, le_rfl⟩⟩
  · intro x hx
    have heq := (oq x hx.2).mp hx.1
    change x ∈ closure (e ⁻¹' (J ×ˢ Ioo 0 δ))
    rw [← e.preimage_closure]
    change e x ∈ closure (J ×ˢ Ioo 0 δ)
    rw [closure_prod_eq, closure_Ioo hδ.ne]
    exact ⟨subset_closure hx.2.1, by rw [heq]; exact ⟨le_rfl, hδ.le⟩⟩
theorem Set.acLb {A : Set X}
    (h : ∀ a ∈ A, ∃ e : X ≃ₜ (ℝ × ℝ), (e a).2 = 0 ∧
      ∀ᶠ x in 𝓝 a, x ∈ A ↔ (e x).2 = 0) : A.fy8 := by
  intro a ha
  obtain ⟨e, he, hlocal⟩ := h a ha
  exact e.acLa he hlocal
end
section
open scoped BigOperators
namespace Fin
variable {E G : Type*} [AddCommGroup G] {m n k : ℕ}
def i4e (w : E → E → G) (u : Fin (n + 1) → E) : G :=
  ∑ i : Fin n, w (u i.castSucc) (u i.succ)
theorem acNo (w : E → E → G)
    (hw : ∀ a b, w b a = -w a b) (u : Fin (n + 1) → E) :
    i4e w (fun i => u i.rev) = -i4e w u := by
  unfold i4e
  calc
    (∑ i : Fin n, w (u i.castSucc.rev) (u i.succ.rev)) =
        ∑ i : Fin n, -w (u i.rev.castSucc) (u i.rev.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rev_castSucc, rev_succ]
      exact hw _ _
    _ = -(∑ i : Fin n, w (u i.rev.castSucc) (u i.rev.succ)) :=
      Finset.sum_neg_distrib _
    _ = -(∑ i : Fin n, w (u i.castSucc) (u i.succ)) :=
      congrArg Neg.neg (Equiv.sum_comp revPerm
        (fun i : Fin n => w (u i.castSucc) (u i.succ)))
theorem nj1 (w : E → E → G)
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (last (m + 1)) = v 0)
    (hvu : v (last (n + 1)) = u 0) :
    ekt w (append (init u) (init v)) =
      i4e w u + i4e w v := by
  rw [rHY]
  have hu : snoc (init u) (init v 0) = u := by
    change snoc (init u) (v 0) = u
    rw [← huv, snoc_init_self]
  have hv : snoc (init v) (init u 0) = v := by
    change snoc (init v) (u 0) = v
    rw [← hvu, snoc_init_self]
  rw [hu, hv]
  rfl
theorem acNp (w : E → E → G)
    (hw : ∀ a b, w b a = -w a b)
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E) (p : Fin (k + 2) → E)
    (huv : u (last (m + 1)) = v 0)
    (hvu : v (last (n + 1)) = u 0)
    (hpu : p 0 = u 0) (hpv : p (last (k + 1)) = v 0) :
    ekt w (append (init u) (init v)) =
      ekt w (append (init u) (init (fun i => p i.rev))) +
        ekt w (append (init p) (init v)) := by
  have huP : u (last (m + 1)) = (fun i : Fin (k + 2) => p i.rev) 0 := by
    simpa only [rev_zero] using huv.trans hpv.symm
  have hPu : (fun i => p i.rev) (last (k + 1)) = u 0 := by
    simpa only [rev_last] using hpu
  rw [nj1 w u v huv hvu,
    nj1 w u (fun i => p i.rev) huP hPu,
    nj1 w p v hpv (hvu.trans hpu.symm),
    acNo w hw p]
  simp only [add_assoc, neg_add_cancel_left]
end Fin
end
section
open Set Filter
open scoped Topology
namespace bbn
theorem acLe {q a : ℝ × ℝ}
    (hqx : 0 < q.1) (hqy : 0 < q.2) (hqh : q.1 + q.2 = 1)
    (hah : a.1 + a.2 < 1) :
    ∃ r ∈ openSegment ℝ q a, 0 < r.1 ∧ 0 < r.2 ∧ r.1 + r.2 < 1 := by
  let f : ℝ → ℝ × ℝ := AffineMap.lineMap q a
  have hf : Qf f := by
    change Qf (fun t : ℝ => AffineMap.lineMap q a t)
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (f t).1 ∧ 0 < (f t).2 :=
    ((isOpen_lt continuous_const (continuous_fst.comp hf)).inter
      (isOpen_lt continuous_const (continuous_snd.comp hf))).mem_nhds
        (by
          change 0 < (f 0).1 ∧ 0 < (f 0).2
          simpa only [f, AffineMap.lineMap_apply_zero] using And.intro hqx hqy)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpos
  let t := min ε 1 / 2
  have ht : 0 < t := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have htε : t < ε := by dsimp [t]; linarith [min_le_left ε 1]
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right ε 1]
  have hp := hball (show t ∈ Metric.ball (0 : ℝ) ε by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htε)
  refine ⟨f t, lineMap_mem_openSegment ℝ q a ⟨ht, ht1⟩, hp.1, hp.2, ?_⟩
  dsimp [f]
  rw [AffineMap.lineMap_apply_module']
  change t * (a.1 - q.1) + q.1 + (t * (a.2 - q.2) + q.2) < 1
  nlinarith [mul_neg_of_pos_of_neg ht (sub_neg.mpr hah)]
theorem acLf {a b q : ℝ × ℝ}
    (hq : q ∈ openSegment ℝ a b) (hqx : 0 < q.1) (hqy : 0 < q.2)
    (hqh : q.1 + q.2 = 1)
    (aso : ∀ r ∈ segment ℝ a b, ¬ (0 < r.1 ∧ 0 < r.2 ∧ r.1 + r.2 < 1)) :
    a.1 + a.2 = 1 ∧ b.1 + b.2 = 1 := by
  have ce7 := openSegment_subset_segment ℝ a b hq
  have kui (r : ℝ × ℝ) (hr : r ∈ segment ℝ a b) : 1 ≤ r.1 + r.2 := by
    by_contra h
    obtain ⟨s, hs, diu⟩ := acLe hqx hqy hqh (lt_of_not_ge h)
    exact aso s ((convex_segment (𝕜 := ℝ) a b).segment_subset ce7 hr
      (openSegment_subset_segment ℝ q r hs)) diu
  have ha := kui a (left_mem_segment ℝ a b)
  have hb := kui b (right_mem_segment ℝ a b)
  obtain ⟨s, t, hs, ht, hst, hqeq⟩ := hq
  have hx := congrArg Prod.fst hqeq
  have hy := congrArg Prod.snd hqeq
  change s * a.1 + t * b.1 = q.1 at hx
  change s * a.2 + t * b.2 = q.2 at hy
  constructor
  · apply le_antisymm _ ha
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hb)]
  · apply le_antisymm _ hb
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr ha)]
end bbn
end
section
open Set Filter
open scoped Topology
namespace bbn
theorem acJl {a b q : ℝ × ℝ} (hab : a.1 ≠ b.1)
    (hq : q ∈ segment ℝ a b) (hqa : q ≠ a) (hqb : q ≠ b) :
    q.1 ∈ uIoo a.1 b.1 := by
  have hm := (ccR hab).mp hq
  have hqa' : q.1 ≠ a.1 := by
    intro heq
    apply hqa
    exact Prod.ext heq (by rw [hm.2, heq, rF8])
  have hqb' : q.1 ≠ b.1 := by
    intro heq
    apply hqb
    exact Prod.ext heq (by rw [hm.2, heq, rF9 hab])
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [uIcc_of_le hlt.le] at hm
    exact mem_uIoo_of_lt (lt_of_le_of_ne hm.1.1 hqa'.symm)
      (lt_of_le_of_ne hm.1.2 hqb')
  · rw [uIcc_of_ge hlt.le] at hm
    exact mem_uIoo_of_gt (lt_of_le_of_ne hm.1.1 hqb'.symm)
      (lt_of_le_of_ne hm.1.2 hqa')
theorem rGa {a b q : ℝ × ℝ} (hab : a.1 ≠ b.1)
    (hq : q ∈ segment ℝ a b) (hqa : q ≠ a) (hqb : q ≠ b) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e q).2 = 0 ∧
      ∀ᶠ x in 𝓝 q, x ∈ segment ℝ a b ↔ (e x).2 = 0 := by
  let e := Homeomorph.kt7 (height a b) (eA6 a b)
  have hzero (x : ℝ × ℝ) : (e x).2 = 0 ↔ x.2 = height a b x.1 :=
    Homeomorph.rGb _ _ x
  refine ⟨e, (hzero q).mpr ((ccR hab).mp hq).2, ?_⟩
  have hnhds : ∀ᶠ x in 𝓝 q, x.1 ∈ uIoo a.1 b.1 :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds
      (acJl hab hq hqa hqb)
  filter_upwards [hnhds] with x hx
  rw [ccR hab, hzero x]
  exact and_iff_right (uIoo_subset_uIcc_self hx)
theorem rGc {a b q : ℝ × ℝ}
    (hq : q ∈ segment ℝ a b) (hqa : q ≠ a) (hqb : q ≠ b) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e q).2 = 0 ∧
      ∀ᶠ x in 𝓝 q, x ∈ segment ℝ a b ↔ (e x).2 = 0 := by
  by_cases hab : a.1 = b.1
  · have hab' : a.2 ≠ b.2 := by
      intro heq
      have heq' : a = b := Prod.ext hab heq
      exact hqa (by simpa only [heq', segment_same, mem_singleton_iff] using hq)
    let f : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := AffineEquiv.prodComm ℝ ℝ ℝ
    let s : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.prodComm ℝ ℝ
    have hmap (x : ℝ × ℝ) : s x ∈ segment ℝ (s a) (s b) ↔ x ∈ segment ℝ a b := by
      change f x ∈ segment ℝ (f a) (f b) ↔ x ∈ segment ℝ a b
      have hf : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
        image_segment ℝ f.toAffineMap a b
      rw [← hf]
      exact f.injective.mem_set_image
    obtain ⟨e, he, hlocal⟩ := rGa hab'
      ((hmap q).mpr hq) (s.injective.ne hqa) (s.injective.ne hqb)
    refine ⟨s.trans e, he, ?_⟩
    filter_upwards [(s.continuous.tendsto q).eventually hlocal] with x hx
    exact (hmap x).symm.trans hx
  · exact rGa hab hq hqa hqb
end bbn
end
section
open Set Metric
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem Bornology.IsBounded.rdx
    {A : Set E} (hA : Bornology.IsBounded A) (hdim : 1 < Module.rank ℝ E) :
    ∃ x ∈ Aᶜ, ¬ Bornology.IsBounded (connectedComponentIn Aᶜ x) ∧
      ∀ y, connectedComponentIn Aᶜ y ≠ connectedComponentIn Aᶜ x →
        Bornology.IsBounded (connectedComponentIn Aᶜ y) := by
  let : Nontrivial E := rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hdim)
  obtain ⟨r, hAr⟩ := hA.subset_closedBall (0 : E)
  have hext := rIC (E := E) hdim r
  obtain ⟨x, hx⟩ := hext.nonempty
  have hsub : (closedBall (0 : E) r)ᶜ ⊆ Aᶜ := compl_subset_compl.mpr hAr
  have hcomp := hext.isPreconnected.subset_connectedComponentIn hx hsub
  have aFo : ¬ Bornology.IsBounded (closedBall (0 : E) r)ᶜ := by
    intro h
    apply NormedSpace.unbounded_univ ℝ E
    simpa only [union_compl_self] using (isBounded_closedBall (x := (0 : E)) (r := r)).union h
  refine ⟨x, hsub hx, fun h => aFo (h.subset hcomp), ?_⟩
  intro y hne
  apply (isBounded_closedBall (x := (0 : E)) (r := r)).subset
  intro q hq
  by_contra hqr
  have hqx := hcomp hqr
  exact hne ((connectedComponentIn_eq hq).trans (connectedComponentIn_eq hqx).symm)
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rGX (A : E →ᵃ[ℝ] ℝ)
    {q : E} (hq : A q = 0) (s : Set E) :
    convexHull ℝ (insert q s) ∩ {x | A x = 0} =
      convexHull ℝ (insert q (convexHull ℝ s ∩ {x | A x = 0})) := by
  by_cases hs : s.Nonempty
  · apply Subset.antisymm
    · rintro x ⟨hx, hAx⟩
      rw [convexHull_insert hs] at hx
      obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hx
      have haq : a = q := mem_singleton_iff.mp ha
      subst a
      rw [segment_eq_image_lineMap] at hxy
      obtain ⟨t, ht, rfl⟩ := hxy
      change A (lineMap q y t) = 0 at hAx
      have hz : t * A y = 0 := by
        simpa only [A.apply_lineMap, hq, lineMap_apply_ring', sub_zero, add_zero] using hAx
      rcases mul_eq_zero.mp hz with ht0 | hy0
      · subst t
        simpa only [lineMap_apply_zero] using
          (subset_convexHull ℝ _ (mem_insert q (convexHull ℝ s ∩ {x | A x = 0})))
      · exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (mem_insert _ _))
          (subset_convexHull ℝ _ (mem_insert_of_mem q
            (show y ∈ convexHull ℝ s ∩ {x | A x = 0} from ⟨hy, hy0⟩)))
          (lineMap_mem_segment ℝ q y ht)
    · apply convexHull_min
      · intro x hx
        rcases mem_insert_iff.mp hx with rfl | hx
        · exact ⟨subset_convexHull ℝ _ (mem_insert _ _), hq⟩
        · exact ⟨convexHull_mono (subset_insert q s) hx.1, hx.2⟩
      · exact (convex_convexHull ℝ _).inter ((convex_singleton (0 : ℝ)).affine_preimage A)
  · have hs0 : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    simp only [hs0, convexHull_empty, empty_inter, insert_empty_eq, convexHull_singleton]
    ext x
    constructor
    · exact fun hx => hx.1
    · rintro rfl
      exact ⟨mem_singleton _, hq⟩
end AffineMap
end
section
open Set Metric
namespace OpenPartialHomeomorph
theorem abBd
    {X E κ ν : Type*} [Qa X] [Qc E]
    [Qe ℝ E] [Finite κ]
    (B : κ → Qd X E) (src dst : κ → ν) (f : ν → X)
    (U : κ → Set X) (hU : ∀ k, IsOpen (U k))
    (hsrc : ∀ k, f (src k) ∈ (B k).source)
    (hdst : ∀ k, f (dst k) ∈ (B k).source)
    (u6 : ∀ k, segment ℝ (B k (f (src k))) (B k (f (dst k))) ⊆
      (B k).target ∩ (B k).symm ⁻¹' U k) :
    ∃ (O : ν → Set X) (V : κ → Set E),
      (∀ v, IsOpen (O v) ∧ f v ∈ O v) ∧
      (∀ k, IsOpen (V k) ∧ Convex ℝ (V k) ∧
        V k ⊆ (B k).target ∧ MapsTo (B k).symm (V k) (U k)) ∧
      ∀ g : ν → X, (∀ v, g v ∈ O v) → ∀ k,
        g (src k) ∈ (B k).source ∧ g (dst k) ∈ (B k).source ∧
        segment ℝ (B k (g (src k))) (B k (g (dst k))) ⊆ V k := by
  classical
  choose δ V hδ hVo hVc acW asj hleft hright using fun k =>
    ru6 ((B k).isOpen_inter_preimage_symm (hU k))
      (u6 k)
  let O : ν → Set X := fun v =>
    (⋂ k, if src k = v then
      (B k).source ∩ (B k) ⁻¹' ball (B k (f v)) (δ k) else univ) ∩
    (⋂ k, if dst k = v then
      (B k).source ∩ (B k) ⁻¹' ball (B k (f v)) (δ k) else univ)
  have hO (v : ν) : IsOpen (O v) ∧ f v ∈ O v := by
    constructor
    · apply IsOpen.inter <;> apply isOpen_iInter_of_finite <;> intro k
      · split_ifs
        · exact (B k).isOpen_inter_preimage isOpen_ball
        · exact isOpen_univ
      · split_ifs
        · exact (B k).isOpen_inter_preimage isOpen_ball
        · exact isOpen_univ
    · constructor <;> apply mem_iInter.mpr <;> intro k
      · split_ifs with h
        · exact ⟨h ▸ hsrc k, mem_ball_self (hδ k)⟩
        · exact mem_univ _
      · split_ifs with h
        · exact ⟨h ▸ hdst k, mem_ball_self (hδ k)⟩
        · exact mem_univ _
  refine ⟨O, V, hO, fun k => ⟨hVo k, hVc k,
    fun x hx => (asj k hx).1, fun x hx => (asj k hx).2⟩, ?_⟩
  intro g hg k
  have hs : g (src k) ∈ (B k).source ∩
      (B k) ⁻¹' ball (B k (f (src k))) (δ k) := by
    simpa only [ite_true] using mem_iInter.mp (hg (src k)).1 k
  have ht : g (dst k) ∈ (B k).source ∩
      (B k) ⁻¹' ball (B k (f (dst k))) (δ k) := by
    simpa only [ite_true] using mem_iInter.mp (hg (dst k)).2 k
  exact ⟨hs.1, ht.1, (hVc k).segment_subset (hleft k hs.2) (hright k ht.2)⟩
end OpenPartialHomeomorph
end
section
open Set Metric Geometry
namespace OpenPartialHomeomorph
variable {X E V : Type*} [Qa X]
  [Qc E] [Qe ℝ E]
  [Qc V] [Qe ℝ V]
theorem ac4s (B : Qd X V)
    (s : Finset E) (f : E → X) (A : E →ᴬ[ℝ] V) {Y : Set X} (hY : IsOpen Y)
    (hsource : MapsTo f (convexHull ℝ (s : Set E)) B.source)
    (jU : EqOn (B ∘ f) A (convexHull ℝ (s : Set E)))
    (hfY : MapsTo f (convexHull ℝ (s : Set E)) Y) :
    ∃ W : Set V, IsOpen W ∧ Convex ℝ W ∧ W ⊆ B.target ∧
      MapsTo B.symm W Y ∧ MapsTo A (convexHull ℝ (s : Set E)) W ∧
      MapsTo (B ∘ f) (convexHull ℝ (s : Set E)) W := by
  let C := A '' convexHull ℝ (s : Set E)
  have a1D : Qh C := (s.finite_toSet.isCompact_convexHull ℝ).image A.continuous
  have ncw : Convex ℝ C := (convex_convexHull ℝ _).affine_image A.toAffineMap
  have hCU : C ⊆ B.target ∩ B.symm ⁻¹' Y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← jU hx]
    exact ⟨B.map_source (hsource hx), by
      change B.symm (B (f x)) ∈ Y
      rw [B.left_inv (hsource hx)]
      exact hfY hx⟩
  obtain ⟨δ, hδ, hsub⟩ := a1D.exists_thickening_subset_open
    (B.isOpen_inter_preimage_symm hY) hCU
  have hCW : C ⊆ thickening δ C := self_subset_thickening hδ C
  refine ⟨thickening δ C, isOpen_thickening, ncw.thickening δ,
    fun _ hx => (hsub hx).1, fun _ hx => (hsub hx).2, ?_, ?_⟩
  · intro x hx
    exact hCW ⟨x, hx, rfl⟩
  · intro x hx
    rw [jU hx]
    exact hCW ⟨x, hx, rfl⟩
theorem abBs
    {α κ : Type*} [Finite α] [Qk E]
    (K : SimplicialComplex ℝ E) (f : E → X) {Y : Set X}
    (hY : IsOpen Y) (hfY : MapsTo f K.space Y)
    (s : α → K.faces) (B : α → Qd X V)
    (hsource : ∀ i, MapsTo f (convexHull ℝ ((s i).val : Set E)) (B i).source)
    (jU : ∀ i, ∃ A : E →ᴬ[ℝ] V,
      EqOn (B i ∘ f) A (convexHull ℝ ((s i).val : Set E)))
    (a b : κ → E) (u6 : ∀ k, {a k, b k} ∈ K.faces) :
    ∃ (W : α → Set V) (U : κ → Set X),
      (∀ i, IsOpen (W i) ∧ Convex ℝ (W i) ∧ W i ⊆ (B i).target ∧
        MapsTo (B i).symm (W i) Y ∧
        MapsTo (B i ∘ f) (convexHull ℝ ((s i).val : Set E)) (W i)) ∧
      (∀ k, IsOpen (U k) ∧ U k ⊆ Y ∧ MapsTo f (segment ℝ (a k) (b k)) (U k)) ∧
      ∀ k i, {a k, b k} ⊆ (s i).val → U k ⊆ (B i).source ∩ (B i) ⁻¹' W i := by
  classical
  choose A hA using jU
  choose W hWo hWc hWt hWY hAW hfW using fun i =>
    (B i).ac4s (s i).val f (A i) hY
      (hsource i) (hA i) (fun _ hx => hfY (K.convexHull_subset_space (s i).property hx))
  let U : κ → Set X := fun k => Y ∩ ⋂ i,
    if {a k, b k} ⊆ (s i).val then (B i).source ∩ (B i) ⁻¹' W i else univ
  have hinc (k : κ) (i : α) (hi : {a k, b k} ⊆ (s i).val) :
      U k ⊆ (B i).source ∩ (B i) ⁻¹' W i := by
    intro x hx
    simpa only [if_pos hi] using mem_iInter.mp hx.2 i
  refine ⟨W, U, fun i => ⟨hWo i, hWc i, hWt i, hWY i, hfW i⟩, ?_, hinc⟩
  intro k
  refine ⟨hY.inter (isOpen_iInter_of_finite fun i => ?_), inter_subset_left, ?_⟩
  · split_ifs
    · exact (B i).isOpen_inter_preimage (hWo i)
    · exact isOpen_univ
  · intro x hx
    have fbI : x ∈ convexHull ℝ (({a k, b k} : Finset E) : Set E) := by
      simpa only [Finset.coe_pair, convexHull_pair] using hx
    refine ⟨hfY (K.convexHull_subset_space (u6 k) fbI), mem_iInter.mpr ?_⟩
    intro i
    split_ifs with hi
    · have hxs : x ∈ convexHull ℝ ((s i).val : Set E) := convexHull_mono hi fbI
      exact ⟨hsource i hxs, hfW i hxs⟩
    · exact mem_univ _
end OpenPartialHomeomorph
end
section
namespace AbstractSimplicialComplex
variable {V : Type*} [Qk V]
def pZ (A : AbstractSimplicialComplex V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ {x, y} ∈ A.faces
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem ac4l (A : AbstractSimplicialComplex V)
    (hdim : ∀ s ∈ A.faces, s.card ≤ 2) (s : Finset V) :
    s ∈ A.faces ↔ (∃ x, s = {x}) ∨ ∃ x y, A.pZ.Adj x y ∧ s = {x, y} := by
  constructor
  · intro hs
    have hpos : 0 < s.card := Finset.card_pos.mpr (A.isRelLowerSet_faces hs).1
    have hle := hdim s hs
    by_cases hone : s.card = 1
    · exact Or.inl (Finset.card_eq_one.mp hone)
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
      exact Or.inr ⟨x, y, ⟨hxy, hs⟩, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩)
    · exact A.singleton_mem x
    · exact hxy.2
variable [Finite V]
theorem abTa (A : AbstractSimplicialComplex V)
    (hdim : ∀ s ∈ A.faces, s.card ≤ 2) (hc : A.pZ.Connected)
    (hdegree : ∀ v, (A.pZ.neighborSet v).ncard = 2) :
    ∃ (n : ℕ) (e : Fin (n + 3) ≃ V), ∀ s : Finset (Fin (n + 3)),
      s.map e.toEmbedding ∈ A.faces ↔ s.Nonempty ∧ ∃ i, s ⊆ {i, i + 1} := by
  obtain ⟨n, e, he⟩ := A.pZ.mX1 hc hdegree
  refine ⟨n, e, ?_⟩
  intro s
  constructor
  · intro hs
    have hne : s.Nonempty := Finset.map_nonempty.mp (A.isRelLowerSet_faces hs).1
    refine ⟨hne, ?_⟩
    rcases (A.ac4l hdim _).mp hs with
      ⟨x, hx⟩ | ⟨x, y, hxy, ac4m⟩
    · have hsx : s = {e.symm x} := by
        apply Finset.map_injective e.toEmbedding
        simpa only [Finset.map_singleton, Equiv.coe_toEmbedding, e.apply_symm_apply] using hx
      exact ⟨e.symm x, hsx ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
    · obtain ⟨i, hi⟩ := (he x y).mp hxy
      have hpair : ({x, y} : Finset V) = {e i, e (i + 1)} := by
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
      have hsi : s = {i, i + 1} := by
        apply Finset.map_injective e.toEmbedding
        simpa only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using
          ac4m.trans hpair
      exact ⟨i, hsi ▸ Finset.Subset.refl _⟩
  · rintro ⟨hne, i, hsi⟩
    have hi : A.pZ.Adj (e i) (e (i + 1)) :=
      (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    apply (A.isRelLowerSet_faces hi.2).2 _ (Finset.map_nonempty.mpr hne)
    simpa only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hsi : s.map e.toEmbedding ⊆
        ({i, i + 1} : Finset (Fin (n + 3))).map e.toEmbedding)
end AbstractSimplicialComplex
end
section
open Set
namespace SimpleGraph
variable {V : Type*}
theorem ConnectedComponent.co0 (G : SimpleGraph V)
    (C : G.ConnectedComponent) (v : C) :
    (C.toSimpleGraph.neighborSet v).ncard = (G.neighborSet v.val).ncard := by
  have he : Subtype.val '' C.toSimpleGraph.neighborSet v = G.neighborSet v.val := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hw
      exact ⟨⟨w, C.mem_supp_of_adj_mem_supp v.property hw⟩, hw, rfl⟩
  rw [← he, ncard_image_of_injective _ Subtype.val_injective]
end SimpleGraph
end
section
open Set
theorem ac3Z
    {V R : Type*} [Finite V] [LinearOrder R] [NoMaxOrder R]
    (A : V → R) (c : R) :
    ∃ d : R, c < d ∧ {x | A x ≤ c} = {x | A x < d} := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter (fun x => c < A x)
  by_cases hne : s.Nonempty
  · obtain ⟨v, hv, hmin⟩ := s.exists_min_image A hne
    have hcv : c < A v := (Finset.mem_filter.mp hv).2
    refine ⟨A v, hcv, ?_⟩
    ext x
    constructor
    · exact fun hx => (show A x ≤ c from hx).trans_lt hcv
    · intro hx
      change A x ≤ c
      by_contra h
      have hxs : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩
      exact (not_lt_of_ge (hmin x hxs)) hx
  · obtain ⟨d, hcd⟩ := exists_gt c
    refine ⟨d, hcd, ?_⟩
    ext x
    have hx : A x ≤ c := by
      by_contra h
      exact hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩⟩
    exact ⟨fun _ => hx.trans_lt hcd, fun _ => hx⟩
namespace SimpleGraph
variable {V R : Type*} [Finite V] [LinearOrder R] [NoMaxOrder R]
theorem rJO
    (G : SimpleGraph V) (A : V → R) (hA : Function.Injective A)
    (hsub : ∀ c, (G.induce {x | A x < c}).Preconnected)
    {p q : V} (hqp : A q < A p) :
    ∃ v : V, G.Adj p v ∧ A v < A p := by
  obtain ⟨d, hpd, hset⟩ := ac3Z A (A p)
  have hqd : A q < d := hqp.trans hpd
  have hne : (⟨p, hpd⟩ : {x | A x < d}) ≠ ⟨q, hqd⟩ := by
    intro h
    exact hqp.ne (congrArg A (congrArg Subtype.val h)).symm
  obtain ⟨v, hv⟩ := (hsub d ⟨p, hpd⟩ ⟨q, hqd⟩).nonempty_neighborSet_left hne
  have hvp : A (v : V) ≤ A p := hset.symm.subset v.property
  have hpv : G.Adj p v := hv
  exact ⟨v, hpv, lt_of_le_of_ne hvp (fun h => hpv.ne (hA h).symm)⟩
end SimpleGraph
end
section
open Set
namespace Function.Injective
variable {X : Type*} {f : X → X}
theorem fwc (hf : Injective f) {U : Set X}
    (hfix : EqOn f id Uᶜ) : f ⁻¹' U = U := by
  ext x
  change f x ∈ U ↔ x ∈ U
  by_cases hx : x ∈ U
  · refine ⟨fun _ => hx, fun _ => ?_⟩
    by_contra hfx
    have heq : f x = x := hf (hfix hfx)
    exact hfx (heq.symm ▸ hx)
  · rw [hfix hx]
    rfl
end Function.Injective
namespace OpenPartialHomeomorph
variable {M E : Type*} [Qa M] [Qa E]
theorem acTN
    (c : Qd M E) {U K : Set M}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U ∩ c.source)
    (h : (U ∩ c.source : Set M) ≃ₜ (U ∩ c.source : Set M))
    (hfix : ∀ x : (U ∩ c.source : Set M), (x : M) ∉ K → h x = x) :
    ∃ H : M ≃ₜ M,
      (∀ x : (U ∩ c.source : Set M), H x = (h x : M)) ∧
      EqOn (H : M → M) id Kᶜ ∧ H ⁻¹' U = U ∧
      (H.transOpenPartialHomeomorph c).source = c.source ∧
      (H.transOpenPartialHomeomorph c).target = c.target ∧
      (∀ x : (U ∩ c.source : Set M),
        H.transOpenPartialHomeomorph c x = c (h x)) ∧
      EqOn (H.transOpenPartialHomeomorph c : M → E) c Kᶜ := by
  let H := h.nkc (hU.inter c.open_source) hK hKU hfix
  have hlocal (x : (U ∩ c.source : Set M)) : H x = (h x : M) :=
    h.rIp (hU.inter c.open_source) hK hKU hfix x.property
  have nT : EqOn (H : M → M) id Kᶜ := fun _ hx =>
    h.acN7 (hU.inter c.open_source) hK hKU hfix hx
  have acTO : H ⁻¹' U = U := H.injective.fwc
    (fun _ hx => nT (fun hxK => hx (hKU hxK).1))
  have acTP : H ⁻¹' c.source = c.source := H.injective.fwc
    (fun _ hx => nT (fun hxK => hx (hKU hxK).2))
  refine ⟨H, hlocal, nT, acTO, acTP, rfl, ?_, ?_⟩
  · intro x
    change c (H x) = c (h x)
    rw [hlocal]
  · intro x hx
    change c (H x) = c x
    rw [nT hx]
    rfl
end OpenPartialHomeomorph
end
section
open Set
open scoped Topology
namespace Homeomorph
variable {E : Type*} [Qc E]
theorem acYQ (e : E ≃ₜ E) {R : ℝ}
    (he : ∀ x, R ≤ ‖x‖ → e x = x) {x : E} (hx : ‖x‖ ≤ R) : ‖e x‖ ≤ R := by
  by_contra hn
  have hfix : e (e x) = e x := he _ (le_of_lt (lt_of_not_ge hn))
  have hex : e x = x := e.injective hfix
  exact hn (by simpa only [hex] using hx)
theorem acYR (e : E ≃ₜ E) {R : ℝ} (hR : 0 ≤ R)
    (he : ∀ x, R ≤ ‖x‖ → e x = x) (x : E) : ‖e x - x‖ ≤ 2 * R := by
  by_cases hx : ‖x‖ ≤ R
  · calc
      ‖e x - x‖ ≤ ‖e x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (e.acYQ he hx) hx
      _ = 2 * R := by ring
  · rw [he _ (le_of_lt (lt_of_not_ge hx)), sub_self, norm_zero]
    exact mul_nonneg (by norm_num) hR
variable [Qe ℝ E]
theorem rMg (e : E ≃ₜ E) {R : ℝ}
    (he : ∀ x, R ≤ ‖x‖ → e x = x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : E} (hx : R ≤ ‖x‖) : e.buC t x = x := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have jg : ‖x‖ ≤ ‖t⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ htpos).mpr ht.2)
  rw [e.gdL ht0, he _ (hx.trans jg), smul_inv_smul₀ ht0]
noncomputable def acYS (e : E ≃ₜ E) {C : ℝ}
    (hC : ∀ x, ‖e x - x‖ ≤ C) :
    ContinuousMap.HomotopyWith (ContinuousMap.id E) ⟨e, e.continuous⟩
      (fun f => IsHomeomorph f) where
  toFun p := e.buC (p.1 : ℝ) p.2
  continuous_toFun := (e.acYT hC).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' t := (e.buC (t : ℝ)).isHomeomorph
noncomputable def rMf (e : E ≃ₜ E) {R : ℝ} (hR : 0 ≤ R)
    (he : ∀ x, R ≤ ‖x‖ → e x = x) :
    ContinuousMap.HomotopyWith (ContinuousMap.id E) ⟨e, e.continuous⟩
      (fun f => IsHomeomorph f ∧ ∀ x, R ≤ ‖x‖ → f x = x) where
  toHomotopy := (e.acYS (e.acYR hR he)).toHomotopy
  prop' t := ⟨(e.buC (t : ℝ)).isHomeomorph,
    fun _ hx => e.rMg he t.property hx⟩
end Homeomorph
end
section
open Set
open scoped ContDiff
namespace ContinuousAffineMap
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
def b3U (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F) (x0 : F)
    (z : F × (Q x0).ker) : E :=
  a z.1 + (z.2 : E) - a.contLinear (Q z.1 z.2)
theorem rFl (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 x : F) : a.b3U Q x0 (x, 0) = a x := by
  simp [b3U]
theorem rFq (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 : F) (hQ : ∀ x, Function.RightInverse a.contLinear (Q x))
    (z : F × (Q x0).ker) : a.b3U Q x0 z - a z.1 ∈ (Q z.1).ker := by
  change Q z.1 (a z.1 + (z.2 : E) - a.contLinear (Q z.1 z.2) - a z.1) = 0
  rw [map_sub, map_sub, map_add, hQ]
  abel
theorem acHv (a : F →ᴬ[ℝ] E) {Q : F → E →L[ℝ] F}
    {n : ℕ∞ω} (hQ : ContDiff ℝ n Q) (x0 : F) :
    ContDiff ℝ n (a.b3U Q x0) := by
  have hz : ContDiff ℝ n (fun z : F × (Q x0).ker => (z.2 : E)) :=
    (Q x0).ker.subtypeL.contDiff.comp contDiff_snd
  exact ((a.contDiff.comp contDiff_fst).add hz).sub
    (a.contLinear.contDiff.comp ((hQ.comp contDiff_fst).clm_apply hz))
end ContinuousAffineMap
end
section
open Set Filter Metric
open scoped Topology
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
theorem ContinuousOn.acHJ
    {Q : E → E →L[ℝ] F} {U : Set E} (hQ : Qg Q U)
    (hU : IsOpen U) {a : E} (ha : a ∈ U) (J : F →L[ℝ] E)
    (hJ : ∀ y ∈ U, Function.RightInverse J (Q y))
    (aSm : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, z - y ∈ (Q y).ker → Q z = Q y) :
    ∃ W : Set E, IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, a + J (Q y (y - a)) ∈ U ∧
        Q (a + J (Q y (y - a))) = Q y ∧
        a + J (Q y (y - a)) - y ∈ (Q y).ker := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a ha
  let f : E → F := fun y => Q y (y - a)
  let b : E → E := fun y => a + J (f y)
  have hf : Qg f (ball a r) :=
    (hQ.mono hball).clm_apply (continuous_id.sub continuous_const).continuousOn
  have hb : Qg b (ball a r) :=
    continuousOn_const.add (J.continuous.comp_continuousOn hf)
  let W := ball a r ∩ b ⁻¹' ball a r
  have hW : IsOpen W := hb.isOpen_inter_preimage isOpen_ball isOpen_ball
  have haW : a ∈ W := by
    simp [W, b, f, hr]
  refine ⟨W, hW, haW, fun y hy => hball hy.1, fun y hy => ?_⟩
  have hby : b y ∈ ball a r := hy.2
  have hker : b y - y ∈ (Q y).ker := by
    change Q y (a + J (Q y (y - a)) - y) = 0
    rw [map_sub, map_add, hJ y (hball hy.1), map_sub]
    abel
  refine ⟨hball hby, ?_, hker⟩
  exact (hQ.mono hball).rFi (convex_ball a r)
    (fun z hz => aSm z (hball hz)) hy.1 hby hker
namespace ContinuousLinearMap
variable [FiniteDimensional ℝ F]
theorem abS3 (Q R : E →L[ℝ] F) (J : F →L[ℝ] E)
    (hker : Q.ker = R.ker) (hJ : Function.RightInverse J R) :
    (Q.comp J).IsInvertible := by
  have hinj : Function.Injective (Q.comp J) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro z hz
    have hJz : J z ∈ Q.ker := hz
    rw [hker] at hJz
    have hz0 : R (J z) = 0 := hJz
    simpa only [hJ z, Submodule.mem_bot] using hz0
  have hsurj : Function.Surjective (Q.comp J) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (Q.comp J) (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
end ContinuousLinearMap
end
section
open Set
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qa F]
theorem ni4
    {S R Z : Set E} {R' : Set F} (H : R ≃ₜ R') (A : E → ℝ) (B : F → ℝ)
    (hA : Qf A) (ju : ∀ y : R, B (H y) = A y)
    {a b : ℝ} (hZ : IsClosed Z)
    (hcover : (R ∩ {y | A y ∈ Icc a b}) ∪ Z = S ∩ {y | A y ∈ Icc a b})
    (x : R) (hxZ : (x : E) ∉ Z) (ha : a < A x) (hb : A x < b)
    (hlo : (x : E) ∈ closure (S ∩ {y | A y < A x}))
    (hhi : (x : E) ∈ closure (S ∩ {y | A x < A y})) :
    (H x : F) ∈ closure (R' ∩ {y | B y < B (H x)}) ∧
      (H x : F) ∈ closure (R' ∩ {y | B (H x) < B y}) := by
  let U := {y : E | A y ∈ Ioo a b} ∩ Zᶜ
  have hU : IsOpen U := (isOpen_Ioo.preimage hA).inter hZ.isOpen_compl
  have hxU : (x : E) ∈ U := ⟨⟨ha, hb⟩, hxZ⟩
  have hlocal : S ∩ U ⊆ R := by
    intro y hy
    rcases hcover.symm.subset ⟨hy.1, ⟨hy.2.1.1.le, hy.2.1.2.le⟩⟩ with hyR | hyZ
    · exact hyR.1
    · exact (hy.2.2 hyZ).elim
  have arT {V : Set E} (hx : (x : E) ∈ closure (S ∩ V)) :
      (x : E) ∈ closure (R ∩ V) := by
    apply closure_mono _ (hU.inter_closure ⟨hxU, hx⟩)
    intro y hy
    exact ⟨hlocal ⟨hy.2.1, hy.1⟩, hy.2.2⟩
  exact H.acQo A B ju x
    (arT hlo) (arT hhi)
end Homeomorph
end
section
open Set Filter
open scoped Topology
theorem Set.Finite.acQ6
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : s.Finite) (A : E →ᵃ[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : E →ₗ[ℝ] ℝ) (δ : ℝ), δ ∈ Ioo 0 ε ∧ InjOn B s ∧
      ∀ t ∈ Ioo (0 : ℝ) δ,
        InjOn (A + t • B.toAffineMap) s ∧
        ∀ x ∈ s, ∀ y ∈ s, A x < A y →
          (A + t • B.toAffineMap) x < (A + t • B.toAffineMap) y := by
  obtain ⟨B, hB⟩ := hs.m6x (K := ℝ)
  have iJ : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ s, ∀ y ∈ s,
      A x < A y → A x + t * B x < A y + t * B y := by
    apply hs.eventually_all.mpr
    intro x hx
    apply hs.eventually_all.mpr
    intro y hy
    by_cases hxy : A x < A y
    · have iGg : ContinuousAt (fun t : ℝ => A x + t * B x) 0 := by fun_prop
      have acQ7 : ContinuousAt (fun t : ℝ => A y + t * B y) 0 := by fun_prop
      filter_upwards [iGg.eventually_lt acQ7 (by simpa only [zero_mul, add_zero] using hxy)]
        with t ht
      exact fun _ => ht
    · exact Eventually.of_forall fun _ h => (hxy h).elim
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp iJ
  let δ := min ε η / 2
  have hδ : δ ∈ Ioo (0 : ℝ) ε := by
    dsimp only [δ]
    constructor
    · exact half_pos (lt_min hε hη)
    · exact (half_lt_self (lt_min hε hη)).trans_le (min_le_left _ _)
  refine ⟨B, δ, hδ, hB, ?_⟩
  intro t ht
  have htη : t < η := ht.2.trans_le ((half_le_self (le_of_lt (lt_min hε hη))).trans
    (min_le_right _ _))
  have hstrict : ∀ x ∈ s, ∀ y ∈ s, A x < A y →
      (A + t • B.toAffineMap) x < (A + t • B.toAffineMap) y := by
    intro x hx y hy hxy
    change A x + t * B x < A y + t * B y
    have bxE : t ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
      exact htη
    exact hball bxE x hx y hy hxy
  refine ⟨?_, hstrict⟩
  intro x hx y hy heq
  rcases lt_trichotomy (A x) (A y) with hxy | hxy | hxy
  · exact (ne_of_lt (hstrict x hx y hy hxy) heq).elim
  · apply hB hx hy
    have heq' : A x + t * B x = A y + t * B y := heq
    rw [hxy] at heq'
    exact (mul_left_cancel₀ ht.1.ne') (add_left_cancel heq')
  · exact (ne_of_lt (hstrict y hy x hx hxy) heq.symm).elim
end
section
open Set
namespace Finset
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem kuZ
    (s : Finset E) (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A (s : Set E))
    {v x : E} (hv : v ∈ s) (hmin : ∀ w ∈ s, A v ≤ A w)
    (hx : x ∈ convexHull ℝ (s : Set E)) (hAx : A x = A v) : x = v := by
  let B := A - AffineMap.const ℝ E (A v)
  have hB : ∀ w ∈ s, 0 ≤ B w := fun w hw => sub_nonneg.mpr (hmin w hw)
  have hxB : B x = 0 := sub_eq_zero.mpr hAx
  have hzero := s.ciY B hB hx hxB
  have af9 : (s : Set E) ∩ {w | B w = 0} ⊆ {v} := by
    intro w hw
    exact hA hw.1 hv (sub_eq_zero.mp hw.2)
  have h := convexHull_mono af9 hzero
  simpa only [convexHull_singleton, mem_singleton_iff] using h
theorem acQz
    (s : Finset E) (hs : s.Nonempty) (A : E →ᵃ[ℝ] ℝ)
    (hA : InjOn A (s : Set E)) {x y : E}
    (hx : x ∈ convexHull ℝ (s : Set E))
    (hy : y ∈ convexHull ℝ (s : Set E)) (hxy : x ≠ y) (hAy : A y = A x) :
    x ∈ closure (convexHull ℝ (s : Set E) ∩ {z | A z < A x}) ∧
      x ∈ closure (convexHull ℝ (s : Set E) ∩ {z | A x < A z}) := by
  obtain ⟨v, hv, hmin⟩ := s.exists_min_image A hs
  obtain ⟨w, hw, hmax⟩ := s.exists_max_image A hs
  have hlo : A v ≤ A x :=
    convexHull_min (fun z hz => hmin z hz) ((convex_Ici (A v)).affine_preimage A) hx
  have hhi : A x ≤ A w :=
    convexHull_min (fun z hz => hmax z hz) ((convex_Iic (A w)).affine_preimage A) hx
  have nW : A v < A x := by
    apply lt_of_le_of_ne hlo
    intro heq
    have hxv := s.kuZ A hA hv hmin hx heq.symm
    have hyv := s.kuZ A hA hv hmin hy
      (hAy.trans heq.symm)
    exact hxy (hxv.trans hyv.symm)
  have hneg : InjOn (-A) (s : Set E) := by
    intro u hu v hv huv
    exact hA hu hv (neg_injective huv)
  have tW : A x < A w := by
    apply lt_of_le_of_ne hhi
    intro heq
    have rJy : ∀ z ∈ s, (-A) w ≤ (-A) z :=
      fun z hz => neg_le_neg (hmax z hz)
    have hxw := s.kuZ (-A) hneg hw rJy
      hx (congrArg Neg.neg heq)
    have hyw := s.kuZ (-A) hneg hw rJy
      hy (congrArg Neg.neg (hAy.trans heq))
    exact hxy (hxw.trans hyw.symm)
  exact ⟨(convex_convexHull ℝ _).egv A hx
      (subset_convexHull ℝ _ hv) nW,
    (convex_convexHull ℝ _).eB0 A hx
      (subset_convexHull ℝ _ hw) tW⟩
end Finset
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem rIz
    {S s s' d : Set E} (H : E ≃ₜ E) (A : E → ℝ) (hA : Qf A)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {y | A y = 0})
    (hfix : ∀ y ∈ s, A y < 0 → H y = y)
    {x : E} (hxs : x ∈ s) (hxA : A x < 0)
    (hlo : x ∈ closure (S ∩ {y | A y < A x}))
    (hhi : x ∈ closure (S ∩ {y | A x < A y})) :
    x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  have hxnot : x ∉ s' := fun hx => hxA.ne (j8 ⟨hxs, hx⟩)
  let U := {y | A y < 0} ∩ s'ᶜ
  have hU : IsOpen U := (isOpen_lt hA continuous_const).inter hs'.isOpen_compl
  have hxU : x ∈ U := ⟨hxA, hxnot⟩
  have hlocal {V : Set E} (hx : x ∈ closure (S ∩ V)) :
      x ∈ closure ((H '' (s ∪ d)) ∩ V) := by
    apply closure_mono _ (hU.inter_closure ⟨hxU, hx⟩)
    intro y hy
    have hys : y ∈ s := (hunion.symm.subset hy.2.1).resolve_right hy.1.2
    exact ⟨⟨y, Or.inl hys, hfix y hys hy.1.1⟩, hy.2.2⟩
  exact ⟨hlocal hlo, hlocal hhi⟩
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem acQx
    {S s s' d : Set E} (H : E ≃ₜ E) (A : E → ℝ) (hA : Qf A)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {y | A y = 0}) (hd : d ⊆ {y | A y = 0})
    {δ : ℝ} (hδ : 0 < δ) (hfix : ∀ y, δ ≤ |A y| → H y = y)
    {C : Set ℝ}
    (hsource : ∀ x ∈ S, A x ∉ C →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y})) :
    ∀ x ∈ H '' (s ∪ d), δ < |A x| → A x ∉ C →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  intro x hx hxδ hxC
  have nT := H.acQy (s := s) (d := d) A hδ hfix hd
    {c | δ < |c|} (fun _ hc => hc.le)
  have hxs : x ∈ s := (nT.subset ⟨hx, hxδ⟩).1
  have amE : A x ≠ 0 := by
    intro heq
    rw [heq, abs_zero] at hxδ
    exact (lt_asymm hδ hxδ).elim
  have hxnot : x ∉ s' := fun hx' => amE (j8 ⟨hxs, hx'⟩)
  let U := {y | δ < |A y|} ∩ s'ᶜ
  have hU : IsOpen U := (isOpen_lt continuous_const hA.abs).inter hs'.isOpen_compl
  have hxU : x ∈ U := ⟨hxδ, hxnot⟩
  have hlocal {V : Set E} (hx : x ∈ closure (S ∩ V)) :
      x ∈ closure ((H '' (s ∪ d)) ∩ V) := by
    apply closure_mono _ (hU.inter_closure ⟨hxU, hx⟩)
    intro y hy
    have hys : y ∈ s := (hunion.symm.subset hy.2.1).resolve_right hy.1.2
    exact ⟨⟨y, Or.inl hys, hfix y hy.1.1.le⟩, hy.2.2⟩
  obtain ⟨hlo, hhi⟩ := hsource x (hunion.subset (Or.inl hxs)) hxC
  exact ⟨hlocal hlo, hlocal hhi⟩
theorem kuM
    {S s s' d F : Set E} (H : E ≃ₜ E) (A : E → ℝ) (hA : Qf A)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {y | A y = 0}) (hd : d ⊆ {y | A y = 0})
    {δ β γ : ℝ} (hδ : 0 < δ) (hδβ : δ < β) (hδγ : δ < γ)
    (hfix : ∀ y, δ ≤ |A y| → H y = y)
    {C : Set ℝ} (hC : C.Finite) (hF : F.Finite)
    (hsource : ∀ x ∈ S, A x ∉ C →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y}))
    (hlocal : ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 → x ∉ F →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) :
    (insert 0 (C ∪ A '' F)).Finite ∧
      ∀ x ∈ H '' (s ∪ d), A x ∉ insert 0 (C ∪ A '' F) →
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
          x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  refine ⟨(hC.union (hF.image A)).insert 0, ?_⟩
  intro x hx hxC
  have amE : A x ≠ 0 := fun heq => hxC (Or.inl heq)
  have ajL : A x ∉ C := fun h => hxC (Or.inr (Or.inl h))
  have hxF : x ∉ F := fun h => hxC (Or.inr (Or.inr ⟨x, h, rfl⟩))
  by_cases aYU : A x ∈ Ioo (-γ) β
  · exact hlocal x hx aYU amE hxF
  · have hxδ : δ < |A x| := by
      by_contra h
      have hbound := abs_le.mp (le_of_not_gt h)
      exact aYU ⟨by linarith [hbound.1], by linarith [hbound.2]⟩
    exact H.acQx A hA hs' hunion
      j8 hd hδ hfix hsource x hx hxδ ajL
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qc E] {U : Set E}
theorem acIQ (e : U ≃ₜ U)
    (hU : IsOpen U) (hcompact : Qh (closure U))
    {b : E → ℝ} (hb : Qf b) (aDA : EqOn b (fun _ => 0) Uᶜ)
    (hbound : ∀ x : U, ‖(e x : E) - x‖ ≤ b x) :
    ∃ F : E ≃ₜ E,
      (∀ x : U, F x = (e x : E)) ∧ ∀ x ∉ U, F x = x := by
  classical
  let f : E ≃ E := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U)
  have hfU (x : E) (hx : x ∈ U) : f x = (e ⟨x, hx⟩ : E) :=
    Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl U) hx
  have hfix (x : E) (hx : x ∉ U) : f x = x :=
    Equiv.Perm.extendDomain_apply_not_subtype e.toEquiv (Equiv.refl U) hx
  have hcont : Qf f := e.niI hU hb aDA hbound
  have hmem (x : E) : x ∈ closure U ↔ f x ∈ closure U := by
    by_cases hx : x ∈ U
    · exact iff_of_true (subset_closure hx)
        (by rw [hfU x hx]; exact subset_closure (e ⟨x, hx⟩).property)
    · rw [hfix x hx]
  let fc : closure U ≃ closure U := f.subtypeEquiv hmem
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hcompact
  let ec : closure U ≃ₜ closure U :=
    (hcont.comp continuous_subtype_val |>.subtype_mk _).homeoOfEquivCompactToT2 (f := fc)
  have hec (x : closure U) : (ec x : E) = f x := rfl
  have cW (x : closure U) (hx : (x : E) ∈ frontier (closure U)) : ec x = x := by
    apply Subtype.ext
    rw [hec]
    apply hfix
    intro hxU
    have hnot := (frontier_closure_subset hx).2
    exact hnot (hU.interior_eq.symm ▸ hxU)
  let F := ec.aY7 isClosed_closure cW
  refine ⟨F, ?_, ?_⟩
  · intro x
    rw [bBo _ _ _ (subset_closure x.property), hec, hfU _ x.property]
  · intro x hx
    by_cases hc : x ∈ closure U
    · rw [bBo _ _ _ hc, hec, hfix x hx]
    · exact ec.b7E isClosed_closure cW hc
end Homeomorph
end
section
open Set
open scoped NNReal
theorem LipschitzOnWith.rFU {E F : Type*}
    [Qc E] [Qe ℝ E] [Qc F]
    {s : Set E} {f : E → F} {L : ℝ≥0} (hf : LipschitzOnWith L f s)
    (hs : IsClosed s) (hzero : ∀ x ∈ frontier s, f x = 0) :
    Qn L (s.indicator f) := by
  classical
  have hc : Qf (s.indicator f) := continuous_indicator hzero (by
    rw [hs.closure_eq]
    exact hf.continuousOn)
  have hfix : EqOn (s.indicator f) (fun _ => 0) (closure sᶜ) := by
    intro x hx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, hzero x]
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hxs, hx⟩
    · exact indicator_of_notMem hxs f
  apply lipschitzOnWith_univ.mp
  apply convex_univ.niT hc.continuousOn
    (fun i : Bool => if i then s else closure sᶜ) ?_ ?_ ?_
  · intro i
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact isClosed_closure
    · exact hs
  · intro x _
    by_cases hx : x ∈ s
    · exact mem_iUnion.mpr ⟨true, hx⟩
    · exact mem_iUnion.mpr ⟨false, subset_closure hx⟩
  · intro i
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    cases i
    · rw [hfix hx.2, hfix hy.2, dist_self]
      exact mul_nonneg L.coe_nonneg dist_nonneg
    · rw [indicator_of_mem (show x ∈ s from hx.2), indicator_of_mem (show y ∈ s from hy.2)]
      exact hf.dist_le_mul x hx.2 y hy.2
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Qk E]
theorem nlg (K : SimplicialComplex 𝕜 E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) (q x : E) :
    x ∈ (K.jZ q).space ↔
      ∃ s ∈ K.faces, s.card = 3 ∧ q ∈ s ∧ x ∈ convexHull 𝕜 (s : Set E) := by
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure (insert q s) hs.2
    exact ⟨t, ht, htc, hst (Finset.mem_insert_self _ _),
      convexHull_mono ((Finset.subset_insert q s).trans hst) hxs⟩
  · rintro ⟨s, hs, _, hqs, hxs⟩
    exact mem_space_iff.mpr ⟨s, ⟨hs, by simpa only [Finset.insert_eq_of_mem hqs] using hs⟩, hxs⟩
theorem gU8 (K : SimplicialComplex 𝕜 E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) (q x : E) :
    x ∈ (K.link q).space ↔
      ∃ s ∈ K.faces, s.card = 3 ∧ q ∈ s ∧
        x ∈ convexHull 𝕜 ((s : Set E) \ {q}) := by
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure (insert q s) hs.2.2
    refine ⟨t, ht, htc, hst (Finset.mem_insert_self _ _), convexHull_mono ?_ hxs⟩
    intro y hy
    exact ⟨hst (Finset.mem_insert_of_mem hy), fun hyq => hs.2.1 (hyq ▸ hy)⟩
  · rintro ⟨s, hs, hsc, hqs, hxs⟩
    have hcard : (s.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqs, hsc]
    have hne : (s.erase q).Nonempty := Finset.card_pos.mp (by omega)
    refine mem_space_iff.mpr ⟨s.erase q, ?_, ?_⟩
    · exact ⟨K.down_closed hs (Finset.erase_subset _ _) hne, Finset.notMem_erase _ _,
        by simpa only [Finset.insert_erase hqs] using hs⟩
    · simpa only [Finset.coe_erase] using hxs
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
theorem adC (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    Qh K.space :=
  hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
variable {K : SimplicialComplex ℝ E} {f : E → F}
noncomputable def n9.homeomorphImage (hf : K.n9 f)
    (hK : K.faces.Finite) (hinj : InjOn f K.space) : K.space ≃ₜ f '' K.space := by
  letI : CompactSpace K.space := isCompact_iff_compactSpace.mp (adC K hK)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f K.space hinj)
    ((hf.continuousOn hK).domRestrict.subtype_mk _)
noncomputable def n9.acWz (hf : K.n9 f)
    (hK : K.faces.Finite) {S : Set F} (hbij : BijOn f K.space S) : K.space ≃ₜ S :=
  (hf.homeomorphImage hK hbij.injOn).trans (Homeomorph.setCongr hbij.image_eq)
end Geometry.SimplicialComplex
end
section
open Set Module
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem IsClosed.acWP {C U : Set E}
    (hC : IsClosed C) (hU : IsOpen U) (hconv : Convex ℝ U)
    (nZ : (U ∩ interior C).Nonempty)
    {ι : Type*} [Finite ι] (A : ι → Qi ℝ E)
    (hA : ∀ i, Module.finrank ℝ (A i).direction + 1 < Module.finrank ℝ E)
    (l7 : ∀ x ∈ U, x ∈ C → x ∉ ⋃ i, (A i : Set E) → x ∈ interior C) :
    U ⊆ C := by
  have kZ : ∀ i, A i ≠ ⊤ := by
    intro i he
    have hi := hA i
    rw [he, AffineSubspace.direction_top, finrank_top] at hi
    omega
  have hdense := AffineSubspace.eg1 A kZ
  let S := U \ ⋃ i, (A i : Set E)
  have hconn : IsPreconnected S :=
    (AffineSubspace.gRD A hA hU hconv
      (nZ.mono inter_subset_left)).isConnected.isPreconnected
  have hinterior : (S ∩ interior C).Nonempty := by
    obtain ⟨x, hxU, hxA⟩ := hdense.inter_open_nonempty (U ∩ interior C)
      (hU.inter isOpen_interior) nZ
    exact ⟨x, ⟨hxU.1, hxA⟩, hxU.2⟩
  have hSC : S ⊆ interior C := hconn.subset_of_closure_inter_subset isOpen_interior
    hinterior (fun x hx => l7 x hx.2.1
      ((closure_minimal interior_subset hC) hx.1) hx.2.2)
  have hclosure : U ⊆ closure S := by
    simpa only [S, sdiff_eq_compl_inter, inter_comm] using hdense.open_subset_closure_inter hU
  exact hclosure.trans (closure_minimal (hSC.trans interior_subset) hC)
end
section
open Set Metric unitInterval NormedSpace
namespace ContinuousMap
variable {E Y : Type*} [Qc E] [Qe ℝ E] [ProperSpace E]
  [Qa Y]
theorem Nullhomotopic.egF (f : C(sphere (0 : E) 1, Y))
    (hf : f.Nullhomotopic) :
    ∃ g : C(closedBall (0 : E) 1, Y),
      ∀ x : sphere (0 : E) 1, g ⟨x, sphere_subset_closedBall x.property⟩ = f x := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  rcases subsingleton_or_nontrivial E with hE | hE
  · let := hE
    refine ⟨ContinuousMap.const _ y, ?_⟩
    intro x
    have hn := norm_eq_of_mem_sphere x
    rw [Subsingleton.elim (x : E) 0, norm_zero] at hn
    exact (zero_ne_one hn).elim
  · let := hE
    let q := a07 E
    have hq : Topology.IsQuotientMap q := iWi E
    have xg : Function.FactorsThrough H.symm.toContinuousMap q := by
      intro z w hzw
      obtain ⟨ht, hz | hu⟩ := (gWs E z w).mp hzw
      · have hw : w.1 = 0 := ht.symm.trans hz
        change H.symm (z.1, z.2) = H.symm (w.1, w.2)
        rw [hz, hw, H.symm.apply_zero, H.symm.apply_zero]
        rfl
      · exact congrArg H.symm.toContinuousMap (Prod.ext ht hu)
    let g := hq.lift H.symm.toContinuousMap xg
    refine ⟨g, ?_⟩
    intro x
    have hqx : q (1, x) = ⟨x, sphere_subset_closedBall x.property⟩ :=
      Subtype.ext (one_smul ℝ (x : E))
    rw [← hqx]
    exact (congrArg (fun k : C(I × sphere (0 : E) 1, Y) => k (1, x))
      (hq.lift_comp H.symm.toContinuousMap xg)).trans (H.symm.apply_one x)
variable [ContractibleSpace Y]
theorem kl6 (f : C(sphere (0 : E) 1, Y)) :
    ∃ g : C(closedBall (0 : E) 1, Y),
      ∀ x : sphere (0 : E) 1, g ⟨x, sphere_subset_closedBall x.property⟩ = f x := by
  have hf : f.Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using (id_nullhomotopic Y).comp_left f
  exact hf.egF f
end ContinuousMap
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F G : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
  [Qc G] [Qe ℝ G]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
  {f : E → F} {g : F → G}
theorem n9.image_convexHull (hf : K.n9 f)
    {s : Finset E} (hs : s ∈ K.faces) :
    f '' convexHull ℝ (s : Set E) = convexHull ℝ (f '' (s : Set E)) := by
  obtain ⟨a, ha⟩ := hf s hs
  have hav : EqOn f a (s : Set E) := ha.mono (subset_convexHull ℝ _)
  calc
    f '' convexHull ℝ (s : Set E) = a '' convexHull ℝ (s : Set E) := ha.image_eq
    _ = convexHull ℝ (a '' (s : Set E)) := a.toAffineMap.image_convexHull _
    _ = convexHull ℝ (f '' (s : Set E)) := congrArg (convexHull ℝ) hav.image_eq.symm
theorem n9.e3n (hf : K.n9 f)
    {s : Finset E} (hs : s ∈ K.faces) {t : Set F} (hst : f '' (s : Set E) ⊆ t) :
    MapsTo f (convexHull ℝ (s : Set E)) (convexHull ℝ t) := by
  intro x hx
  apply convexHull_mono hst
  rw [← hf.image_convexHull hs]
  exact mem_image_of_mem f hx
theorem n9.iXW (hf : K.n9 f)
    (q7 : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F)) :
    MapsTo f K.space L.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨t, ht, hst⟩ := q7 s hs
  exact convexHull_subset_space ht (hf.e3n hs hst hxs)
theorem n9.f98 (hf : K.n9 f)
    (hg : L.n9 g)
    (q7 : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F)) :
    K.n9 (g ∘ f) := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := q7 s hs
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨b, hb⟩ := hg t ht
  refine ⟨b.comp a, fun x hx => ?_⟩
  exact (hb (hf.e3n hs hst hx)).trans (congrArg b (ha hx))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qk E]
theorem abBS (K L : SimplicialComplex ℝ E) {c : E}
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    (Z : Set E) (hc : c ∉ Z)
    (fq : ∀ s ∈ K.faces, s.card = 2 → ∃ q ∈ s, q ∉ Z) :
    ∀ s ∈ L.faces, s.card = 2 → ∃ q ∈ s, q ∉ Z := by
  intro s hs hcard
  by_cases hcs : c ∈ s
  · exact ⟨c, hcs, hc⟩
  · have hf := (q7 s).mp hs
    rw [Finset.erase_eq_of_notMem hcs] at hf
    exact fq s (hf.2.resolve_left (fun h => by simp [h] at hcard)) hcard
end Geometry.SimplicialComplex
end
section
open Set NormedSpace
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem LinearIndependent.acYo {s : Set E}
    (hs : Qs ℝ ((↑) : s → E)) :
    Qj ℝ ((↑) : ↥(insert (0 : E) s) → E) := by
  have hnonzero : ∀ x ∈ s, x ≠ (0 : E) := fun x hx he =>
    hs.b8f (he ▸ subset_convexHull ℝ s hx)
  have h := (linearIndependent_set_iff_affineIndependent_vadd_union_singleton
    ℝ hnonzero (0 : E)).mp hs
  let f : ↥(insert (0 : E) s) →
      ↥({(0 : E)} ∪ (fun v : E => v +ᵥ (0 : E)) '' s) :=
    fun x => ⟨x.val, by
      rcases x.property with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨x.val, hx, by simp [vadd_eq_add]⟩⟩
  exact h.comp_embedding ⟨f, fun x y hxy => Subtype.ext
    (congrArg (fun z : ↥({(0 : E)} ∪ (fun v : E => v +ᵥ (0 : E)) '' s) => (z : E)) hxy)⟩
theorem kt5 {s : Set E} {x : E}
    (hx : x ∈ convexHull ℝ (insert (0 : E) s)) (hx0 : x ≠ 0) :
    ∃ y ∈ convexHull ℝ s, ∃ r ∈ Ioc (0 : ℝ) 1, x = r • y := by
  have hs : s.Nonempty := by
    by_contra hs
    exact hx0 (by simpa [Set.not_nonempty_iff_eq_empty.mp hs] using hx)
  rw [convexHull_insert hs, mem_convexJoin] at hx
  obtain ⟨p, hp, y, hy, a, b, ha, hb, hab, heq⟩ := hx
  rw [mem_singleton_iff] at hp
  subst p
  simp only [smul_zero, zero_add] at heq
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_smul] at heq
    exact hx0 heq.symm
  exact ⟨y, hy, b, ⟨lt_of_le_of_ne hb hb0.symm, by linarith⟩, heq.symm⟩
theorem i3A {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r • x ∈ convexHull ℝ (insert (0 : E) s) :=
  (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ _ (Set.mem_insert _ _))
    (convexHull_mono (Set.subset_insert _ _) hx) hr
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qk E]
theorem rMd (K L : SimplicialComplex ℝ E) {c q : E}
    (hc : c ∉ K.vertices) (hq : q ∈ K.vertices)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ ({c, q} : Finset E) ⊆ t} =
      (fun e : Finset E => insert c e) '' {e | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e} := by
  have hqc : q ≠ c := fun h => hc (h ▸ hq)
  ext t
  constructor
  · rintro ⟨ht, htc, hsub⟩
    obtain ⟨e, he, hec, rfl⟩ := (K.nlZ L hc q7 hdim t).mp ⟨ht, htc⟩
    have hqe : q ∈ e := (Finset.mem_insert.mp (hsub (by simp))).resolve_left hqc
    exact ⟨e, ⟨he, hec, hqe⟩, rfl⟩
  · rintro ⟨e, ⟨he, hec, hqe⟩, rfl⟩
    have ht := (K.nlZ L hc q7 hdim (insert c e)).mpr ⟨e, he, hec, rfl⟩
    exact ⟨ht.1, ht.2, by simp [Finset.insert_subset_iff, hqe]⟩
theorem acYH (K L : SimplicialComplex ℝ E) {c q : E}
    (hc : c ∉ K.vertices) (hq : q ∈ K.vertices)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ q ∈ t} =
      (fun e : Finset E => insert c e) '' {e | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e} := by
  rw [← K.rMd L hc hq q7 hdim]
  ext t
  constructor
  · rintro ⟨ht, htc, hqt⟩
    obtain ⟨e, _, _, hte⟩ := (K.nlZ L hc q7 hdim t).mp ⟨ht, htc⟩
    exact ⟨ht, htc, by rw [hte] at hqt ⊢; simp [Finset.insert_subset_iff, hqt]⟩
  · rintro ⟨ht, htc, hsub⟩
    exact ⟨ht, htc, hsub (by simp)⟩
theorem rLV (K L : SimplicialComplex ℝ E) {c q : E}
    (hc : c ∉ K.vertices) (hq : q ∈ K.vertices)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ ({c, q} : Finset E) ⊆ t}.ncard =
      {e : Finset E | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e}.ncard := by
  rw [K.rMd L hc hq q7 hdim]
  apply Set.InjOn.ncard_image
  intro e he f hf h
  have heq := congrArg (fun s : Finset E => s.erase c) h
  simpa only [Finset.erase_insert (K.kvH hc he.1),
    Finset.erase_insert (K.kvH hc hf.1)] using heq
theorem rLM (K L : SimplicialComplex ℝ E)
    {c q u v : E} (hc : c ∉ K.vertices) (hq : q ∈ K.vertices)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (alO : {e : Finset E | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e} =
      {({q, u} : Finset E), {q, v}}) :
    {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ q ∈ t} =
      {({q, c, u} : Finset E), {q, c, v}} := by
  rw [K.acYH L hc hq q7 hdim, alO]
  simp only [Set.image_pair, Finset.insert_comm c q]
theorem acXQ (K L : SimplicialComplex ℝ E)
    {c q : E} (hc : c ∉ K.vertices) (hq : q ∈ K.vertices)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (hcount : {e : Finset E | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e}.ncard = 2) :
    ∃ u v : E, q ≠ u ∧ q ≠ v ∧ u ≠ v ∧
      {e : Finset E | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e} =
        {({q, u} : Finset E), {q, v}} ∧
      {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ q ∈ t} =
        {({q, c, u} : Finset E), {q, c, v}} ∧
      {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ ({c, q} : Finset E) ⊆ t}.ncard = 2 := by
  obtain ⟨e, f, hef, hset⟩ := Set.ncard_eq_two.mp hcount
  have he : e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e := by
    change e ∈ {e : Finset E | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e}
    rw [hset]
    simp
  have hf : f ∈ K.faces ∧ f.card = 2 ∧ q ∈ f := by
    change f ∈ {e : Finset E | e ∈ K.faces ∧ e.card = 2 ∧ q ∈ e}
    rw [hset]
    simp
  have hpair (s : Finset E) (hsc : s.card = 2) (hqs : q ∈ s) :
      ∃ u : E, q ≠ u ∧ s = {q, u} := by
    have hcard : (s.erase q).card = 1 := by rw [Finset.card_erase_of_mem hqs, hsc]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have hum : u ∈ s.erase q := by rw [hu]; simp
    refine ⟨u, (Finset.mem_erase.mp hum).1.symm, ?_⟩
    rw [← Finset.insert_erase hqs, hu]
  obtain ⟨u, hqu, rfl⟩ := hpair e he.2.1 he.2.2
  obtain ⟨v, hqv, rfl⟩ := hpair f hf.2.1 hf.2.2
  have huv : u ≠ v := fun h => hef (by rw [h])
  exact ⟨u, v, hqu, hqv, huv, hset,
    K.rLM L hc hq q7 hdim hset,
    (K.rLV L hc hq q7 hdim).trans hcount⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [Qq 𝕜]
  [AddCommGroup E] [Module 𝕜 E] (K : SimplicialComplex 𝕜 E)
def bD0 (A : Finset K.faces) : SimplicialComplex 𝕜 E :=
  dYo (Subtype.val '' (A : Set K.faces))
    (by rintro _ ⟨s, _, rfl⟩; exact K.indep s.property)
    (by rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩; exact K.inter_subset_convexHull s.property t.property)
theorem dYi (A : Finset K.faces) (s : Finset E) :
    s ∈ (K.bD0 A).faces ↔ s.Nonempty ∧ ∃ t ∈ A, s ⊆ t.val := by
  constructor
  · rintro ⟨hs, _, ⟨t, ht, rfl⟩, hst⟩
    exact ⟨hs, t, ht, hst⟩
  · rintro ⟨hs, t, ht, hst⟩
    exact ⟨hs, t.val, ⟨t, ht, rfl⟩, hst⟩
theorem dJE (A : Finset K.faces) : K.bD0 A ≤ K := by
  intro s hs
  obtain ⟨hne, t, _, hst⟩ := (K.dYi A s).mp hs
  exact K.down_closed t.property hst hne
theorem egU (A : Finset K.faces) : (K.bD0 A).faces.Finite :=
  gcD (A.finite_toSet.image Subtype.val) _ _
theorem acYs : Monotone K.bD0 := by
  intro A B hAB s hs
  change s ∈ (K.bD0 A).faces at hs
  change s ∈ (K.bD0 B).faces
  rw [K.dYi] at hs ⊢
  obtain ⟨hne, t, ht, hst⟩ := hs
  exact ⟨hne, t, hAB ht, hst⟩
theorem acYt :
    (⋃ A : Finset K.faces, (K.bD0 A).faces) = K.faces := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨A, hA⟩ := mem_iUnion.mp hs
    exact K.dJE A hA
  · intro hs
    refine mem_iUnion.mpr ⟨{⟨s, hs⟩}, ?_⟩
    exact (K.dYi _ _).mpr
      ⟨K.nonempty_of_mem_faces hs, ⟨s, hs⟩, Finset.mem_singleton_self _, Finset.Subset.refl s⟩
theorem acYu :
    (⋃ A : Finset K.faces, (K.bD0 A).space) = K.space := by
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hA
    exact K.convexHull_subset_space (K.dJE A hs) hxs
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    rw [← K.acYt] at hs
    obtain ⟨A, hA⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨A, mem_space_iff.mpr ⟨s, hA, hxs⟩⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
private theorem acXL (A : E →ᵃ[ℝ] ℝ) {u v : E} (w : ℝ)
    (hu : A u < 0) (hv : 0 < A v) :
    (w * (A v - A u) / A v) • A.aHA u v =
      w • u + (-w * A u / A v) • v := by
  have o8 : A v - A u ≠ 0 := ne_of_gt (by linarith)
  simp only [aHA, lineMap_apply_module, smul_add, smul_smul]
  congr 1
  · congr 1
    field_simp [o8, hv.ne']
    ring
  · congr 1
    field_simp [o8, hv.ne']
theorem acUa (A : E →ᵃ[ℝ] ℝ) (s : Finset E) {v : E}
    (hs : ∀ u ∈ s, A u < 0) (hv : 0 < A v) :
    convexHull ℝ (insert v (s : Set E)) ∩ {x | A x = 0} =
      convexHull ℝ ((fun u => A.aHA u v) '' (s : Set E)) := by
  classical
  have hvs : v ∉ s := fun h => (hs v h).not_gt hv
  apply Subset.antisymm
  · rintro x ⟨hx, hAx⟩
    change A x = 0 at hAx
    have hxt : x ∈ convexHull ℝ ((insert v s : Finset E) : Set E) := by
      simpa only [Finset.coe_insert] using hx
    obtain ⟨w, hw, hsum, hval⟩ := Finset.mem_convexHull'.mp hxt
    have ju := (insert v s).map_affineCombination (fun u : E => u) w hsum A
    simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
      Function.comp_apply, smul_eq_mul, hval, hAx] at ju
    have hsum' : w v + ∑ u ∈ s, w u = 1 := by
      simpa only [Finset.sum_insert hvs] using hsum
    have c3Y : w v * A v + ∑ u ∈ s, w u * A u = 0 := by
      simpa only [Finset.sum_insert hvs] using ju.symm
    let k : E → ℝ := fun u => w u * (A v - A u) / A v
    have acXM : ∑ u ∈ s, k u = 1 := by
      simp only [k, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
      apply (div_eq_one_iff_eq hv.ne').mpr
      nlinarith [hsum', c3Y]
    have acXN : (∑ u ∈ s, -w u * A u / A v) = w v := by
      simp only [neg_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
      apply (div_eq_iff hv.ne').mpr
      linarith
    apply mem_convexHull_of_exists_fintype (fun u : s => k u)
      (fun u : s => A.aHA u v)
    · intro u
      exact div_nonneg (mul_nonneg (hw u (Finset.mem_insert_of_mem u.property))
        (sub_nonneg.mpr ((hs u u.property).le.trans hv.le))) hv.le
    · simpa only [Finset.sum_coe_sort] using acXM
    · intro u
      exact mem_image_of_mem _ u.property
    · change (∑ u : s, k u • A.aHA u v) = x
      rw [Finset.sum_coe_sort s (fun u => k u • A.aHA u v)]
      have he : (∑ u ∈ s, k u • A.aHA u v) =
          (∑ u ∈ s, w u • u) + w v • v := by
        calc
          _ = ∑ u ∈ s, (w u • u + (-w u * A u / A v) • v) :=
            Finset.sum_congr rfl (fun u hu => acXL A _ (hs u hu) hv)
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_smul, acXN]
      rw [he, add_comm]
      simpa only [Finset.sum_insert hvs] using hval
  · apply convexHull_min
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, A.e0W (ne_of_lt ((hs u hu).trans hv))⟩
      apply convexHull_mono (s := ({u, v} : Set E)) (by
        intro y hy
        rcases hy with rfl | rfl
        · exact mem_insert_of_mem _ hu
        · exact mem_insert _ _)
      rw [convexHull_pair]
      exact openSegment_subset_segment ℝ u v (A.fs7 (hs u hu) hv)
    · exact (convex_convexHull ℝ _).inter ((convex_singleton (0 : ℝ)).affine_preimage A)
end AffineMap
end
section
open Set
variable {E : Type*}
theorem IsExtreme.acYG [AddCommGroup E] [Module ℝ E]
    {s t : Set E} (h : IsExtreme ℝ s t) (r : Set E) :
    IsExtreme ℝ (s ∩ r) (t ∩ r) := by
  refine ⟨inter_subset_inter_left _ h.subset, ?_⟩
  intro x hx y hy z hz acW
  exact ⟨h.left_mem_of_mem_openSegment hx.1 hy.1 hz.1 acW, hx.2⟩
variable [Qc E] [Qe ℝ E]
theorem AffineIndependent.kfk [FiniteDimensional ℝ E]
    {s t : Finset E} (hs : Qj ℝ (fun x : (s : Set E) => (x : E)))
    (hts : t ⊆ s) :
    IsExtreme ℝ (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨a, ha⟩ := hs.eBT
    (fun v => if v ∈ t then (0 : ℝ) else 1)
  have hn : convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ a x} := by
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage a.toAffineMap)
    intro v hv
    change 0 ≤ a v
    rw [ha hv]
    dsimp only
    split_ifs <;> norm_num
  have rMc : (s : Set E) ∩ {v | a v = 0} = (t : Set E) := by
    ext v
    constructor
    · rintro ⟨hvs, hv0⟩
      by_contra hvt
      change v ∉ t at hvt
      change a v = 0 at hv0
      simp only [ha hvs, if_neg hvt, one_ne_zero] at hv0
    · intro hvt
      change v ∈ t at hvt
      refine ⟨hts hvt, ?_⟩
      change a v = 0
      simp only [ha (hts hvt), if_pos hvt]
  have hz : convexHull ℝ (t : Set E) ⊆ {x | a x = 0} := by
    apply convexHull_min _ ((convex_singleton (0 : ℝ)).affine_preimage a.toAffineMap)
    intro v hv
    exact (rMc.symm ▸ hv).2
  refine ⟨convexHull_mono hts, ?_⟩
  intro x hx y hy z hzt acW
  have hx0 : 0 ≤ a x := hn hx
  have hy0 : 0 ≤ a y := hn hy
  have hz0 := hz hzt
  rw [openSegment_eq_image_lineMap] at acW
  obtain ⟨r, hr, rfl⟩ := acW
  change a.toAffineMap (AffineMap.lineMap x y r) = 0 at hz0
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring'] at hz0
  change r * (a y - a x) + a x = 0 at hz0
  have hAx : a x = 0 := by
    have hmul := mul_nonneg hr.1.le hy0
    nlinarith [hr.2]
  have hxf := s.ciY a.toAffineMap
    (fun v hv => hn (subset_convexHull ℝ _ hv)) hx hAx
  change x ∈ convexHull ℝ ((s : Set E) ∩ {v | a v = 0}) at hxf
  rwa [rMc] at hxf
namespace Geometry.SimplicialComplex
theorem kuH [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (r : Set E) :
    IsExtreme ℝ (convexHull ℝ (s : Set E) ∩ r)
      ((convexHull ℝ (s : Set E) ∩ r) ∩ (convexHull ℝ (t : Set E) ∩ r)) := by
  classical
  have hext := ((K.indep hs).kfk
    (t := s ∩ t) Finset.inter_subset_left).acYG r
  have heq : convexHull ℝ ((s ∩ t : Finset E) : Set E) ∩ r =
      (convexHull ℝ (s : Set E) ∩ r) ∩ (convexHull ℝ (t : Set E) ∩ r) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    ext x
    simp only [mem_inter_iff]
    tauto
  exact heq ▸ hext
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace AffineBasis
variable {ι E : Type*} [Finite ι] [Qk ι]
  [Qc E] [Qe ℝ E]
theorem acXx (b : AffineBasis ι ℝ E) (i : ι) (q x : E)
    (hqi : b.coord i q < 0) (hxi : b.coord i x = 0)
    (hx : ∀ j, j ≠ i → 0 < b.coord j x) :
    x ∈ interior (convexHull ℝ (range b) ∪ convexHull ℝ (range (Function.update b i q))) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ E := b.finiteDimensional
  let V : Set E := {y | ∀ j ∈ Finset.univ.erase i,
    0 < b.coord j y ∧ 0 < b.coord j y - (b.coord i y / b.coord i q) * b.coord j q}
  have jU (j : ι) : Qf (b.coord j) := continuous_barycentric_coord b j
  have hV : IsOpen V := by
    have he : V = ⋂ j ∈ Finset.univ.erase i, {y |
        0 < b.coord j y ∧ 0 < b.coord j y - (b.coord i y / b.coord i q) * b.coord j q} := by
      ext y
      simp only [V, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_biInter_finset (fun j _ =>
      (isOpen_lt continuous_const (jU j)).inter
        (isOpen_lt continuous_const ((jU j).sub
          (((jU i).div_const _).mul_const _))))
  have hxV : x ∈ V := by
    intro j hj
    have hjpos := hx j (Finset.ne_of_mem_erase hj)
    simpa only [hxi, zero_div, zero_mul, sub_zero] using And.intro hjpos hjpos
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hV.mem_nhds hxV)
  intro y hy
  by_cases hiy : 0 ≤ b.coord i y
  · left
    rw [b.convexHull_eq_nonneg_coord]
    intro j
    by_cases hji : j = i
    · simpa only [hji] using hiy
    · exact (hy j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).1.le
  · right
    apply b.rLT i q y hqi.ne
      (div_nonneg_of_nonpos (not_le.mp hiy).le hqi.le)
    intro j hji
    exact (hy j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).2.le
end AffineBasis
end
section
open Set
namespace Finset
variable {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
theorem cLO (s : Finset E)
    (hs : Qj ℝ ((↑) : s → E)) :
    ∃ H : Finset (E →ᵃ[ℝ] ℝ), convexHull ℝ (s : Set E) =
      {x | ∀ A ∈ H, A x ≤ 0} := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ E := ⟨Subtype.val, ht, by simpa using hspan⟩
  let : Finite t := b.finite
  let : Fintype t := Fintype.ofFinite t
  let S : Set t := {i | (i : E) ∈ s}
  have hS : b '' S = (s : Set E) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, hst hx⟩, hx, rfl⟩
  let H : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.image (fun i : t => -(b.coord i)) ∪
      (Finset.univ.filter (fun i : t => i ∉ S)).image (fun i => b.coord i)
  refine ⟨H, ?_⟩
  ext x
  rw [← hS, b.nlV]
  constructor
  · rintro ⟨hpos, hzero⟩ A hA
    rcases mem_union.mp hA with hA | hA
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      change -(b.coord i x) ≤ 0
      exact neg_nonpos.mpr (hpos i)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      exact (hzero i (mem_filter.mp hi).2).le
  · intro hx
    have hpos (i : t) : 0 ≤ b.coord i x := by
      have h := hx (-(b.coord i)) (mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩))
      change -(b.coord i x) ≤ 0 at h
      exact neg_nonpos.mp h
    refine ⟨hpos, fun i hi => ?_⟩
    have h := hx (b.coord i) (mem_union_right _
      (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, rfl⟩))
    exact le_antisymm h (hpos i)
end Finset
end
section
open Set
namespace Geometry.SimplicialComplex
variable {K E : Type*} [Field K] [LinearOrder K] [Qq K]
  [AddCommGroup E] [Module K E]
theorem acVf (C D : SimplicialComplex K E)
    (d : Finset E) (hdC : d ∈ C.faces) (hdD : d ∈ D.faces)
    (hinter : C.space ∩ D.space ⊆ convexHull K (d : Set E))
    {s t : Finset E} (hs : s ∈ C.faces) (ht : t ∈ D.faces) :
    convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
      convexHull K ((s : Set E) ∩ t) := by
  classical
  rintro x ⟨hxs, hxt⟩
  have hxd := hinter ⟨C.convexHull_subset_space hs hxs, D.convexHull_subset_space ht hxt⟩
  have hsd := C.inter_subset_convexHull hs hdC ⟨hxs, hxd⟩
  have htd := D.inter_subset_convexHull ht hdD ⟨hxt, hxd⟩
  have heq := (C.indep hdC).convexHull_inter
    (t₁ := s ∩ d) (t₂ := t ∩ d) Finset.inter_subset_right Finset.inter_subset_right
  simp only [Finset.coe_inter] at heq
  have hx : x ∈ convexHull K (((s : Set E) ∩ d) ∩ ((t : Set E) ∩ d)) := by
    rw [heq]
    exact ⟨hsd, htd⟩
  have hsub : (((s : Set E) ∩ d) ∩ ((t : Set E) ∩ d)) ⊆ (s : Set E) ∩ t :=
    fun _ h => ⟨h.1.1, h.2.1⟩
  exact convexHull_mono hsub hx
omit [Qq K]
def cEB (C D : SimplicialComplex K E)
    (mD : ∀ s ∈ C.faces, ∀ t ∈ D.faces,
      convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
        convexHull K ((s : Set E) ∩ t)) : SimplicialComplex K E where
  faces := C.faces ∪ D.faces
  isRelLowerSet_faces := by
    rintro s (hs | hs)
    · exact ⟨C.nonempty_of_mem_faces hs, fun t hts ht => Or.inl (C.down_closed hs hts ht)⟩
    · exact ⟨D.nonempty_of_mem_faces hs, fun t hts ht => Or.inr (D.down_closed hs hts ht)⟩
  indep := by
    rintro s (hs | hs)
    · exact C.indep hs
    · exact D.indep hs
  inter_subset_convexHull := by
    rintro s t (hs | hs) (ht | ht)
    · exact C.inter_subset_convexHull hs ht
    · exact mD s hs t ht
    · simpa only [inter_comm] using mD t ht s hs
    · exact D.inter_subset_convexHull hs ht
variable (C D : SimplicialComplex K E)
  (mD : ∀ s ∈ C.faces, ∀ t ∈ D.faces,
    convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
      convexHull K ((s : Set E) ∩ t))
theorem acXG : (C.cEB D mD).faces = C.faces ∪ D.faces := rfl
theorem dIM : (C.cEB D mD).space = C.space ∪ D.space := by
  ext x
  simp only [mem_space_iff, acXG, mem_union]
  aesop
theorem q4X (hC : C.faces.Finite) (hD : D.faces.Finite) :
    (C.cEB D mD).faces.Finite := hC.union hD
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Polygon
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
noncomputable def aq4 (P : Polygon E n) (i : Fin n) : Finset E := by
  classical
  exact {P i, P (finRotate n i)}
theorem brM (P : Polygon E n) (i : Fin n) :
    P.edgeSet ℝ i = convexHull ℝ (P.aq4 i : Set E) := by
  simp only [edgeSet, aq4, Finset.coe_pair, convexHull_pair,
    affineSegment_eq_segment]
def vH (P : Polygon E n) : Prop :=
  ∀ i j, P.edgeSet ℝ i ∩ P.edgeSet ℝ j ⊆
    convexHull ℝ ((P.aq4 i : Set E) ∩ P.aq4 j)
private theorem acYz (P : Polygon E n) (i : Fin n) :
    Qj ℝ ((↑) : P.aq4 i → E) := by
  classical
  change Qj ℝ ((↑) : ↥(P.aq4 i : Set E) → E)
  rw [show (P.aq4 i : Set E) = {P i, P (finRotate n i)} by
    simp only [aq4, Finset.coe_pair]]
  by_cases h : P i = P (finRotate n i)
  · rw [h, Set.pair_eq_singleton]
    exact affineIndependent_of_subsingleton ℝ _
  · have h' := (affineIndependent_of_ne ℝ h).range
    rw [Matrix.range_cons_cons_empty] at h'
    exact h'
private theorem acYA (P : Polygon E n) (hP : P.vH) :
    ∀ s ∈ range P.aq4, ∀ t ∈ range P.aq4,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  simpa only [← P.brM] using hP i j
noncomputable def aSn (P : Polygon E n) (hP : P.vH) :
    SimplicialComplex ℝ E :=
  SimplicialComplex.dYo (range P.aq4)
    (by rintro _ ⟨i, rfl⟩; exact acYz P i)
    (acYA P hP)
theorem nlm (P : Polygon E n) (hP : P.vH)
    (s : Finset E) :
    s ∈ (P.aSn hP).faces ↔ s.Nonempty ∧ ∃ i, s ⊆ P.aq4 i := by
  change (s.Nonempty ∧ ∃ t ∈ range P.aq4, s ⊆ t) ↔ _
  constructor
  · rintro ⟨hs, _, ⟨i, rfl⟩, hsi⟩
    exact ⟨hs, i, hsi⟩
  · rintro ⟨hs, i, hsi⟩
    exact ⟨hs, _, mem_range_self i, hsi⟩
theorem nlb (P : Polygon E n) (hP : P.vH)
    (i : Fin n) : P.aq4 i ∈ (P.aSn hP).faces := by
  classical
  exact (P.nlm hP _).mpr
    ⟨Finset.insert_nonempty _ _, i, Finset.Subset.refl _⟩
theorem bew (P : Polygon E n) (hP : P.vH) :
    (P.aSn hP).faces.Finite :=
  SimplicialComplex.gcD (finite_range _) _ _
theorem a69 (P : Polygon E n) (hP : P.vH) :
    (P.aSn hP).space = P.boundary ℝ := by
  rw [aSn, SimplicialComplex.gXB, Polygon.boundary]
  rw [Set.biUnion_range]
  simp only [← P.brM]
theorem i4G (P : Polygon E n) (hP : P.vH) :
    (P.aSn hP).vertices = range P := by
  ext x
  change ({x} : Finset E) ∈ (P.aSn hP).faces ↔ _
  rw [P.nlm]
  simp only [Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff,
    aq4, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact mem_range_self _
    · exact mem_range_self _
  · rintro ⟨i, rfl⟩
    exact ⟨i, Or.inl rfl⟩
end Polygon
end
section
open Set Metric unitInterval NormedSpace
namespace ContinuousMap
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
private noncomputable def nk3 (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) :
    C(I × sphere (0 : E) 1, closedBall (0 : F) 1) :=
  (a07 F).comp ((ContinuousMap.id I).prodMap f)
private theorem rKi
    (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) :
    Function.FactorsThrough (nk3 f) (a07 E) := by
  intro z w hzw
  obtain ⟨ht, hz | hu⟩ := (gWs E z w).mp hzw
  · apply (gWs F (z.1, f z.2) (w.1, f w.2)).mpr
    exact ⟨ht, Or.inl hz⟩
  · apply (gWs F (z.1, f z.2) (w.1, f w.2)).mpr
    exact ⟨ht, Or.inr (congrArg f hu)⟩
variable [ProperSpace E] [Nontrivial E]
noncomputable def kvf (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) :
    C(closedBall (0 : E) 1, closedBall (0 : F) 1) :=
  (iWi E).lift (nk3 f)
    (rKi f)
theorem nk4 (f : C(sphere (0 : E) 1, sphere (0 : F) 1))
    (z : I × sphere (0 : E) 1) :
    f.kvf (a07 E z) = a07 F (z.1, f z.2) := by
  exact congrArg (fun g : C(I × sphere (0 : E) 1, closedBall (0 : F) 1) => g z)
    ((iWi E).lift_comp (nk3 f)
      (rKi f))
theorem acT5 (f : C(sphere (0 : E) 1, sphere (0 : F) 1))
    (x : sphere (0 : E) 1) :
    f.kvf ⟨x, sphere_subset_closedBall x.property⟩ =
      ⟨f x, sphere_subset_closedBall (f x).property⟩ := by
  have hx : a07 E (1, x) = ⟨x, sphere_subset_closedBall x.property⟩ :=
    Subtype.ext (one_smul ℝ (x : E))
  rw [← hx, nk4]
  exact Subtype.ext (one_smul ℝ (f x : F))
end ContinuousMap
namespace Homeomorph
variable {E F : Type*} [Qc E] [Qe ℝ E] [ProperSpace E] [Nontrivial E]
  [Qc F] [Qe ℝ F] [ProperSpace F] [Nontrivial F]
noncomputable def nk5 (e : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : F) 1 where
  toFun := (e : C(sphere (0 : E) 1, sphere (0 : F) 1)).kvf
  invFun := (e.symm : C(sphere (0 : F) 1, sphere (0 : E) 1)).kvf
  left_inv x := by
    obtain ⟨z, rfl⟩ := gbk E x
    simp only [ContinuousMap.nk4]
    change a07 E (z.1, e.symm (e z.2)) = a07 E (z.1, z.2)
    rw [e.symm_apply_apply]
  right_inv y := by
    obtain ⟨z, rfl⟩ := gbk F y
    simp only [ContinuousMap.nk4]
    change a07 F (z.1, e (e.symm z.2)) = a07 F (z.1, z.2)
    rw [e.apply_symm_apply]
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _
theorem acT6
    (e : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) (x : sphere (0 : E) 1) :
    e.nk5 ⟨x, sphere_subset_closedBall x.property⟩ =
      ⟨e x, sphere_subset_closedBall (e x).property⟩ :=
  ContinuousMap.acT5 _ x
end Homeomorph
end
section
open Set NormedSpace
namespace ContinuousLinearMap
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F]
theorem acLW [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] F) {C : Set E} (hclosed : IsClosed C)
    (hsmul : ∀ x ∈ C, ∀ r : ℝ, 0 < r → r • x ∈ C)
    (hker : ∀ x ∈ C, Q x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, c * ‖x‖ ≤ ‖Q x‖ := by
  have hcompact : Qh (Metric.sphere (0 : E) 1 ∩ C) :=
    (isCompact_sphere (0 : E) 1).inter_right hclosed
  obtain ⟨c, hc, hb⟩ := hcompact.exists_forall_le' Q.continuous.norm.continuousOn
    (a := (0 : ℝ)) (fun x hx => by
      apply norm_pos_iff.mpr
      intro he
      have hx0 := hker x hx.2 he
      simpa [hx0] using hx.1)
  refine ⟨c, hc, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hnx : normalize x ∈ Metric.sphere (0 : E) 1 ∩ C :=
    ⟨by simpa [Metric.mem_sphere] using norm_normalize hx0,
      hsmul x hx ‖x‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  calc
    c * ‖x‖ = ‖x‖ * c := mul_comm _ _
    _ ≤ ‖x‖ * ‖Q (normalize x)‖ := mul_le_mul_of_nonneg_left (hb _ hnx) (norm_nonneg x)
    _ = ‖Q (‖x‖ • normalize x)‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
    _ = ‖Q x‖ := by rw [norm_smul_normalize]
end ContinuousLinearMap
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qc E]
theorem abLI {S : Set E} (g : S ≃ₜ S) (hS : IsClosed S)
    (cW : ∀ x : S, (x : E) ∈ frontier S → g x = x) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : S, ‖(g x : E) - x‖ ≤ C) (x : E) :
    ‖g.aY7 hS cW x - x‖ ≤ C := by
  by_cases hx : x ∈ S
  · rw [g.bBo hS cW hx]
    exact hbound ⟨x, hx⟩
  · rw [g.b7E hS cW hx, sub_self, norm_zero]
    exact hC
theorem abLK
    (p : Qd E E)
    {S : Set E} (hpS : MapsTo p S S) (g H : E ≃ₜ E)
    (hg : ∀ x ∉ S, g x = x) (hconj : ∀ x, H (p x) = p (g x))
    (abY : ∀ y ∉ p.target, H y = y) :
    ∀ y ∈ Sᶜ ∪ frontier S, H y = y := by
  have hfix : EqOn H id Sᶜ := by
    intro y hy
    by_cases hyt : y ∈ p.target
    · have hxy : p (p.symm y) = y := p.right_inv hyt
      have hxS : p.symm y ∉ S := fun hx => hy (hxy ▸ hpS hx)
      calc
        H y = H (p (p.symm y)) := congrArg H hxy.symm
        _ = p (g (p.symm y)) := hconj _
        _ = y := by rw [hg _ hxS, hxy]
    · exact abY y hyt
  intro y hy
  rcases hy with hy | hy
  · exact hfix hy
  · exact hfix.closure H.continuous continuous_id
      (frontier_eq_closure_inter_closure (s := S) ▸ hy).2
end Homeomorph
end
section
open Set Module
namespace Geometry
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem cUY {s : Finset E} (hs : s.Nonempty)
    {d : ℕ} (hc : s.card ≤ d + 1) :
    finrank ℝ (affineSpan ℝ (s : Set E)).direction ≤ d := by
  let : Nonempty s := hs.to_subtype
  have h := finrank_vectorSpan_range_add_one_le ℝ (fun x : s => (x : E))
  have he : range (fun x : s => (x : E)) = (s : Set E) := by ext x; simp
  rw [he, Fintype.card_coe] at h
  rw [direction_affineSpan]
  omega
variable [FiniteDimensional ℝ E]
theorem aapg
    {s t : Set E} (hspan : affineSpan ℝ (s ∪ t) = ⊤)
    (hrank : finrank ℝ (affineSpan ℝ s).direction +
      finrank ℝ (affineSpan ℝ t).direction ≤ finrank ℝ E) :
    (convexHull ℝ s ∩ convexHull ℝ t).Subsingleton := by
  intro x hx y hy
  let A := affineSpan ℝ s
  let B := affineSpan ℝ t
  have hxA : x ∈ A := convexHull_subset_affineSpan (s := s) hx.1
  have hxB : x ∈ B := convexHull_subset_affineSpan (s := t) hx.2
  have hyA : y ∈ A := convexHull_subset_affineSpan (s := s) hy.1
  have hyB : y ∈ B := convexHull_subset_affineSpan (s := t) hy.2
  have hAB : A ⊔ B = ⊤ := by
    rw [← AffineSubspace.span_union]
    exact hspan
  have he := A.f5w B hxA hxB hAB
  have hz : finrank ℝ (A ⊓ B).direction = 0 := by
    change finrank ℝ A.direction + finrank ℝ B.direction ≤ finrank ℝ E at hrank
    omega
  have hd := (A ⊓ B).vsub_mem_direction ⟨hxA, hxB⟩ ⟨hyA, hyB⟩
  rw [Submodule.finrank_eq_zero.mp hz] at hd
  exact vsub_eq_zero_iff_eq.mp (by simpa using hd)
end Geometry
end
section
open Set Module
namespace AffineSubspace
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem aakF
    (P Q : Qi ℝ E) (hdim : finrank ℝ E = 3)
    (hP : finrank ℝ P.direction = 2) (hQ : finrank ℝ Q.direction = 1)
    {p : E} (hpP : p ∈ P) (hpQ : p ∈ Q) (hPQ : P ⊔ Q = ⊤) :
    ∃ F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E, F 0 = p ∧
      (∀ z, F z ∈ P ↔ z.2 = 0) ∧ ∀ z, F z ∈ Q ↔ z.1 = 0 := by
  classical
  have hrank := P.f5w Q hpP hpQ hPQ
  have hinf : finrank ℝ (P.direction ⊓ Q.direction : Submodule ℝ E) = 0 := by
    rw [direction_inf_of_mem hpP hpQ] at hrank
    omega
  have hsup : P.direction ⊔ Q.direction = ⊤ := by
    rw [← direction_sup_eq_sup_direction hpP hpQ, hPQ, direction_top]
  have hcompl : IsCompl P.direction Q.direction :=
    ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf), codisjoint_iff.mpr hsup⟩
  let eP : (ℝ × ℝ) ≃ₗ[ℝ] P.direction := LinearEquiv.ofFinrankEq _ _ (by
    simp [finrank_prod, hP])
  let eQ : ℝ ≃ₗ[ℝ] Q.direction := LinearEquiv.ofFinrankEq _ _ (by simp [hQ])
  let e := (eP.prodCongr eQ).trans (P.direction.prodEquivOfIsCompl Q.direction hcompl)
  have heP (z : (ℝ × ℝ) × ℝ) : e z ∈ P.direction ↔ z.2 = 0 := by
    have h := (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero
      P.direction Q.direction hcompl (x := e z)).symm
    simpa only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, eQ.map_eq_zero_iff] using h
  have heQ (z : (ℝ × ℝ) × ℝ) : e z ∈ Q.direction ↔ z.1 = 0 := by
    have h := (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero
      P.direction Q.direction hcompl (x := e z)).symm
    simpa only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, eP.map_eq_zero_iff] using h
  let F := e.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ E p)
  have hF (z : (ℝ × ℝ) × ℝ) : F z = e z + p := add_comm _ _
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [hF, map_zero, zero_add]
  · intro z
    rw [hF]
    change e z +ᵥ p ∈ P ↔ z.2 = 0
    rw [P.vadd_mem_iff_mem_direction _ hpP, heP]
  · intro z
    rw [hF]
    change e z +ᵥ p ∈ Q ↔ z.1 = 0
    rw [Q.vadd_mem_iff_mem_direction _ hpQ, heQ]
end AffineSubspace
end
section
open Set Module
namespace AffineSubspace
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem f5Z
    (P : Qi ℝ E) (hdim : finrank ℝ E = 3)
    (hP : finrank ℝ P.direction = 2) (hne : (P : Set E).Nonempty) :
    ∃ A : E →ᵃ[ℝ] ℝ, A.linear ≠ 0 ∧ ∀ x, A x = 0 ↔ x ∈ P := by
  obtain ⟨p, hp⟩ := hne
  have hdir : P.direction < ⊤ := lt_top_iff_ne_top.mpr (by
    intro h
    rw [h, finrank_top, hdim] at hP
    omega)
  obtain ⟨l, hl, hPl⟩ := P.direction.exists_le_ker_of_lt_top hdir
  have aazr := Module.Dual.finrank_ker_add_one_of_ne_zero hl
  have hker : P.direction = LinearMap.ker l :=
    Submodule.eq_of_le_of_finrank_eq hPl (by omega)
  let T := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  let A : E →ᵃ[ℝ] ℝ := l.toAffineMap.comp T.toAffineEquiv.toAffineMap
  have hAx (x : E) : A x = l (x - p) := by
    change l (-p + x) = l (x - p)
    congr 1
    abel
  refine ⟨A, ?_, fun x => ?_⟩
  · change l.comp (LinearMap.id) ≠ 0
    simpa using hl
  · rw [hAx, ← LinearMap.mem_ker, ← hker]
    constructor
    · intro hx
      have h := P.vadd_mem_of_mem_direction hx hp
      simpa only [vadd_eq_add, sub_add_cancel] using h
    · intro hx
      exact P.vsub_mem_direction hx hp
omit [FiniteDimensional ℝ E] in
theorem kcb
    (P : Qi ℝ E) (hP : P ≠ ⊤)
    (A : E →ᵃ[ℝ] ℝ) (hA : ∀ x, A x = 0 ↔ x ∈ P)
    {s t : Finset E} (htP : (t : Set E) ⊆ P)
    (hspan : affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤) :
    ∃ v ∈ s, A v ≠ 0 := by
  by_contra! hzero
  have hsP : (s : Set E) ⊆ P := fun x hx => (hA x).mp (hzero x hx)
  have hle := affineSpan_le.mpr (union_subset hsP htP)
  rw [hspan] at hle
  exact hP (top_le_iff.mp hle)
end AffineSubspace
open Filter
open scoped Topology
namespace Set
theorem fsL
    {E : Type*} [Qc E] [Qe ℝ E]
    {S : Set E} {p : E} (hp : p ∈ intrinsicInterior ℝ S) :
    ∀ᶠ x in 𝓝 p, x ∈ S ↔ x ∈ affineSpan ℝ S := by
  obtain ⟨q, hq, hqp⟩ := mem_intrinsicInterior.mp hp
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior
      ((Subtype.val : affineSpan ℝ S → E) ⁻¹' S)))
  have hpU : p ∈ U := by
    rw [← hqp]
    exact hUeq.symm.subset hq
  filter_upwards [hU.mem_nhds hpU] with x hx
  refine ⟨fun hxS => subset_affineSpan ℝ S hxS, fun cEa => ?_⟩
  have hxi : (⟨x, cEa⟩ : affineSpan ℝ S) ∈
      interior ((Subtype.val : affineSpan ℝ S → E) ⁻¹' S) := hUeq.subset hx
  exact (show (⟨x, cEa⟩ : affineSpan ℝ S) ∈
    (Subtype.val : affineSpan ℝ S → E) ⁻¹' S from interior_subset hxi)
end Set
end
section
open Set
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
variable {A X : Type*} [Qa A] [CompactSpace A] [Qa X]
theorem Continuous.aaqs {f : A × I → X}
    (hf : Qf f) {W : Set X} (hW : IsOpen W)
    (hzero : ∀ a : A, f (a, ⟨0, le_rfl, zero_le_one⟩) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (a : A) (t : I), (t : ℝ) ≤ δ → f (a, t) ∈ W := by
  let u : A × J → A × I := fun z =>
    (z.1, ⟨|(z.2 : ℝ)|, abs_nonneg _, abs_le.mpr z.2.property⟩)
  have hu : Qf u := by
    apply Continuous.prodMk continuous_fst
    exact (continuous_abs.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hbase (a : A) : (f ∘ u) (a, ⟨0, by norm_num⟩) ∈ W := by
    simpa [u, -Set.Icc.mk_zero] using hzero a
  obtain ⟨δ, hδ, aqC, aa9⟩ :=
    (hf.comp hu).ciJ hW hbase
  refine ⟨δ, hδ, aqC, ?_⟩
  intro a t ht
  have htJ : (t : ℝ) ∈ J := ⟨by linarith [t.property.1], t.property.2⟩
  have htδ : |(t : ℝ)| ≤ δ := by rwa [abs_of_nonneg t.property.1]
  have h := aa9 a ⟨t, htJ⟩ htδ
  simpa [u, abs_of_nonneg t.property.1] using h
theorem Topology.IsEmbedding.aaqt {f : A × I → X}
    (hf : Topology.IsEmbedding f) {W : Set X} (hW : IsOpen W)
    (hzero : ∀ a : A, f (a, ⟨0, le_rfl, zero_le_one⟩) ∈ W)
    (b7D : W ⊆ range f) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ (a : A) (t : I), (t : ℝ) ≤ δ → f (a, t) ∈ W) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen (f '' {z : A × I | (z.2 : ℝ) < ε}) := by
  obtain ⟨δ, hδ, aqC, aa9⟩ :=
    hf.continuous.aaqs hW hzero
  refine ⟨δ, hδ, aqC, aa9, ?_⟩
  intro ε _ hεδ
  have hopen : IsOpen {z : A × I | (z.2 : ℝ) < ε} :=
    isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)
  apply hf.isInducing.df1 hopen hW _ b7D
  rintro _ ⟨z, hz, rfl⟩
  exact aa9 z.1 z.2 (le_trans (le_of_lt hz) hεδ)
end
section
open Set
local notation "J" => Icc (-1 : ℝ) 1
variable {A X : Type*} [Qa A] [CompactSpace A] [Qa X]
theorem Topology.IsEmbedding.aaqq {f : A × J → X}
    (hf : Topology.IsEmbedding f) {W : Set X} (hW : IsOpen W)
    (hzero : ∀ a : A, f (a, ⟨0, by norm_num⟩) ∈ W)
    (b7D : W ⊆ range f) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ (a : A) (t : J), |(t : ℝ)| ≤ δ → f (a, t) ∈ W) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen (f '' {z : A × J | |(z.2 : ℝ)| < ε}) := by
  obtain ⟨δ, hδ, aqC, aa9⟩ :=
    hf.continuous.ciJ hW hzero
  refine ⟨δ, hδ, aqC, aa9, ?_⟩
  intro ε _ hεδ
  have hopen : IsOpen {z : A × J | |(z.2 : ℝ)| < ε} :=
    isOpen_Iio.preimage (continuous_abs.comp (continuous_subtype_val.comp continuous_snd))
  apply hf.isInducing.df1 hopen hW _ b7D
  rintro _ ⟨z, hz, rfl⟩
  exact aa9 z.1 z.2 (le_trans (le_of_lt hz) hεδ)
end
section
open Set
namespace Topology
variable {X : Type*} [Qa X]
theorem cU7 {P : Set X} {x y : X}
    (hx : x ∈ P) (hy : y ∈ P) :
    y ∈ connectedComponentIn P x ↔
      ConnectedComponents.mk (⟨y, hy⟩ : P) = ConnectedComponents.mk (⟨x, hx⟩ : P) := by
  rw [connectedComponentIn_eq_image hx, ConnectedComponents.coe_eq_coe']
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hz' : z = (⟨y, hy⟩ : P) := Subtype.ext hzy
    exact hz' ▸ hz
  · intro hyc
    exact ⟨⟨y, hy⟩, hyc, rfl⟩
theorem qVD {P D : Set X}
    (hP : IsClosed P) (hD : IsClosed D) (hDc : IsConnected D)
    (hPD : IsConnected (P ∩ D)) {x y : X} (hx : x ∈ P) (hy : y ∈ P) :
    y ∈ connectedComponentIn (P ∪ D) x ↔ y ∈ connectedComponentIn P x := by
  obtain ⟨H, hH⟩ := kgm hP hD hDc hPD
  rw [cU7 (P := P ∪ D) (x := x) (y := y)
      (Or.inl hx) (Or.inl hy),
    cU7 (P := P) (x := x) (y := y) hx hy,
    ← hH ⟨y, hy⟩, ← hH ⟨x, hx⟩]
  exact H.injective.eq_iff
end Topology
end
section
open Set
open scoped unitInterval
namespace Poincare.Topology
variable {E Y : Type*} [Qa E] [Qa Y]
theorem aaYc {P H : Set E}
    (hP : IsClosed P) (hH : IsClosed H)
    (C : (Y × unitInterval) ≃ₜ H)
    (aph : ∀ z : Y × unitInterval,
      (C z : E) ∈ P ↔ z.2 = 0 ∨ z.2 = 1) :
    ∃ f : C((P ∪ H : Set E), Qb (1 : ℝ)),
      (∀ x : P, f ⟨x, Or.inl x.property⟩ = 0) ∧
      ∀ z : Y × unitInterval,
        f ⟨C z, Or.inr (C z).property⟩ = ((z.2 : ℝ) : Qb (1 : ℝ)) := by
  classical
  let g : E → Qb (1 : ℝ) := fun x =>
    if hx : x ∈ H then (((C.symm ⟨x, hx⟩).2 : ℝ) : Qb (1 : ℝ)) else 0
  have hgH (z : Y × unitInterval) :
      g (C z) = ((z.2 : ℝ) : Qb (1 : ℝ)) := by
    simp only [g, dif_pos (C z).property, C.symm_apply_apply]
  have hgP (x : E) (hx : x ∈ P) : g x = 0 := by
    by_cases hxH : x ∈ H
    · let z := C.symm ⟨x, hxH⟩
      have hz : (C z : E) = x := congrArg Subtype.val (C.apply_symm_apply ⟨x, hxH⟩)
      rw [← hz, hgH]
      rcases (aph z).mp (hz.symm ▸ hx) with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp [g, hxH]
  have hgPc : Qg g P := continuousOn_const.congr (fun x hx => hgP x hx)
  have hgHc : Qg g H := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Qf (fun x : H => g x)
    have heq : (fun x : H => g x) =
        (fun x : H => (((C.symm x).2 : ℝ) : Qb (1 : ℝ))) := by
      funext x
      simp [g, x.property]
    rw [heq]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_subtype_val.comp (continuous_snd.comp C.symm.continuous))
  refine ⟨⟨fun x => g x, (hgPc.union_of_isClosed hgHc hP hH).domRestrict⟩,
    fun x => hgP x x.property, hgH⟩
theorem qZE [Nonempty Y] {P H : Set E}
    (hP : IsClosed P) (hH : IsClosed H) (hPc : IsPathConnected P)
    (C : (Y × unitInterval) ≃ₜ H)
    (aph : ∀ z : Y × unitInterval,
      (C z : E) ∈ P ↔ z.2 = 0 ∨ z.2 = 1) :
    ∃ f : C((P ∪ H : Set E), Qb (1 : ℝ)),
      (∀ x : P, f ⟨x, Or.inl x.property⟩ = 0) ∧
      (∀ z : Y × unitInterval,
        f ⟨C z, Or.inr (C z).property⟩ = ((z.2 : ℝ) : Qb (1 : ℝ))) ∧
      ∃ (x : (P ∪ H : Set E)) (hx : f x = 0) (gamma : Path x x),
        ((gamma.map f.continuous).cast hx.symm hx.symm).Homotopic
          (AddCircle.bGW 1) ∧
        ¬ gamma.Homotopic (Path.refl x) := by
  classical
  obtain ⟨f, hfP, hfH⟩ := aaYc hP hH C aph
  let y : Y := Classical.choice inferInstance
  let x0 : (P ∪ H : Set E) := ⟨C (y, 0), Or.inr (C (y, 0)).property⟩
  let x1 : (P ∪ H : Set E) := ⟨C (y, 1), Or.inr (C (y, 1)).property⟩
  have qZF : (x0 : E) ∈ P := (aph (y, 0)).mpr (Or.inl rfl)
  have qZG : (x1 : E) ∈ P := (aph (y, 1)).mpr (Or.inr rfl)
  have hf0 : f x0 = 0 := hfP ⟨x0, qZF⟩
  have hf1 : f x1 = 0 := hfP ⟨x1, qZG⟩
  let core : Path x0 x1 := {
    toFun := fun t => ⟨C (y, t), Or.inr (C (y, t)).property⟩
    continuous_toFun := (continuous_subtype_val.comp
      (C.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
    source' := rfl
    target' := rfl }
  let : PathConnectedSpace P := isPathConnected_iff_pathConnectedSpace.mp hPc
  let qZH : Path (⟨x1, qZG⟩ : P) ⟨x0, qZF⟩ := PathConnectedSpace.somePath _ _
  let back : Path x1 x0 := qZH.map
    (show Continuous (fun x : P => (⟨x, Or.inl x.property⟩ : (P ∪ H : Set E))) from
      continuous_subtype_val.subtype_mk _)
  have lP : (core.map f.continuous).cast hf0.symm hf1.symm =
      AddCircle.bGW 1 := by
    ext t
    change f ⟨C (y, t), Or.inr (C (y, t)).property⟩ = _
    simpa only [AddCircle.bGW, Path.coe_mk_mk, mul_one] using hfH (y, t)
  have wL : (back.map f.continuous).cast hf1.symm hf0.symm = Path.refl 0 := by
    ext t
    exact hfP (qZH t)
  let gamma := core.trans back
  have kN : (gamma.map f.continuous).cast hf0.symm hf0.symm =
      (AddCircle.bGW 1).trans (Path.refl 0) := by
    rw [Path.map_trans, Path.cast_trans _ _ hf0.symm hf1.symm hf0.symm, lP, wL]
  have p8 : ((gamma.map f.continuous).cast hf0.symm hf0.symm).Homotopic
      (AddCircle.bGW 1) := by
    rw [kN]
    exact Path.Homotopic.trans_refl _
  refine ⟨f, hfP, hfH, x0, hf0, gamma, p8, ?_⟩
  intro aag
  have h := (aag.map f).pathCast hf0.symm hf0.symm
  have hrefl : ((Path.refl x0).map f.continuous).cast hf0.symm hf0.symm =
      Path.refl 0 := by
    ext t
    exact hf0
  rw [hrefl] at h
  exact AddCircle.f55 1 (p8.symm.trans h)
theorem aaYf [Nonempty Y] {P H : Set E}
    (hP : IsClosed P) (hH : IsClosed H) (hPc : IsPathConnected P)
    (C : (Y × unitInterval) ≃ₜ H)
    (aph : ∀ z : Y × unitInterval,
      (C z : E) ∈ P ↔ z.2 = 0 ∨ z.2 = 1) :
    ¬ SimplyConnectedSpace (P ∪ H : Set E) := by
  obtain ⟨_, _, _, x, _, gamma, _, hnontrivial⟩ :=
    qZE hP hH hPc C aph
  intro h
  exact hnontrivial ((simply_connected_iff_loops_nullhomotopic.mp h).2 x gamma)
end Poincare.Topology
end
section
open Set
namespace Homeomorph
variable {X Y : Type*} [Qa X] [Qa Y]
  {R D : Set X} {Q : Set Y}
theorem kgV (C : R ≃ₜ Q)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C x : Y) ∈ frontier Q)
    (hDR : D ⊆ R) (x : R) :
    (C x : Y) ∈ interior ((Subtype.val : Q → Y) ''
      (C '' ((Subtype.val : R → X) ⁻¹' D))) ↔ (x : X) ∈ interior D := by
  let T : Set Q := C '' ((Subtype.val : R → X) ⁻¹' D)
  let E : Set Y := (Subtype.val : Q → Y) '' T
  have hEQ : E ⊆ Q := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hpre : (Subtype.val : Q → Y) ⁻¹' E = T := by
    ext y
    simp only [E, mem_preimage, mem_image, Subtype.val_inj, exists_eq_right]
  have bkd : (C x : Y) ∈ interior Q ↔ (x : X) ∈ interior R := by
    rw [mem_interior_iff_notMem_frontier (C x).property,
      mem_interior_iff_notMem_frontier x.property]
    exact not_congr (hmark x).symm
  have hrel : C x ∈ interior ((Subtype.val : Q → Y) ⁻¹' E) ↔
      x ∈ interior ((Subtype.val : R → X) ⁻¹' D) := by
    rw [hpre, show T = C '' ((Subtype.val : R → X) ⁻¹' D) from rfl,
      ← C.image_interior]
    exact C.injective.mem_set_image
  change (C x : Y) ∈ interior E ↔ (x : X) ∈ interior D
  constructor
  · intro hx
    have hxQ := interior_mono hEQ hx
    exact (iQp x (bkd.mp hxQ)).mp
      (hrel.mp (preimage_interior_subset_interior_preimage continuous_subtype_val hx))
  · intro hx
    have hxR := interior_mono hDR hx
    exact (iQp (C x) (bkd.mpr hxR)).mp
      (hrel.mpr (preimage_interior_subset_interior_preimage continuous_subtype_val hx))
theorem aaYJ (C : R ≃ₜ Q)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C x : Y) ∈ frontier Q)
    (hDR : D ⊆ R) :
    interior ((Subtype.val : Q → Y) '' (C '' ((Subtype.val : R → X) ⁻¹' D))) =
      (Subtype.val : Q → Y) '' (C '' ((Subtype.val : R → X) ⁻¹' interior D)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨_, ⟨x, _, rfl⟩, rfl⟩ := interior_subset hy
    exact ⟨C x, ⟨x, (C.kgV hmark hDR x).mp hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (C.kgV hmark hDR x).mpr hx
theorem aaYK (C : R ≃ₜ Q) (hQ : IsClosed Q)
    (hDR : closure D ⊆ R) :
    closure ((Subtype.val : Q → Y) '' (C '' ((Subtype.val : R → X) ⁻¹' D))) =
      (Subtype.val : Q → Y) '' (C '' ((Subtype.val : R → X) ⁻¹' closure D)) := by
  rw [hQ.isClosedMap_subtype_val.closure_image_eq_of_continuous continuous_subtype_val,
    ← C.image_closure, Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by simpa using subset_closure.trans hDR)]
theorem aaYL (C : R ≃ₜ Q) (hQ : IsClosed Q) (hD : IsClosed D)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C x : Y) ∈ frontier Q)
    (hDR : D ⊆ R) :
    frontier ((Subtype.val : Q → Y) '' (C '' ((Subtype.val : R → X) ⁻¹' D))) =
      (Subtype.val : Q → Y) '' (C '' ((Subtype.val : R → X) ⁻¹' frontier D)) := by
  have hclosed : IsClosed ((Subtype.val : Q → Y) ''
      (C '' ((Subtype.val : R → X) ⁻¹' D))) :=
    hQ.isClosedMap_subtype_val _ (C.isClosedMap _ (hD.preimage continuous_subtype_val))
  rw [hclosed.frontier_eq, hD.frontier_eq]
  ext y
  constructor
  · rintro ⟨⟨_, ⟨x, hxD, rfl⟩, rfl⟩, hxI⟩
    exact ⟨C x, ⟨x, ⟨hxD, fun hx => hxI
      ((C.kgV hmark hDR x).mpr hx)⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, ⟨hxD, hxI⟩, rfl⟩, rfl⟩
    exact ⟨⟨C x, ⟨x, hxD, rfl⟩, rfl⟩,
      fun hx => hxI ((C.kgV hmark hDR x).mp hx)⟩
end Homeomorph
end
section
open Set
open Metric (ball mem_ball_self isOpen_ball)
namespace OpenPartialHomeomorph
variable {E F : Type*} [Qc E] [Qe ℝ E]
  [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
private theorem qQw
    (f : Qd E F) (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hB : B.linear ≠ 0) {p : E} (hp : p ∈ f.source) (hpB : B (f p) = 0)
    {U S : Set E} (hU : IsOpen U) (hpU : p ∈ U)
    (hzero : ∀ x ∈ U ∩ f.source, A x = 0 ↔ B (f x) = 0)
    (hn : p ∈ closure (S ∩ {x | A x < 0}))
    (hs : p ∈ closure (S ∩ {x | 0 < A x})) :
    f p ∈ closure ((f '' (S ∩ f.source)) ∩ {x | B x < 0}) := by
  apply mem_closure_iff.mpr
  intro V hV hpV
  have hO : IsOpen (U ∩ (f.source ∩ f ⁻¹' V)) :=
    hU.inter (f.isOpen_inter_preimage hV)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO p ⟨hpU, hp, hpV⟩
  have chN : ball p r ⊆ f.source := fun x hx => (hball hx).2.1
  have himage : IsOpen (f '' ball p r) :=
    f.isOpen_image_of_subset_source isOpen_ball chN
  obtain ⟨q, hq⟩ := (B.linear_surjective_iff.mp (LinearMap.surjective hB)) (-1)
  have htarget : f p ∈ closure {x | B x < 0} := by
    have h := (convex_univ : Convex ℝ (univ : Set F)).egv
      B (mem_univ (f p)) (mem_univ q) (by rw [hq, hpB]; norm_num)
    simpa only [hpB, univ_inter] using h
  obtain ⟨z, ⟨v, hv, rfl⟩, hz⟩ := mem_closure_iff.mp htarget (f '' ball p r)
    himage (mem_image_of_mem f (mem_ball_self hr))
  have hnonzero {x : E} (hx : x ∈ ball p r) (hxA : A x ≠ 0) : B (f x) ≠ 0 :=
    fun h => hxA ((hzero x ⟨(hball hx).1, chN hx⟩).mpr h)
  have hcont : Qg (B ∘ f) (ball p r) :=
    B.continuous_of_finiteDimensional.comp_continuousOn (f.continuousOn.mono chN)
  have aZy : A v ≠ 0 := fun h => hz.ne ((hzero v ⟨(hball hv).1, chN hv⟩).mp h)
  rcases lt_or_gt_of_ne aZy with hvn | hvp
  · obtain ⟨y, azk, hyS, hyA⟩ := mem_closure_iff.mp hn (ball p r)
      isOpen_ball (mem_ball_self hr)
    have hconv : Convex ℝ (ball p r ∩ {x | A x < 0}) :=
      (convex_ball p r).inter ((convex_Iio (0 : ℝ)).affine_preimage A)
    have hyB : B (f y) < 0 := hconv.isPreconnected.gt_of_ne
      (hcont.mono inter_subset_left)
      (fun x hx => hnonzero hx.1 hx.2.ne) ⟨v, ⟨hv, hvn⟩, hz⟩ ⟨azk, hyA⟩
    exact ⟨f y, (hball azk).2.2, ⟨y, ⟨hyS, chN azk⟩, rfl⟩, hyB⟩
  · obtain ⟨y, azk, hyS, hyA⟩ := mem_closure_iff.mp hs (ball p r)
      isOpen_ball (mem_ball_self hr)
    have hconv : Convex ℝ (ball p r ∩ {x | 0 < A x}) :=
      (convex_ball p r).inter ((convex_Ioi (0 : ℝ)).affine_preimage A)
    have hyB : B (f y) < 0 := hconv.isPreconnected.gt_of_ne
      (hcont.mono inter_subset_left)
      (fun x hx => hnonzero hx.1 hx.2.ne') ⟨v, ⟨hv, hvp⟩, hz⟩ ⟨azk, hyA⟩
    exact ⟨f y, (hball azk).2.2, ⟨y, ⟨hyS, chN azk⟩, rfl⟩, hyB⟩
theorem aayO
    (f : Qd E F) (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hB : B.linear ≠ 0) {p : E} (hp : p ∈ f.source) (hpB : B (f p) = 0)
    {U S : Set E} (hU : IsOpen U) (hpU : p ∈ U)
    (hzero : ∀ x ∈ U ∩ f.source, A x = 0 ↔ B (f x) = 0)
    (hn : p ∈ closure (S ∩ {x | A x < 0}))
    (hs : p ∈ closure (S ∩ {x | 0 < A x})) :
    f p ∈ closure ((f '' (S ∩ f.source)) ∩ {x | B x < 0}) ∧
      f p ∈ closure ((f '' (S ∩ f.source)) ∩ {x | 0 < B x}) := by
  refine ⟨f.qQw A B hB hp hpB hU hpU hzero hn hs, ?_⟩
  have hnB : (-B).linear ≠ 0 := by simpa only [AffineMap.neg_linear, neg_ne_zero] using hB
  have eBZ : (-B) (f p) = 0 := by simp only [AffineMap.coe_neg, Pi.neg_apply, hpB, neg_zero]
  have aayP : ∀ x ∈ U ∩ f.source, A x = 0 ↔ (-B) (f x) = 0 := by
    intro x hx
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hzero x hx
  simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_zero] using
    f.qQw A (-B) hnB hp eBZ hU hpU aayP hn hs
end OpenPartialHomeomorph
namespace AffineMap
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem aayQ
    (A C : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    {p u : E} (hpA : A p = 0) (hpC : C p = 0)
    (huA : A u = 0) (huC : C u ≠ 0) :
    p ∈ closure ({x | C x = 0} ∩ {x | A x < 0}) ∧
      p ∈ closure ({x | C x = 0} ∩ {x | 0 < A x}) := by
  have hdiff (B : E →ᵃ[ℝ] ℝ) (x y : E) : B.linear (x - y) = B x - B y := by
    simpa only [vsub_eq_sub] using B.linearMap_vsub x y
  let z := u - p
  have hzA : A.linear z = 0 := by rw [hdiff, huA, hpA, sub_self]
  have hzC : C.linear z ≠ 0 := by simpa only [z, hdiff, hpC, sub_zero] using huC
  obtain ⟨v, hv⟩ := LinearMap.surjective hA (1 : ℝ)
  let w := v - (C.linear v / C.linear z) • z
  have hwA : A.linear w = 1 := by
    simp only [w, map_sub, map_smul, hzA, smul_eq_mul, mul_zero, sub_zero, hv]
  have hwC : C.linear w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hzC, sub_self]
  have hadd (B : E →ᵃ[ℝ] ℝ) (v : E) : B (p + v) = B p + B.linear v := by
    simpa only [vadd_eq_add, add_comm] using B.map_vadd p v
  have gRK : A (p + -w) = -1 := by rw [hadd, map_neg, hwA, hpA, zero_add]
  have mHz : A (p + w) = 1 := by rw [hadd, hwA, hpA, zero_add]
  have aayR : C (p + -w) = 0 := by rw [hadd, map_neg, hwC, hpC, neg_zero, zero_add]
  have aayS : C (p + w) = 0 := by rw [hadd, hwC, hpC, zero_add]
  have hcv : Convex ℝ {x | C x = 0} := (convex_singleton (0 : ℝ)).affine_preimage C
  have hn := hcv.egv A hpC aayR
    (by rw [gRK, hpA]; norm_num)
  have hp := hcv.eB0 A hpC aayS
    (by rw [mHz, hpA]; norm_num)
  simpa only [hpA] using And.intro hn hp
end AffineMap
namespace AffineMap
theorem eBJ
    {E F : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qc F] [Qe ℝ F]
    (f : E →ᵃ[ℝ] F) (s : Set E) (hf : InjOn f (affineSpan ℝ s)) :
    intrinsicInterior ℝ (f '' s) = f '' intrinsicInterior ℝ s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let A := affineSpan ℝ s
  let B := affineSpan ℝ (f '' s)
  let : Nonempty A := ⟨⟨hs.choose, subset_affineSpan ℝ s hs.choose_spec⟩⟩
  let : Nonempty B := ⟨⟨f hs.choose,
    subset_affineSpan ℝ (f '' s) (mem_image_of_mem f hs.choose_spec)⟩⟩
  have hmap : A.map f = B := AffineSubspace.map_span f s
  let g : A →ᵃ[ℝ] B := f.restrict hmap.le
  have hginj : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (hf x.property y.property (congrArg Subtype.val hxy))
  let e : A ≃ᵃ[ℝ] B := AffineEquiv.ofBijective
    ⟨hginj, AffineMap.restrict.surjective f hmap⟩
  let h := e.toContinuousAffineEquiv.toHomeomorph
  have hpre : h '' (Subtype.val ⁻¹' s : Set A) =
      (Subtype.val ⁻¹' (f '' s) : Set B) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨⟨x, subset_affineSpan ℝ s hx⟩, hx, ?_⟩
      exact Subtype.ext hxy
  change Subtype.val '' interior (Subtype.val ⁻¹' (f '' s) : Set B) =
    f '' (Subtype.val '' interior (Subtype.val ⁻¹' s : Set A))
  rw [← hpre, ← h.image_interior, image_image, image_image]
  rfl
end AffineMap
end
section
open CategoryTheory Limits
open scoped BigOperators Simplicial
universe u v
namespace PoincareMT.aY.a2b
variable {K : Type v} [Field K] {V I : Type*} [Fintype V] [Fintype I]
  [Qk V] [Qk I]
noncomputable def e1b {X : TopCat.{u}} {a b : X} (p : Path a b) :
    (TopCat.toSSet.obj X) _⦋1⦌ :=
  (X.toSSetObjEquiv _).symm
    (p.toContinuousMap.comp ⟨stdSimplexHomeomorphUnitInterval,
      stdSimplexHomeomorphUnitInterval.continuous⟩)
theorem qQ2 {X : TopCat.{u}} {a b : X} (p : Path a b) :
    (TopCat.toSSet.obj X).δ 0 (e1b p) =
      Poincare.Topology.aPm X 0 b := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  rw [TopCat.toSSetObjEquiv_δ_apply]
  change p (stdSimplexHomeomorphUnitInterval
    (stdSimplex.map (0 : Fin 2).succAbove z)) = b
  have hz : stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (0 : Fin 2).succAbove z) = 1 := by
    apply Subtype.ext
    norm_num [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc,
      stdSimplex.map, FunOnFinite.linearMap_apply_apply, Finset.filter_singleton]
  rw [hz, p.target]
theorem qQ3 {X : TopCat.{u}} {a b : X} (p : Path a b) :
    (TopCat.toSSet.obj X).δ 1 (e1b p) =
      Poincare.Topology.aPm X 0 a := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  rw [TopCat.toSSetObjEquiv_δ_apply]
  change p (stdSimplexHomeomorphUnitInterval
    (stdSimplex.map (1 : Fin 2).succAbove z)) = a
  have hz : stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (1 : Fin 2).succAbove z) = 0 := by
    apply Subtype.ext
    simp [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc,
      stdSimplex.map, FunOnFinite.linearMap_apply_apply]
  rw [hz, p.source]
variable (A : ModuleCat.{u} K) (X : TopCat.{u})
noncomputable def mIi (a : V → X) :
    (V → K) →ₗ[K] (A ⟶ ((TopCat.toSSet.obj X).chainComplex A).X 0) :=
  ∑ v, (LinearMap.proj v).smulRight ((TopCat.toSSet.obj X).ιChainComplex
    (Poincare.Topology.aPm X 0 (a v)))
noncomputable def iOe (ends : I → Bool → V) (a : V → X)
    (p : ∀ i, Path (a (ends i false)) (a (ends i true))) :
    (I → K) →ₗ[K] (A ⟶ ((TopCat.toSSet.obj X).chainComplex A).X 1) :=
  ∑ i, (LinearMap.proj i).smulRight ((TopCat.toSSet.obj X).ιChainComplex
    (e1b (p i)))
theorem aaAJ (a : V → X) (v : V) :
    mIi A X a (Pi.single v 1) =
      (TopCat.toSSet.obj X).ιChainComplex
        (Poincare.Topology.aPm X 0 (a v)) := by
  simp [mIi, LinearMap.sum_apply, Pi.single_apply]
omit [Qk I] in
theorem aaAK (ends : I → Bool → V) (a : V → X)
    (p : ∀ i, Path (a (ends i false)) (a (ends i true))) (c : I → K) :
    iOe A X ends a p c ≫ ((TopCat.toSSet.obj X).chainComplex A).d 1 0 =
      mIi A X a (ccY ends c) := by
  simp only [iOe, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, Preadditive.sum_comp, Linear.smul_comp,
    SSet.ιChainComplex_d, mHQ, map_sum, map_smul, map_sub,
    aaAJ]
  simp [Fin.sum_univ_succ, qQ2, qQ3, sub_eq_add_neg]
omit [Qk I] in
theorem aaAL (ends : I → Bool → V) (a : V → X)
    (p : ∀ i, Path (a (ends i false)) (a (ends i true)))
    (c : LinearMap.ker (ccY (K := K) ends)) :
    iOe A X ends a p c ≫ ((TopCat.toSSet.obj X).chainComplex A).d 1 0 = 0 := by
  rw [aaAK, c.property, map_zero]
noncomputable def mH6 (ends : I → Bool → V) (a : V → X)
    (p : ∀ i, Path (a (ends i false)) (a (ends i true))) :
    LinearMap.ker (ccY (K := K) ends) →ₗ[K]
      (A ⟶ ((TopCat.toSSet.obj X).chainComplex A).cycles 1) where
  toFun c := ((TopCat.toSSet.obj X).chainComplex A).liftCycles
    (iOe A X ends a p c) 0 (by simp)
    (aaAL A X ends a p c)
  map_add' c d := by
    apply (cancel_mono (((TopCat.toSSet.obj X).chainComplex A).iCycles 1)).mp
    simp only [Preadditive.add_comp, HomologicalComplex.liftCycles_i,
      Submodule.coe_add, map_add]
  map_smul' r c := by
    apply (cancel_mono (((TopCat.toSSet.obj X).chainComplex A).iCycles 1)).mp
    simp only [Linear.smul_comp, HomologicalComplex.liftCycles_i,
      Submodule.coe_smul, map_smul, RingHom.id_apply]
noncomputable def qQR (ends : I → Bool → V) (a : V → X)
    (p : ∀ i, Path (a (ends i false)) (a (ends i true))) :
    LinearMap.ker (ccY (K := K) ends) →ₗ[K]
      (A ⟶ (TopCat.toSSet.obj X).homology A 1) where
  toFun c := mH6 A X ends a p c ≫
    ((TopCat.toSSet.obj X).chainComplex A).homologyπ 1
  map_add' c d := by simp only [map_add, Preadditive.add_comp]
  map_smul' r c := by simp only [map_smul, Linear.smul_comp, RingHom.id_apply]
end PoincareMT.aY.a2b
end
section
open Set
namespace PoincareMT.aY
theorem cU4
    {X ι : Type*} [Qa X] [T2Space X] [Finite ι]
    {R : Set X} {U : ι → Set X} (hR : Qh R)
    (hU : ∀ i, IsOpen (U i)) (lU : ∀ i, closure (U i) ⊆ interior R)
    (hdisjoint : Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j)))) :
    Qh (R \ ⋃ i, U i) ∧
      interior (R \ ⋃ i, U i) = interior R \ ⋃ i, closure (U i) ∧
      frontier (R \ ⋃ i, U i) = frontier R ∪ ⋃ i, frontier (U i) ∧
      (∀ i, closure (U i) ∩ (R \ ⋃ j, U j) = frontier (U i)) ∧
      (⋃ i, closure (U i)) ∩ (R \ ⋃ i, U i) = ⋃ i, frontier (U i) ∧
      (⋃ i, closure (U i)) ∪ (R \ ⋃ i, U i) = R ∧
      Pairwise (fun i j => Disjoint (frontier (U i)) (frontier (U j))) ∧
      Disjoint (frontier R) (⋃ i, frontier (U i)) ∧
      frontier R ⊆ R \ ⋃ i, U i := by
  have hopen : IsOpen (⋃ i, U i) := isOpen_iUnion hU
  have hclosure : closure (⋃ i, U i) = ⋃ i, closure (U i) :=
    closure_iUnion_of_finite U
  have cU6 : closure (⋃ i, U i) ⊆ interior R := by
    rw [hclosure]
    exact iUnion_subset lU
  have cW (i : ι) : frontier (U i) = closure (U i) \ U i := by
    rw [frontier, (hU i).interior_eq]
  have efX : frontier (⋃ i, U i) = ⋃ i, frontier (U i) := by
    rw [frontier, hopen.interior_eq, hclosure]
    ext x
    constructor
    · rintro ⟨hx, hxU⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨i, (cW i).symm.subset ⟨hxi, ?_⟩⟩
      exact fun hu => hxU (mem_iUnion.mpr ⟨i, hu⟩)
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      obtain ⟨c7U, aJB⟩ := (cW i).subset hxi
      refine ⟨mem_iUnion.mpr ⟨i, c7U⟩, ?_⟩
      intro hxU
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
      by_cases hij : i = j
      · subst j
        exact aJB hxj
      · exact disjoint_left.mp (hdisjoint hij) c7U (subset_closure hxj)
  obtain ⟨hcompact, hint, fq, adq, hcover, iL8⟩ :=
    eBq hR hopen cU6
  refine ⟨hcompact, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hclosure] using hint
  · simpa only [efX] using fq
  · intro i
    rw [cW i]
    ext x
    constructor
    · rintro ⟨hxi, hxR, hxU⟩
      exact ⟨hxi, fun hu => hxU (mem_iUnion.mpr ⟨i, hu⟩)⟩
    · rintro ⟨hxi, aJB⟩
      refine ⟨hxi, interior_subset (lU i hxi), ?_⟩
      intro hxU
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
      by_cases hij : i = j
      · subst j
        exact aJB hxj
      · exact disjoint_left.mp (hdisjoint hij) hxi (subset_closure hxj)
  · simpa only [hclosure, efX] using adq
  · simpa only [hclosure] using hcover
  · intro i j hij
    exact (hdisjoint hij).mono frontier_subset_closure frontier_subset_closure
  · simpa only [efX] using iL8
  · intro x hx
    refine ⟨hR.isClosed.frontier_subset hx, ?_⟩
    intro hxU
    exact hx.2 (cU6 (subset_closure hxU))
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem qLX
    {X D : Type*} [Qa X] [Qa D] [CompactSpace D]
    (p : D × unitInterval → X) (hp : Qf p) {F : Set X} (hF : IsClosed F)
    (rP : ∀ z, (z.2 = 0 ∨ z.2 = 1) → p z ∉ F) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      (∀ z, p z ∈ F → δ < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1-δ) ∧
      ∀ z, ((z.2 : ℝ) = δ ∨ (z.2 : ℝ) = 1-δ) → p z ∉ F := by
  let bad := p ⁻¹' F
  have hbad : Qh bad := (hF.preimage hp).isCompact
  have hpos (z : D × unitInterval) (hz : z ∈ bad) : 0 < (z.2 : ℝ) := by
    apply lt_of_le_of_ne z.2.property.1
    intro heq
    exact rP z (Or.inl (Subtype.ext heq.symm)) hz
  have hlt (z : D × unitInterval) (hz : z ∈ bad) : (z.2 : ℝ) < 1 := by
    apply lt_of_le_of_ne z.2.property.2
    intro heq
    exact rP z (Or.inr (Subtype.ext heq)) hz
  have nW : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ bad, a ≤ (z.2 : ℝ) :=
    hbad.exists_forall_le' (continuous_subtype_val.comp continuous_snd).continuousOn hpos
  have tW : ∃ b : ℝ, b < 1 ∧ ∀ z ∈ bad, (z.2 : ℝ) ≤ b :=
    hbad.exists_forall_le' (α := OrderDual ℝ)
      (show ContinuousOn (fun z : D × unitInterval => (z.2 : ℝ)) bad from
        (continuous_subtype_val.comp continuous_snd).continuousOn) hlt
  obtain ⟨a,ha,aanh⟩ := nW
  obtain ⟨b,hb,hball⟩ := tW
  let δ := min (1/4 : ℝ) (min (a/2) ((1-b)/2))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδa : δ ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (1-b)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have agG (z : D × unitInterval) (hz : p z ∈ F) :
      δ < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1-δ := by
    have kb3 := aanh z hz
    have mDy := hball z hz
    constructor <;> linarith
  refine ⟨δ,hδ,min_le_left _ _,agG,?_⟩
  intro z hz hzF
  have hm := agG z hzF
  rcases hz with hz | hz <;> linarith [hm.1,hm.2]
end PoincareMT.aY
end
section
open Set
namespace Topology
theorem aam9
    {X : Type*} [Qa X] {Q S : Set X} [Qt Q]
    (M : Set X → Prop) (hQ : IsClosed Q) (hS : IsClosed S) (hSc : IsConnected S)
    (a : Bool → X) (ha : ∀ b, a b ∈ Q ∩ S)
    (mDu : Q ∩ S ⊆ connectedComponentIn Q (a false) ∪ connectedComponentIn Q (a true))
    (u : X) (hu : u ∈ Q)
    (hcover : Q = connectedComponentIn Q u ∪
      (connectedComponentIn Q (a false) ∪ connectedComponentIn Q (a true)))
    (H : Bool → Set X) (hH : ∀ b, IsClosed (H b)) (hHc : ∀ b, IsConnected (H b))
    (v : Bool → Bool → X) (hv : ∀ b d, v b d ∈ Q ∩ H b)
    (hv0 : ∀ b, connectedComponentIn Q (v b false) = connectedComponentIn Q u)
    (hv1 : ∀ b, connectedComponentIn Q (v b true) = connectedComponentIn Q (a b))
    (kb2 : ∀ b, Q ∩ H b ⊆
      connectedComponentIn Q (v b false) ∪ connectedComponentIn Q (v b true))
    (aFd : ∀ x ∈ Q ∪ S, ¬ M (connectedComponentIn (Q ∪ S) x))
    (aana : Disjoint (connectedComponentIn Q (a false)) (connectedComponentIn Q (a true)) →
      M (connectedComponentIn Q (a false)) → M (connectedComponentIn Q (a true)) →
      M (connectedComponentIn (Q ∪ S) (a false)))
    (qMd : ∀ b, M (connectedComponentIn (Q ∪ H b) (v b false)) →
      M (connectedComponentIn Q u) ∧ M (connectedComponentIn Q (a b)))
    (aanb : ∀ b, connectedComponentIn Q u = connectedComponentIn Q (a b) →
      ¬ M (connectedComponentIn (Q ∪ H b) (v b false))) :
    ∃ b, ∀ x ∈ Q ∪ H b, ¬ M (connectedComponentIn (Q ∪ H b) x) := by
  classical
  let C := connectedComponentIn Q u
  let D := fun b => connectedComponentIn Q (a b)
  have hsep : D false ≠ D true → ¬ (M (D false) ∧ M (D true)) := by
    intro hne hm
    have hd : Disjoint (D false) (D true) := disjoint_left.mpr (by
      intro x hx hy
      exact hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm))
    exact aFd (a false) (Or.inl (ha false).1) (aana hd hm.1 hm.2)
  have abZ : C ≠ D false → C ≠ D true → ¬ M C := by
    intro h0 h1 hm
    have aanc : u ∉ D false ∪ D true := by
      rintro (hx | hx)
      · exact h0 (connectedComponentIn_eq hx).symm
      · exact h1 (connectedComponentIn_eq hx).symm
    have heq := mDv
      hQ hS hSc (ha false) (ha true) mDu hu aanc
    exact aFd u (Or.inl hu) (heq.symm ▸ hm)
  obtain ⟨b, aOl, aand⟩ :=
    PoincareMT.aY.aalF M C D hsep abZ
  have hbad : ¬ M (connectedComponentIn (Q ∪ H b) (v b false)) := by
    intro hm
    rcases aOl with heq | aane | aanf
    · exact aanb b heq hm
    · exact aane (qMd b hm).1
    · exact aanf (qMd b hm).2
  have dXy := mDw hQ (hH b) (hHc b)
    (hv b false) (hv b true) (kb2 b)
  rw [hv0 b, hv1 b] at dXy
  refine ⟨b, ?_⟩
  intro x hx hm
  by_cases mDx : x ∈ connectedComponentIn (Q ∪ H b) (v b false)
  · exact hbad ((connectedComponentIn_eq mDx).symm ▸ hm)
  have hxQ : x ∈ Q := hx.resolve_right (fun hxH => mDx
    (dXy.symm.subset (Or.inr hxH)))
  have gQO : x ∉ C ∪ D b := fun h => mDx (dXy.symm.subset (Or.inl h))
  have heq := mDv
    hQ (hH b) (hHc b) (hv b false) (hv b true) (kb2 b) hxQ
    (by simpa only [hv0 b, hv1 b] using gQO)
  have bcD : x ∈ D (!b) := by
    have eBw := hcover.subset hxQ
    rcases eBw with hxC | hx0 | hx1
    · exact False.elim (gQO (Or.inl hxC))
    · cases b
      · exact False.elim (gQO (Or.inr hx0))
      · exact hx0
    · cases b
      · exact hx1
      · exact False.elim (gQO (Or.inr hx1))
  rcases aand with hC | hD | aang
  · exact gQO (Or.inl (hC ▸ bcD))
  · exact gQO (Or.inr (hD ▸ bcD))
  · apply aang
    change M (connectedComponentIn Q (a (!b)))
    rw [connectedComponentIn_eq bcD]
    exact heq ▸ hm
end Topology
end
section
open Set
namespace Topology
theorem aamJ
    {X J : Type*} [Qa X] [Finite J]
    {P D : Set X} [Qt P]
    (hP : IsClosed P) (hD : IsClosed D) (hDc : IsConnected D)
    (p : J → Set X) (hp : ∀ i, IsConnected (p i))
    (bwI : P ∩ D = ⋃ i, p i) (a : J → X) (ha : ∀ i, a i ∈ p i) (i : J) :
    connectedComponentIn (P ∪ D) (a i) =
      (⋃ j, connectedComponentIn P (a j)) ∪ D ∧
    ∀ x ∈ P, x ∉ ⋃ j, connectedComponentIn P (a j) →
      connectedComponentIn (P ∪ D) x = connectedComponentIn P x := by
  classical
  have hpP (j : J) : p j ⊆ P :=
    (subset_iUnion p j).trans (bwI.symm.subset.trans inter_subset_left)
  have f5K (j : J) : a j ∈ P ∩ D :=
    bwI.symm.subset (mem_iUnion.mpr ⟨j, ha j⟩)
  let A := ⋃ j, connectedComponentIn P (a j)
  have aph : P ∩ D ⊆ A := by
    rw [bwI]
    apply iUnion_mono
    intro j
    exact (hp j).isPreconnected.subset_connectedComponentIn (ha j) (hpP j)
  have cy4 : IsClosed A := by
    apply isClosed_iUnion_of_finite
    intro j
    rw [connectedComponentIn_eq_image (f5K j).1]
    exact hP.isClosedMap_subtype_val _ isClosed_connectedComponent
  have bGO : IsClosed (P \ A) := by
    have heq : (Subtype.val : P → X) ''
        (⋃ j, connectedComponent (⟨a j, (f5K j).1⟩ : P))ᶜ = P \ A := by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective,
        Subtype.range_val, image_iUnion]
      congr 1
      apply iUnion_congr
      intro j
      exact (connectedComponentIn_eq_image (f5K j).1).symm
    rw [← heq]
    exact hP.isClosedMap_subtype_val _
      (isOpen_iUnion (fun _ => isOpen_connectedComponent)).isClosed_compl
  have hcover : P ∪ D ⊆ (A ∪ D) ∪ (P \ A) := by
    rintro x (hx | hx)
    · by_cases hxA : x ∈ A
      · exact Or.inl (Or.inl hxA)
      · exact Or.inr ⟨hx, hxA⟩
    · exact Or.inl (Or.inr hx)
  have hsep : Disjoint (A ∪ D) (P \ A) := by
    apply disjoint_left.mpr
    rintro x (hxA | hxD) hx
    · exact hx.2 hxA
    · exact hx.2 (aph ⟨hx.1, hxD⟩)
  have j4 : connectedComponentIn (P ∪ D) (a i) ⊆ A ∪ D := by
    have h := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := P ∪ D) (x := a i))
      (A ∪ D) (P \ A) (cy4.union hD) bGO
      ((connectedComponentIn_subset _ _).trans hcover)
      (by rw [hsep.inter_eq, inter_empty])
    rcases h with h | h
    · exact h
    · exact False.elim ((h (mem_connectedComponentIn (Or.inl (f5K i).1))).2
        (mem_iUnion.mpr ⟨i, mem_connectedComponentIn (f5K i).1⟩))
  have hDa : D ⊆ connectedComponentIn (P ∪ D) (a i) :=
    hDc.isPreconnected.subset_connectedComponentIn (f5K i).2 subset_union_right
  have heq : connectedComponentIn (P ∪ D) (a i) = A ∪ D := by
    apply Subset.antisymm j4
    apply union_subset _ hDa
    apply iUnion_subset
    intro j
    have hji := hDa (f5K j).2
    have hsub := connectedComponentIn_mono (a j) (show P ⊆ P ∪ D from subset_union_left)
    rwa [connectedComponentIn_eq hji] at *
  refine ⟨heq, ?_⟩
  intro x hx hxA
  have hnot : x ∉ connectedComponentIn (P ∪ D) (a i) := by
    rw [heq]
    rintro (hx' | hxD)
    · exact hxA hx'
    · exact hxA (aph ⟨hx, hxD⟩)
  have hsub : connectedComponentIn (P ∪ D) x ⊆ P := by
    intro y hy
    rcases connectedComponentIn_subset _ _ hy with hyP | hyD
    · exact hyP
    · have hya := hDa hyD
      have aap := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hya).symm
      exact False.elim (hnot (aap ▸ mem_connectedComponentIn (Or.inl hx)))
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (Or.inl hx)) hsub)
    (connectedComponentIn_mono x subset_union_left)
end Topology
end
section
open Set
namespace PoincareMT.aY
local notation "J" => Icc (-1 : ℝ) 1
theorem aaHc
    {X Y : Type*} [Qa X] [Qa Y]
    {S : Set Y} (hS : Qh S) {N O : Set X}
    (c : Y × ℝ → X) (hc : Qg c (S ×ˢ J))
    (H : (S ×ˢ J) ≃ₜ (c '' (S ×ˢ J)))
    (hH : ∀ z : (S ×ˢ J), (H z : X) = c z)
    (hO : IsOpen O) (hzero : ∀ z ∈ S,c (z,0) ∈ O)
    (hcover : O ∩ N ⊆ c '' (S ×ˢ J))
    (hsign : ∀ z ∈ S ×ˢ J,c z ∈ N ↔ 0 ≤ z.2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      c '' (S ×ˢ Icc (-δ) δ) ⊆ O ∧
      IsOpen ((Subtype.val : N → X) ⁻¹' (c '' (S ×ˢ Ico 0 δ))) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hcc : Qf (fun z : S × J => c ((z.1 : Y),(z.2 : ℝ))) :=
    hc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.property,z.2.property⟩)
  obtain ⟨δ,hδ,aqC,aG1⟩ := hcc.ciJ hO
    (fun z => hzero z z.property)
  have tO : c '' (S ×ˢ Icc (-δ) δ) ⊆ O := by
    rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
    have htJ : t ∈ J := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact aG1 ⟨z,hz⟩ ⟨t,htJ⟩ (abs_le.mpr ht)
  let height : C(c '' (S ×ˢ J),ℝ) :=
    ⟨fun x => ((H.symm x : Y × ℝ).2),
      continuous_snd.comp (continuous_subtype_val.comp H.symm.continuous)⟩
  have ju (z : Y × ℝ) (hz : z ∈ S ×ˢ J) :
      height ⟨c z,mem_image_of_mem c hz⟩ = z.2 := by
    have hh : (⟨c z,mem_image_of_mem c hz⟩ : c '' (S ×ˢ J)) = H ⟨z,hz⟩ :=
      Subtype.ext (hH ⟨z,hz⟩).symm
    change ((H.symm _ : Y × ℝ).2) = z.2
    rw [hh,H.symm_apply_apply]
  obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp
    (isOpen_Iio.preimage height.continuous : IsOpen (height ⁻¹' Iio δ))
  have qUD (x : X) (hx : x ∈ c '' (S ×ˢ J)) :
      x ∈ V ↔ height ⟨x,hx⟩ < δ := by
    change (⟨x,hx⟩ : c '' (S ×ˢ J)) ∈ Subtype.val ⁻¹' V ↔ _
    rw [hVe]
    rfl
  have heq : (Subtype.val : N → X) ⁻¹' (c '' (S ×ˢ Ico 0 δ)) =
      (Subtype.val : N → X) ⁻¹' (O ∩ V) := by
    ext x
    constructor
    · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,hcx⟩
      have htJ : t ∈ J := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hcim : c (z,t) ∈ c '' (S ×ˢ J) := mem_image_of_mem c ⟨hz,htJ⟩
      change (x : X) ∈ O ∩ V
      rw [←hcx]
      exact ⟨tO ⟨(z,t),⟨hz,by linarith [ht.1],ht.2.le⟩,rfl⟩,
        (qUD _ hcim).mpr (by rw [ju _ ⟨hz,htJ⟩]; exact ht.2)⟩
    · rintro ⟨xQ,hxV⟩
      obtain ⟨z,hz,hzx⟩ := hcover ⟨xQ,x.property⟩
      have hzN : c z ∈ N := hzx.symm ▸ x.property
      have hzV : c z ∈ V := hzx.symm ▸ hxV
      have hlt := (qUD _ (mem_image_of_mem c hz)).mp hzV
      rw [ju z hz] at hlt
      exact ⟨z,⟨hz.1,(hsign z hz).mp hzN,hlt⟩,hzx⟩
  exact ⟨δ,hδ,aqC,tO,heq ▸ ((hO.inter hV).preimage continuous_subtype_val)⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaNx
    {X : Type*} [Qa X] {R D : Set X}
    (hD : IsClosed D) (hDR : D ⊆ R) (hreg : closure (interior D) = D) :
    frontier ((Subtype.val : R → X) ⁻¹' closure (R \ D)) =
      (Subtype.val : R → X) ⁻¹' (closure (R \ D) ∩ D) := by
  let d : Set R := (Subtype.val : R → X) ⁻¹' D
  have hd : IsClosed d := hD.preimage continuous_subtype_val
  have l7 : closure (interior d) = d :=
    kfy hD hDR hreg
  have hE : (Subtype.val : R → X) ⁻¹' closure (R \ D) = closure dᶜ := by
    rw [← mND (show R \ D ⊆ R from sdiff_subset)]
    congr 1
    ext x
    exact and_iff_right x.property
  rw [frontier_eq_closure_inter_closure,isClosed_closure.preimage continuous_subtype_val |>.closure_eq]
  have hc : ((Subtype.val : R → X) ⁻¹' closure (R \ D))ᶜ = interior d := by
    rw [hE,← interior_compl,compl_compl]
  rw [hc,l7]
  rfl
end PoincareMT.aY
end
section
open Set
namespace Convex
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem qQb {S : Set E} (hS : Convex ℝ S)
    {x y : E} (hx : x ∈ intrinsicInterior ℝ S) (hy : y ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ intrinsicInterior ℝ S := by
  let P := affineSpan ℝ S
  let pP : P := ⟨x, subset_affineSpan ℝ S (intrinsicInterior_subset hx)⟩
  let : Nonempty P := ⟨pP⟩
  let e : P.direction ≃ᵃⁱ[ℝ] P := AffineIsometryEquiv.vaddConst ℝ pP
  let A : P.direction →ᵃⁱ[ℝ] E := P.subtypeₐᵢ.comp e.toAffineIsometry
  let B : Set P := Subtype.val ⁻¹' S
  let C : Set P.direction := A ⁻¹' S
  have hC : Convex ℝ C := hS.affine_preimage A.toAffineMap
  have himage : A '' interior C = intrinsicInterior ℝ S := by
    change (Subtype.val ∘ e.toHomeomorph) '' interior (e.toHomeomorph ⁻¹' B) =
      Subtype.val '' interior B
    rw [← e.toHomeomorph.preimage_interior]
    calc
      (Subtype.val ∘ e.toHomeomorph) '' (e.toHomeomorph ⁻¹' interior B) =
          Subtype.val '' (e.toHomeomorph '' (e.toHomeomorph ⁻¹' interior B)) := by
        rw [image_image]
        rfl
      _ = Subtype.val '' interior B := by
        rw [e.toHomeomorph.surjective.image_preimage]
  obtain ⟨x', hx', hxx⟩ := himage.symm.subset hx
  let y' := e.symm ⟨y, subset_affineSpan ℝ S hy⟩
  have hyy : A y' = y := by
    change (e (e.symm ⟨y, subset_affineSpan ℝ S hy⟩) : E) = y
    rw [e.apply_symm_apply]
  have hy' : y' ∈ C := by
    change A y' ∈ S
    rwa [hyy]
  apply himage.subset
  refine ⟨a • x' + b • y', hC.combo_interior_self_mem_interior hx' hy' ha hb hab, ?_⟩
  have ha' : a = 1 - b := by linarith
  have oVl : a • x' + b • y' = b • (y' - x') + x' := by
    rw [ha']
    module
  rw [oVl]
  change A.toAffineMap (b • (y' -ᵥ x') +ᵥ x') = _
  rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub]
  change b • (A y' - A x') + A x' = _
  rw [hxx, hyy, ha']
  module
theorem aaoS {S T : Set E}
    (hS : Convex ℝ S) (hT : Convex ℝ T) (hTS : T ⊆ S) :
    Convex ℝ (intrinsicInterior ℝ S ∪ intrinsicInterior ℝ T) := by
  intro x hx y hy a b ha hb hab
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (hS.intrinsicInterior hx hy ha hb hab)
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_smul, one_smul, zero_add]
      exact Or.inr hy
    · exact Or.inl (hS.qQb hx
        (hTS (intrinsicInterior_subset hy)) (lt_of_le_of_ne ha (Ne.symm ha0)) hb hab)
  · by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      rw [hb0, ha1, zero_smul, one_smul, add_zero]
      exact Or.inr hx
    · have h := hS.qQb hy
        (hTS (intrinsicInterior_subset hx)) (lt_of_le_of_ne hb (Ne.symm hb0)) ha
        (by linarith : b + a = 1)
      exact Or.inl (add_comm (b • y) (a • x) ▸ h)
  · exact Or.inr (hT.intrinsicInterior hx hy ha hb hab)
end Convex
end
section
open Set
namespace PoincareMT.aY
theorem aasT
    {E X : Type*} [Qa E] [Zero E]
    [Qa X] [T2Space X]
    {N : Set E} {K : Set X}
    (hKc : IsConnected K) (hN : Qh N)
    (c : E × ℝ → X) (hc : Qg c (N ×ˢ Icc (-1 : ℝ) 1))
    (hi : Topology.IsEmbedding (fun z : (N ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (lU : MapsTo c (N ×ˢ Icc (-a) 0) K)
    (hout : Disjoint (c '' (N ×ˢ Ioo 0 a)) K)
    (hopen : IsOpen (c '' (N ×ˢ Ioo (-a) a))) :
    IsConnected (K \ (c '' (N ×ˢ Ioo (-a) a))) := by
  let A := c '' (N ×ˢ Icc (-a) 0)
  let U := c '' (N ×ˢ Ioc (-a) 0)
  let S := c '' (N ×ˢ {-a})
  let O := c '' (N ×ˢ Ioo (-a) a)
  have hsub : N ×ˢ Icc (-a) (0 : ℝ) ⊆ N ×ˢ Icc (-1) 1 :=
    fun _ hz => ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hAi : Qh A := (hN.prod isCompact_Icc).image_of_continuousOn (hc.mono hsub)
  have hAK : A ⊆ K := by rintro _ ⟨z,hz,rfl⟩; exact lU hz
  have hUA : U ⊆ A := image_mono (prod_mono subset_rfl Ioc_subset_Icc_self)
  have hinj : InjOn c (N ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) hzw)
  have hrel (x : K) : (x : X) ∈ O ↔ (x : X) ∈ U := by
    constructor
    · rintro ⟨z,hz,hzx⟩
      have ht : z.2 ≤ 0 := by
        by_contra ht
        exact disjoint_left.mp hout ⟨z,⟨hz.1,lt_of_not_ge ht,hz.2.2⟩,hzx⟩ x.property
      exact ⟨z,⟨hz.1,hz.2.1,ht⟩,hzx⟩
    · rintro ⟨z,hz,hzx⟩
      exact ⟨z,⟨hz.1,hz.2.1,by linarith [hz.2.2]⟩,hzx⟩
  have hUopen : IsOpen ((Subtype.val : K → X) ⁻¹' U) := by
    have heq : (Subtype.val : K → X) ⁻¹' U = (Subtype.val : K → X) ⁻¹' O := by
      ext x
      exact (hrel x).symm
    rw [heq]
    exact hopen.preimage continuous_subtype_val
  have oW : A \ U = S := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
      have ht : z.2 = -a := le_antisymm (not_lt.mp (fun h => hn ⟨z,⟨hz.1,h,hz.2.2⟩,rfl⟩)) hz.2.1
      exact ⟨z,⟨hz.1,ht⟩,rfl⟩
    · rintro _ ⟨z,⟨hzN,hzt⟩,rfl⟩
      have ht : z.2 = -a := hzt
      have hz : z ∈ N ×ˢ Icc (-a) (0 : ℝ) := ⟨hzN,by rw [ht]; exact ⟨le_rfl,by linarith⟩⟩
      refine ⟨⟨z,hz,rfl⟩,?_⟩
      rintro ⟨w,hw,hwz⟩
      have e0q := congrArg Prod.snd (hinj
        (hsub ⟨hw.1,hw.2.1.le,hw.2.2⟩) (hsub hz) hwz)
      linarith [hw.2.1]
  obtain ⟨k,hk,hleft,_,iNB⟩ := hi.dth
  let r0 : X → X := fun x => c ((k x).1,-a)
  have hr0 : Qg r0 A := by
    apply hc.comp ((hk.mono (image_mono hsub)).fst.prodMk continuousOn_const)
    intro x hx
    exact ⟨(iNB (image_mono hsub hx)).1,by linarith,by linarith⟩
  have aLk : MapsTo r0 A S := fun x hx =>
    ⟨((k x).1,-a),⟨(iNB (image_mono hsub hx)).1,rfl⟩,rfl⟩
  have a2N : EqOn r0 id S := by
    rintro _ ⟨z,⟨hzN,hzt⟩,rfl⟩
    have ht : z.2 = -a := hzt
    have hz : z ∈ N ×ˢ Icc (-1 : ℝ) 1 := ⟨hzN,by rw [ht]; constructor <;> linarith⟩
    change c ((k (c z)).1,-a) = c z
    rw [hleft z hz]
    exact congrArg c (Prod.ext rfl ht.symm)
  obtain ⟨r,hr,hrange,_⟩ := qPc hAi.isClosed hAK hUA hUopen oW r0 hr0 aLk a2N
  have heq : K \ O = K \ U := by
    ext x
    exact ⟨fun h => ⟨h.1,fun hx => h.2 ((hrel ⟨x,h.1⟩).mpr hx)⟩,
      fun h => ⟨h.1,fun hx => h.2 ((hrel ⟨x,h.1⟩).mp hx)⟩⟩
  rw [heq,←hrange]
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hKc
  exact isConnected_range hr
end PoincareMT.aY
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aY.aeQ
theorem aaVk
    {X Y : Type*} [Qa X] [T2Space X] [CompactSpace X]
    [Qa Y] [T2Space Y]
    {f : X → Y} (hf : Qf f) {y : Y} (hfinite : (f ⁻¹' {y}).Finite)
    {γ : ℝ → X} {ε : ℝ} (hε : 0 < ε) (hγ : Qg γ (Ioo 0 ε))
    (r8 : Tendsto (f ∘ γ) (𝓝[>] 0) (𝓝 y)) :
    ∃ x : X, f x = y ∧ Tendsto γ (𝓝[>] 0) (𝓝 x) := by
  have aiS {x : X} (hx : MapClusterPt x (𝓝[>] 0) γ) : f x = y := by
    apply eq_of_nhds_neBot
    exact hx.map hf.continuousAt (by simpa only [Tendsto, map_map] using r8)
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace (map γ (𝓝[>] (0 : ℝ)))
  refine ⟨x,aiS hx,tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_⟩
  apply mNa hf hfinite (aiS hz) (aiS hx)
  intro V hV hyV
  obtain ⟨δ,hδ,hδV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (r8 (hV.mem_nhds hyV))
  let e := min ε δ
  have he : 0 < e := lt_min hε hδ
  have ahG : Ioo 0 e ∈ 𝓝[>] (0 : ℝ) := (nhdsGT_basis 0).mem_of_mem he
  have himage : γ '' Ioo 0 e ∈ map γ (𝓝[>] (0 : ℝ)) :=
    Filter.image_mem_map ahG
  refine ⟨γ '' Ioo 0 e,
    isPreconnected_Ioo.image γ (hγ.mono (Ioo_subset_Ioo_right (min_le_left _ _))),
    ?_,hz.mem_closure_of_mem _ himage,hx.mem_closure_of_mem _ himage⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hδV ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
theorem aaVl
    {X Y : Type*} [Qa X] [T2Space X] [CompactSpace X]
    [Qa Y] [T2Space Y]
    {D : Set X} {B : Set Y} {f : X → Y} (hf : Qf f)
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    {γ : ℝ → Y} {ε : ℝ} (hε : 0 < ε)
    (hγ : Qg γ (Ioo 0 ε)) (hγ0 : Qp γ 0)
    (az2 : ∀ t ∈ Ioo 0 ε, γ t ∈ B)
    (hfinite : (f ⁻¹' {γ 0}).Finite) :
    ∃ (x : X) (η : ℝ → X), f x = γ 0 ∧ Tendsto η (𝓝[>] 0) (𝓝 x) ∧
      ∀ t (ht : t ∈ Ioo 0 ε), η t = H.symm ⟨γ t,az2 t ht⟩ := by
  classical
  have kF : ε / 2 ∈ Ioo 0 ε := by constructor <;> linarith
  let x₀ : X := H.symm ⟨γ (ε / 2),az2 _ kF⟩
  let η (t : ℝ) : X := if ht : t ∈ Ioo 0 ε then
    H.symm ⟨γ t,az2 t ht⟩ else x₀
  have dCr (t : ℝ) (ht : t ∈ Ioo 0 ε) :
      η t = H.symm ⟨γ t,az2 t ht⟩ := dif_pos ht
  have hη : Qg η (Ioo 0 ε) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := continuous_subtype_val.comp (H.symm.continuous.comp
      (hγ.domRestrict.subtype_mk (fun t => az2 t t.property)))
    exact h.congr (fun t => (dCr t t.property).symm)
  have r8 : Tendsto (f ∘ η) (𝓝[>] 0) (𝓝 (γ 0)) := by
    apply (hγ0.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(nhdsGT_basis 0).mem_of_mem hε] with t ht
    change γ t = f (η t)
    rw [dCr t ht,hH,H.apply_symm_apply]
  obtain ⟨x,hx,hηx⟩ := aaVk hf hfinite hε hη r8
  exact ⟨x,η,hx,hηx,dCr⟩
end PoincareMT.aY.aeQ
end
section
open Set
namespace AddCircle
theorem iZz (p : ℝ) [Fact (0 < p)]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p) :
    (interior (nV p a b))ᶜ = nV p b (a + p) := by
  rw [m95 p ha hb]
  ext z
  constructor
  · intro hz
    obtain ⟨t, ht, htz⟩ := eq_coe_Ico z
    by_cases hbt : b ≤ t
    · exact ⟨t, ⟨hbt, by linarith [ht.2]⟩, htz⟩
    · have hta : t ≤ a := by
        by_contra! hat
        exact hz ⟨t, ⟨hat, lt_of_not_ge hbt⟩, htz⟩
      exact ⟨t + p, ⟨by linarith [ht.1], by linarith⟩,
        (coe_add_period p t).trans htz⟩
  · rintro ⟨t, ht, rfl⟩ ⟨u, hu, hut⟩
    have htI : t ∈ Ioc a (a + p) := ⟨hab.trans_le ht.1, ht.2⟩
    have huI : u ∈ Ioc a (a + p) := ⟨hu.1, by linarith [hu.2]⟩
    have hEq : u = t := (coe_eq_coe_iff_of_mem_Ioc huI htI).mp hut
    linarith [hu.2, ht.1]
variable {W Z : Type*} [Qa W] [Qa Z]
theorem kpR
    (p : ℝ) [Fact (0 < p)] {c a b theta : ℝ}
    (ha : c < a) (hb : b < c + p) (lX : theta ∈ Icc a b)
    (f : C(W, Z × Qb p))
    (hf : ∀ x, (f x).2 ∈ nV p a b) :
    ∃ H : f.HomotopyRel
        ⟨fun x => ((f x).1, (theta : Qb p)),
          f.continuous.fst.prodMk continuous_const⟩
        {x | (f x).2 = (theta : Qb p)},
      ∀ (t : unitInterval) (x : W),
        (H (t, x)).1 = (f x).1 ∧
        (H (t, x)).2 ∈ nV p a b ∧
        (H (t, x)).2 =
          (((1 - (t : ℝ)) * (openPartialHomeomorphCoe p c).symm (f x).2 +
            (t : ℝ) * theta : ℝ) : Qb p) := by
  let J := openPartialHomeomorphCoe p c
  have hsource (u : ℝ) (hu : u ∈ Icc a b) : u ∈ J.source :=
    ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have htarget (x : W) : (f x).2 ∈ J.target := by
    obtain ⟨u, hu, huf⟩ := hf x
    have hJu : J u = (f x).2 := huf
    rw [← hJu]
    exact J.map_source (hsource u hu)
  let l : C(W, ℝ) := ⟨fun x => J.symm (f x).2,
    J.continuousOn_symm.comp_continuous f.continuous.snd htarget⟩
  have hl (x : W) : l x ∈ Icc a b ∧ (l x : Qb p) = (f x).2 := by
    obtain ⟨u, hu, huf⟩ := hf x
    have hJu : J u = (f x).2 := huf
    have hlu : l x = u := by
      change J.symm (f x).2 = u
      rw [← hJu, J.left_inv (hsource u hu)]
    rw [hlu]
    exact ⟨hu, huf⟩
  have acg4 (x : W) (hx : (f x).2 = (theta : Qb p)) : l x = theta := by
    change J.symm (f x).2 = theta
    rw [hx]
    exact J.left_inv (hsource theta lX)
  let r : C(W, Z × Qb p) :=
    ⟨fun x => ((f x).1, (theta : Qb p)),
      f.continuous.fst.prodMk continuous_const⟩
  let H : f.HomotopyRel r {x | (f x).2 = (theta : Qb p)} := {
    toFun := fun z => ((f z.2).1,
      (((1 - (z.1 : ℝ)) * l z.2 + (z.1 : ℝ) * theta : ℝ) : Qb p))
    continuous_toFun := (f.continuous.fst.comp continuous_snd).prodMk
      ((AddCircle.continuous_mk' p).comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (l.continuous.comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
    map_zero_left := by
      intro x
      apply Prod.ext
      · rfl
      · change (((1 - (0 : ℝ)) * l x + (0 : ℝ) * theta : ℝ) : Qb p) = (f x).2
        simpa only [sub_zero, one_mul, zero_mul, add_zero] using (hl x).2
    map_one_left := by
      intro x
      apply Prod.ext
      · rfl
      · change (((1 - (1 : ℝ)) * l x + (1 : ℝ) * theta : ℝ) : Qb p) =
          (theta : Qb p)
        simp only [sub_self, zero_mul, one_mul, zero_add]
    prop' := by
      intro t x hx
      change ((f x).1,
        (((1 - (t : ℝ)) * l x + (t : ℝ) * theta : ℝ) : Qb p)) = f x
      have hvalue : (1 - (t : ℝ)) * l x + (t : ℝ) * theta = theta := by
        rw [acg4 x hx]
        ring
      apply Prod.ext
      · rfl
      · rw [hvalue]
        exact hx.symm
  }
  refine ⟨H, ?_⟩
  intro t x
  refine ⟨rfl, ?_, rfl⟩
  have hconvex : (1 - (t : ℝ)) * l x + (t : ℝ) * theta ∈ Icc a b := by
    simpa only [smul_eq_mul] using
      (convex_Icc a b) (hl x).1 lX (sub_nonneg.mpr t.property.2) t.property.1
        (show 1 - (t : ℝ) + (t : ℝ) = 1 by ring)
  exact ⟨_, hconvex, rfl⟩
end AddCircle
end
section
open Set
namespace AddCircle
def bw6 (p a b : ℝ) : Set (Qb p) :=
  (fun t : ℝ => (t : Qb p)) '' Ioo a b
theorem gYR (p a b : ℝ) : IsOpen (bw6 p a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
theorem rwt (p : ℝ) [Fact (0 < p)]
    {a b z : ℝ} (ha : 0 ≤ a) (hb : b ≤ p) (hz : z ∈ Ico 0 p) :
    (z : Qb p) ∈ bw6 p a b ↔ z ∈ Ioo a b := by
  constructor
  · rintro ⟨t, ht, htz⟩
    have htI : t ∈ Ico (0 : ℝ) (0 + p) :=
      ⟨ha.trans ht.1.le, by simpa only [zero_add] using ht.2.trans_le hb⟩
    have hzI : z ∈ Ico (0 : ℝ) (0 + p) := by simpa only [zero_add] using hz
    have i1P : t = z := (coe_eq_coe_iff_of_mem_Ico htI hzI).mp htz
    exact i1P ▸ ht
  · exact fun h => ⟨z, h, rfl⟩
theorem acha (p : ℝ) [Fact (0 < p)]
    {a b c d : ℝ} (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ p) :
    Disjoint (bw6 p a b) (bw6 p c d) := by
  apply disjoint_left.mpr
  rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  have hxI : x ∈ Ico (0 : ℝ) (0 + p) := by
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hyI : y ∈ Ico (0 : ℝ) (0 + p) := by
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hxy : x = y := (coe_eq_coe_iff_of_mem_Ico hxI hyI).mp (hxz.trans hyz.symm)
  linarith [hx.2, hy.1]
theorem rwu (p : ℝ) [Fact (0 < p)]
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ p) :
    bw6 p a b ⊆ (openPartialHomeomorphCoe p 0).target := by
  rintro z ⟨t, ht, rfl⟩
  apply (openPartialHomeomorphCoe p 0).map_source
  change t ∈ Ioo (0 : ℝ) (0 + p)
  exact ⟨ha.trans_lt ht.1, by simpa only [zero_add] using ht.2.trans_le hb⟩
theorem achb {p a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < p) :
    ∃ eta : ℝ, 0 < eta ∧ 0 < a - 2 * eta ∧
      a + 2 * eta < b - 2 * eta ∧ b + 2 * eta < p := by
  let m := min a (min (b - a) (p - b))
  have hm : 0 < m := lt_min ha (lt_min (sub_pos.mpr hab) (sub_pos.mpr hb))
  have hma : m ≤ a := min_le_left _ _
  have cjv : m ≤ b - a := (min_le_right _ _).trans (min_le_left _ _)
  have hmb : m ≤ p - b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨m / 8, ?_, ?_, ?_, ?_⟩ <;> linarith
end AddCircle
end
section
open Set
namespace AddCircle
noncomputable def gYQ (p a b : ℝ) [Fact (0 < p)]
    (o8 : b < a + p) : Icc a b ≃ₜ nV p a b := by
  have hinj : InjOn (fun t : ℝ => (t : Qb p)) (Icc a b) := by
    intro x hx y hy hxy
    exact (coe_eq_coe_iff_of_mem_Ico
      (show x ∈ Ico a (a + p) from ⟨hx.1, hx.2.trans_lt o8⟩)
      (show y ∈ Ico a (a + p) from ⟨hy.1, hy.2.trans_lt o8⟩)).mp hxy
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn (fun t : ℝ => (t : Qb p)) (Icc a b) hinj)
    (((AddCircle.continuous_mk' p).comp continuous_subtype_val).subtype_mk _)
@[simp] theorem afA8 (p a b : ℝ) [Fact (0 < p)]
    (o8 : b < a + p) (t : Icc a b) :
    (gYQ p a b o8 t : Qb p) = (t : ℝ) := rfl
@[simp] theorem acg6 (p a b : ℝ) [Fact (0 < p)]
    (o8 : b < a + p) (z : nV p a b) :
    (((gYQ p a b o8).symm z : ℝ) : Qb p) = z :=
  congrArg Subtype.val ((gYQ p a b o8).apply_symm_apply z)
noncomputable def gdC {Y : Type*} [Qa Y]
    {p a b : ℝ} [Fact (0 < p)] (o8 : b < a + p)
    (q : C(Y, Qb p)) (hq : ∀ y, q y ∈ nV p a b) : C(Y, ℝ) :=
  ⟨fun y => (gYQ p a b o8).symm ⟨q y, hq y⟩,
    continuous_subtype_val.comp ((gYQ p a b o8).symm.continuous.comp
      (q.continuous.subtype_mk _))⟩
theorem i07 {Y : Type*} [Qa Y]
    {p a b : ℝ} [Fact (0 < p)] (o8 : b < a + p)
    (q : C(Y, Qb p)) (hq : ∀ y, q y ∈ nV p a b) (y : Y) :
    gdC o8 q hq y ∈ Icc a b :=
  ((gYQ p a b o8).symm ⟨q y, hq y⟩).property
@[simp] theorem i08 {Y : Type*} [TopologicalSpace Y]
    {p a b : ℝ} [Fact (0 < p)] (o8 : b < a + p)
    (q : C(Y, Qb p)) (hq : ∀ y, q y ∈ nV p a b) (y : Y) :
    (gdC o8 q hq y : Qb p) = q y :=
  acg6 p a b o8 ⟨q y, hq y⟩
theorem gYn {Y : Type*} [Qa Y]
    {p a b : ℝ} [Fact (0 < p)] (o8 : b < a + p)
    (q : C(Y, Qb p)) (hq : ∀ y, q y ∈ nV p a b)
    (y : Y) {t : ℝ} (ht : t ∈ Icc a b) :
    gdC o8 q hq y = t ↔ q y = (t : Qb p) := by
  constructor
  · intro h
    rw [← i08 o8 q hq y, h]
  · intro h
    exact (coe_eq_coe_iff_of_mem_Ico
      (show gdC o8 q hq y ∈ Ico a (a + p) from
        ⟨(i07 o8 q hq y).1, (i07 o8 q hq y).2.trans_lt o8⟩)
      (show t ∈ Ico a (a + p) from ⟨ht.1, ht.2.trans_lt o8⟩)).mp
      ((i08 o8 q hq y).trans h)
end AddCircle
end
section
open Set
namespace AddCircle
theorem achg (p : ℝ) [Fact (0 < p)]
    {K : Set (Qb p)} (hK : Qh K) {a b r : ℝ}
    (ha : (a : Qb p) ∉ K) (hb : (b : Qb p) ∉ K)
    (hr : 0 < r) :
    ∃ rho : ℝ, 0 < rho ∧ rho < r ∧
      Disjoint K (nV p (a - rho) (a + rho)) ∧
      Disjoint K (nV p (b - rho) (b + rho)) := by
  let U : Set ℝ :=
    (fun t : ℝ => ((a + t : ℝ) : Qb p)) ⁻¹' Kᶜ ∩
      (fun t : ℝ => ((b + t : ℝ) : Qb p)) ⁻¹' Kᶜ
  have hU : IsOpen U :=
    (hK.isClosed.isOpen_compl.preimage
      ((AddCircle.continuous_mk' p).comp (continuous_const.add continuous_id))).inter
      (hK.isClosed.isOpen_compl.preimage
        ((AddCircle.continuous_mk' p).comp (continuous_const.add continuous_id)))
  have hzero : (0 : ℝ) ∈ U := by
    change ((a + 0 : ℝ) : Qb p) ∉ K ∧ ((b + 0 : ℝ) : Qb p) ∉ K
    exact ⟨by simpa only [add_zero] using ha, by simpa only [add_zero] using hb⟩
  obtain ⟨l, u, hlu, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hzero)
  have hmin : 0 < min r (min (-l) u) :=
    lt_min hr (lt_min (neg_pos.mpr hlu.1) hlu.2)
  obtain ⟨rho, jD, cQ⟩ := exists_between hmin
  have hrr : rho < r := cQ.trans_le (min_le_left _ _)
  have hrl : rho < -l := cQ.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hru : rho < u := cQ.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨rho, jD, hrr, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · rintro y hy ⟨z, hz, rfl⟩
    have hzU : z - a ∈ Ioo l u := by constructor <;> linarith [hz.1, hz.2]
    have hnot : ((a + (z - a) : ℝ) : Qb p) ∉ K := (hsub hzU).1
    apply hnot
    simpa only [show a + (z - a) = z by ring] using hy
  · rintro y hy ⟨z, hz, rfl⟩
    have hzU : z - b ∈ Ioo l u := by constructor <;> linarith [hz.1, hz.2]
    have hnot : ((b + (z - b) : ℝ) : Qb p) ∉ K := (hsub hzU).2
    apply hnot
    simpa only [show b + (z - b) = z by ring] using hy
end AddCircle
end
section
open Set
namespace AddCircle
theorem ejx (p : ℝ) [Fact (0 < p)]
    {c a b z : ℝ} (ha : c ≤ a) (hb : b < c + p) (hz : z ∈ Ico c (c + p)) :
    (z : Qb p) ∈ nV p a b ↔ z ∈ Icc a b := by
  constructor
  · rintro ⟨t, ht, htz⟩
    have htI : t ∈ Ico c (c + p) :=
      ⟨ha.trans ht.1, by simpa only using ht.2.trans_lt hb⟩
    have hzI : z ∈ Ico c (c + p) := by simpa only using hz
    have i1P : t = z := (coe_eq_coe_iff_of_mem_Ico htI hzI).mp htz
    exact i1P ▸ ht
  · exact fun h => ⟨z, h, rfl⟩
theorem rwr (p : ℝ) [Fact (0 < p)]
    {c a b : ℝ} (ha : c ≤ a) (hb : b < c + p) :
    (openPartialHomeomorphCoe p c).IsImage (Icc a b) (nV p a b) := by
  intro z hz
  have hzI : z ∈ Ico c (c + p) := by
    change z ∈ Ioo c (c + p) at hz
    exact ⟨hz.1.le, by simpa only using hz.2⟩
  exact ejx p ha hb hzI
theorem rpp (p : ℝ) [Fact (0 < p)]
    {c a b : ℝ} (ha : c < a) (hb : b < c + p) :
    interior (nV p a b) =
      (fun t : ℝ => (t : Qb p)) '' Ioo a b := by
  let J := openPartialHomeomorphCoe p c
  have hJ := rwr p ha.le hb
  have hsource {t : ℝ} (ht : t ∈ Icc a b) : t ∈ J.source := by
    change t ∈ Ioo c (c + p)
    exact ⟨ha.trans_le ht.1, by simpa only using ht.2.trans_lt hb⟩
  ext z
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := interior_subset hc
    have ht' := (hJ.interior.apply_mem_iff (hsource ht)).mp hc
    rw [interior_Icc] at ht'
    exact ⟨t, ht', rfl⟩
  · rintro ⟨t, ht, rfl⟩
    apply (hJ.interior.apply_mem_iff (hsource ⟨ht.1.le, ht.2.le⟩)).mpr
    simpa only [interior_Icc] using ht
theorem d0i (p : ℝ) [Fact (0 < p)]
    {c a b : ℝ} (ha : c < a) (hab : a ≤ b) (hb : b < c + p) :
    frontier (nV p a b) = {(a : Qb p), (b : Qb p)} := by
  let J := openPartialHomeomorphCoe p c
  have hJ := rwr p ha.le hb
  have hsource {t : ℝ} (ht : t ∈ Icc a b) : t ∈ J.source := by
    change t ∈ Ioo c (c + p)
    exact ⟨ha.trans_le ht.1, by simpa only using ht.2.trans_lt hb⟩
  ext z
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := (br5 p a b).isClosed.frontier_subset hc
    have ht' := (hJ.frontier.apply_mem_iff (hsource ht)).mp hc
    rw [frontier_Icc hab] at ht'
    rcases ht' with ht' | ht'
    · exact Or.inl (congrArg (fun t : ℝ => (t : Qb p)) ht')
    · exact Or.inr (congrArg (fun t : ℝ => (t : Qb p)) ht')
  · intro hc
    rcases hc with hc | hc
    · rw [hc]
      apply (hJ.frontier.apply_mem_iff (hsource ⟨le_rfl, hab⟩)).mpr
      rw [frontier_Icc hab]
      exact Or.inl rfl
    · rw [hc]
      apply (hJ.frontier.apply_mem_iff (hsource ⟨hab, le_rfl⟩)).mpr
      rw [frontier_Icc hab]
      exact Or.inr rfl
theorem acg9 (p : ℝ) [Fact (0 < p)]
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p) :
    closure (interior (nV p a b)) = nV p a b := by
  rw [rpp p ha hb]
  apply subset_antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self)
      (br5 p a b).isClosed
  · change (fun t : ℝ => (t : Qb p)) '' Icc a b ⊆ _
    rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image (AddCircle.continuous_mk' p)
end AddCircle
end
section
open Set
namespace AddCircle
open Classical in
theorem acg7 (p : ℝ) [Fact (0 < p)]
    {a b r rho t : ℝ} (hr : 0 ≤ r)
    (ha : 0 < a - r) (hab : a + r < b - r) (hb : b + r < p)
    (jD : rho ≤ r) (ht : t ∈ Icc (-r) r)
    {v : Qb p} (hv : v ∈ ({(a : Qb p), (b : Qb p)} : Set _)) :
    (v + (((if v = (a : Qb p) then 1 else -1) * t : ℝ) : Qb p) ∈
        nV p (a - rho) (a + rho) ↔
      v = (a : Qb p) ∧ t ∈ Icc (-rho) rho) ∧
    (v + (((if v = (a : Qb p) then 1 else -1) * t : ℝ) : Qb p) ∈
        nV p (b - rho) (b + rho) ↔
      v = (b : Qb p) ∧ t ∈ Icc (-rho) rho) := by
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
  have nc9 : (a : Qb p) ≠ (b : Qb p) := by
    intro heq
    have acg8 := (coe_eq_coe_iff_of_mem_Ico haI hbI).mp heq
    linarith
  have rwp : 0 ≤ a - rho := by linarith
  have j0U : a + rho < p := by linarith
  have rwq : 0 ≤ b - rho := by linarith
  have j0V : b + rho < p := by linarith
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · have hu : a + t ∈ Ico (0 : ℝ) p := by constructor <;> linarith [ht.1, ht.2]
    have oA : (a : Qb p) +
        (((if (a : Qb p) = (a : Qb p) then 1 else -1) * t : ℝ) :
          Qb p) = ((a + t : ℝ) : Qb p) := by
      simp only [if_true, one_mul, coe_add]
    rw [oA]
    constructor
    · rw [dve p rwp j0U hu]
      constructor
      · intro h
        exact ⟨rfl, by constructor <;> linarith [h.1, h.2]⟩
      · rintro ⟨_, h⟩
        constructor <;> linarith [h.1, h.2]
    · apply iff_of_false
      · intro h
        have hreal := (dve p rwq j0V hu).mp h
        linarith [hreal.1, ht.2]
      · exact fun h => nc9 h.1
  · have hu : b - t ∈ Ico (0 : ℝ) p := by constructor <;> linarith [ht.1, ht.2]
    have oA : (b : Qb p) +
        (((if (b : Qb p) = (a : Qb p) then 1 else -1) * t : ℝ) :
          Qb p) = ((b - t : ℝ) : Qb p) := by
      simp only [if_neg nc9.symm, neg_one_mul, sub_eq_add_neg, coe_add]
    rw [oA]
    constructor
    · apply iff_of_false
      · intro h
        have hreal := (dve p rwp j0U hu).mp h
        linarith [hreal.2, ht.2]
      · exact fun h => nc9.symm h.1
    · rw [dve p rwq j0V hu]
      constructor
      · intro h
        exact ⟨rfl, by constructor <;> linarith [h.1, h.2]⟩
      · rintro ⟨_, h⟩
        constructor <;> linarith [h.1, h.2]
end AddCircle
end
section
open Set
namespace Poincare.Topology
theorem ab9x {X : Type*} [Qa X]
    {D P N U : Set X} (hD : IsClosed D) (l7 : closure (interior D) = D)
    (hne : (frontier D).Nonempty) (hU : IsOpen U) (hFU : frontier D ⊆ U)
    (hcover : U ⊆ frontier D ∪ P ∪ N)
    (hP : IsPreconnected P) (hN : IsPreconnected N)
    (hPF : Disjoint P (frontier D)) (hNF : Disjoint N (frontier D)) :
    (P ⊆ interior D ∧ Disjoint N D) ∨ (N ⊆ interior D ∧ Disjoint P D) := by
  obtain ⟨x, hx⟩ := hne
  have hxD : x ∈ D := hD.frontier_subset hx
  have an3 : x ∈ closure (interior D) := l7.symm ▸ hxD
  obtain ⟨y, hyU, aB5⟩ := mem_closure_iff.mp an3 U hU (hFU hx)
  have e0O : x ∈ closure Dᶜ := by
    rw [frontier_eq_closure_inter_closure] at hx
    exact hx.2
  obtain ⟨z, hzU, byN⟩ := mem_closure_iff.mp e0O U hU (hFU hx)
  have hy : y ∈ P ∪ N := by
    rcases hcover hyU with (hf | hp) | hn
    · exact (hf.2 aB5).elim
    · exact Or.inl hp
    · exact Or.inr hn
  have hz : z ∈ P ∪ N := by
    rcases hcover hzU with (hf | hp) | hn
    · exact (byN (hD.frontier_subset hf)).elim
    · exact Or.inl hp
    · exact Or.inr hn
  rcases dXM hP hD hPF with hPi | hPo
  · rcases dXM hN hD hNF with hNi | hNo
    · exact (byN (interior_subset (hz.elim (fun h => hPi h) (fun h => hNi h)))).elim
    · exact Or.inl ⟨hPi, hNo⟩
  · rcases dXM hN hD hNF with hNi | hNo
    · exact Or.inr ⟨hNi, hPo⟩
    · exact (hy.elim (fun h => disjoint_left.mp hPo h (interior_subset aB5))
        (fun h => disjoint_left.mp hNo h (interior_subset aB5))).elim
end Poincare.Topology
end
section
open Set
namespace Poincare.Topology
theorem ab98
    {E X : Type*} [Qa E] [Zero E]
    [Qa X] [T2Space X]
    {K : Set E} (hK : Qh K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X) (hc : Qg c (K ×ˢ Icc (0 : ℝ) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ico (0 : ℝ) r))) :
    ∃ D : C(unitInterval × X, X),
      (∀ y, D (0, y) = y) ∧
      (∀ (t : unitInterval) z, z ∈ K ×ˢ Icc (0 : ℝ) r →
        D (t, c z) = c (z.1, (1 - (t : ℝ)) * z.2 + t * max z.2 (r / 2))) ∧
      (∀ (t : unitInterval) y, y ∉ c '' (K ×ˢ Ico (0 : ℝ) (r / 2)) → D (t, y) = y) ∧
      (∀ y, D (1, y) ∉ c '' (K ×ˢ ({0} : Set ℝ))) ∧
      ∀ (t : unitInterval) y, y ∉ c '' (K ×ˢ ({0} : Set ℝ)) →
        D (t, y) ∉ c '' (K ×ˢ ({0} : Set ℝ)) := by
  let P := K ×ˢ Icc (0 : ℝ) r
  let A := c '' P
  have hA : Qh A := (hK.prod isCompact_Icc).image_of_continuousOn hc
  obtain ⟨k, hk, hleft, _, a29⟩ := hi.dth
  let move (t : unitInterval) (s : ℝ) := (1 - (t : ℝ)) * s + t * max s (r / 2)
  have aJy (t : unitInterval) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r) :
      move t s ∈ Icc (0 : ℝ) r := by
    have hm0 : 0 ≤ max s (r / 2) := hs.1.trans (le_max_left _ _)
    have hmr : max s (r / 2) ≤ r := max_le hs.2 (by linarith)
    have ht := t.property
    constructor <;> dsimp [move]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs.1) (mul_nonneg ht.1 hm0)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hmr)]
  have rtK (t : unitInterval) {s : ℝ} (hs : r / 2 ≤ s) : move t s = s := by
    dsimp [move]
    rw [max_eq_left hs]
    ring
  have hkm : Qf (fun z : unitInterval × A => k z.2) :=
    hk.domRestrict.comp continuous_snd
  let q : unitInterval × A → P := fun z =>
    ⟨((k z.2).1, move z.1 (k z.2).2), (a29 z.2.property).1,
      aJy z.1 (a29 z.2.property).2⟩
  have hq : Qf q := by
    have ht : Qf (fun z : unitInterval × A => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact (hkm.fst.prodMk (((continuous_const.sub ht).mul hkm.snd).add
      (ht.mul (hkm.snd.max continuous_const)))).subtype_mk _
  let G : C(unitInterval × A, X) := ⟨fun z => c (q z), hc.domRestrict.comp hq⟩
  let H : C(unitInterval × X, X) := ⟨Prod.snd, continuous_snd⟩
  have cW : ∀ (t : unitInterval) (y : A), (y : X) ∈ frontier A →
      G (t, y) = H (t, y) := by
    intro t y hy
    obtain ⟨z, hz, hzy⟩ := y.property
    have hzR : z.2 = r := by
      by_contra hne
      have b93 : z.2 < r := lt_of_le_of_ne hz.2.2 hne
      have aB5 : (y : X) ∈ interior A :=
        (ho.subset_interior_iff.mpr (image_mono (prod_mono Subset.rfl Ico_subset_Icc_self)))
          ⟨z, ⟨hz.1, hz.2.1, b93⟩, hzy⟩
      exact disjoint_left.mp disjoint_interior_frontier aB5 hy
    change c ((k y).1, move t (k y).2) = (y : X)
    rw [← hzy, hleft z hz, rtK t (show r / 2 ≤ z.2 by rw [hzR]; linarith)]
  obtain ⟨D, hinner, o9⟩ :=
    ContinuousMap.e4J hA.isClosed G H cW
  have hvalue (t : unitInterval) (z : E × ℝ) (hz : z ∈ P) :
      D (t, c z) = c (z.1, move t z.2) := by
    have h := hinner t ⟨c z, ⟨z, hz, rfl⟩⟩
    change D (t, c z) = c ((k (c z)).1, move t (k (c z)).2) at h
    simpa only [hleft z hz] using h
  have hnonzero {z : E × ℝ} (hz : z ∈ P) (hpos : 0 < z.2) :
      c z ∉ c '' (K ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨w, hw, hweq⟩
    have hw0 : w.2 = 0 := hw.2
    have hwP : w ∈ P := ⟨hw.1, by rw [hw0]; exact ⟨le_rfl, hr.le⟩⟩
    have heq := congrArg (fun a : P => a.val.2) (hi.injective
      (show c (⟨w, hwP⟩ : P) = c (⟨z, hz⟩ : P) from hweq))
    change w.2 = z.2 at heq
    linarith
  refine ⟨D, ?_, hvalue, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hvalue 0 z hz]
      simp [move]
    · exact o9 0 y (fun h => hy (interior_subset h))
  · intro t y hy
    by_cases hyA : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hyA
      have hle : r / 2 ≤ z.2 := by
        by_contra h
        exact hy ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge h⟩, rfl⟩
      rw [hvalue t z hz, rtK t hle]
    · exact o9 t y (fun h => hyA (interior_subset h))
  · intro y
    by_cases hy : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hvalue 1 z hz]
      apply hnonzero (z := (z.1, move 1 z.2)) ⟨hz.1, aJy 1 hz.2⟩
      simpa [move] using lt_of_lt_of_le (by linarith : 0 < r / 2) (le_max_right z.2 (r / 2))
    · rw [o9 1 y (fun h => hy (interior_subset h))]
      rintro ⟨z, hz, rfl⟩
      exact hy ⟨z, ⟨hz.1, by rw [show z.2 = 0 from hz.2]; exact ⟨le_rfl, hr.le⟩⟩, rfl⟩
  · intro t y hy
    by_cases hyA : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hyA
      have hzpos : 0 < z.2 := by
        apply lt_of_le_of_ne hz.2.1
        intro heq
        exact hy ⟨z, ⟨hz.1, heq.symm⟩, rfl⟩
      rw [hvalue t z hz]
      apply hnonzero (z := (z.1, move t z.2)) ⟨hz.1, aJy t hz.2⟩
      have ht := t.property
      have hm := le_max_left z.2 (r / 2)
      dsimp [move]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hm)]
    · rwa [o9 t y (fun h => hyA (interior_subset h))]
end Poincare.Topology
end
section
open Set
namespace Poincare.Topology
theorem ab77
    {E X : Type*} [Qa E] [Qa X]
    {A : Set E} (hA : Qh A) (c : E × ℝ → X)
    {r : ℝ} (hr : 0 < r)
    (hc : Qg c (A ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (A ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hopen : IsOpen (c '' (A ×ˢ Ioo (-r) r)))
    {U : Set X} (hU : IsOpen U) (hzero : ∀ x ∈ A, c (x, 0) ∈ U) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ r / 2 ∧
      MapsTo c (A ×ˢ Icc (-delta) delta) U ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ delta → IsOpen (c '' (A ×ˢ Ioo (-eps) eps)) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let f : A × Icc (-1 : ℝ) 1 → X := fun z => c ((z.1 : E), r * (z.2 : ℝ))
  have hf : Qf f := by
    apply hc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
    intro z
    change ((z.1 : E), r * (z.2 : ℝ)) ∈ A ×ˢ Icc (-r) r
    refine ⟨z.1.property, ?_, ?_⟩ <;> nlinarith [z.2.property.1, z.2.property.2]
  have hfzero (x : A) : f (x, ⟨0, by norm_num⟩) ∈ U := by
    simpa only [f, mul_zero] using hzero x x.property
  obtain ⟨d, hd, a8Z, aa9⟩ := hf.ciJ hU hfzero
  refine ⟨r * d, mul_pos hr hd, by nlinarith, ?_, ?_⟩
  · intro z hz
    have htd : |z.2 / r| ≤ d := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact abs_le.mpr ⟨by nlinarith [hz.2.1], by nlinarith [hz.2.2]⟩
    have htI : z.2 / r ∈ Icc (-1 : ℝ) 1 := by
      have ht := abs_le.mp htd
      constructor <;> linarith [ht.1, ht.2]
    have h := aa9 ⟨z.1, hz.1⟩ ⟨z.2 / r, htI⟩ htd
    change c (z.1, r * (z.2 / r)) ∈ U at h
    rwa [mul_div_cancel₀ _ hr.ne'] at h
  · intro eps oQ afAK
    have bxZ : eps ≤ r := by nlinarith
    let P : Set (E × ℝ) := A ×ˢ Icc (-r) r
    let time : P → ℝ := fun z => z.1.2
    let V : Set P := time ⁻¹' Ioo (-eps) eps
    let g : P → X := fun z => c z
    have hV : IsOpen V := isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
    have cpi : g '' V ⊆ c '' (A ×ˢ Ioo (-r) r) := by
      rintro x ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z.property.1, by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
    have b7D : c '' (A ×ˢ Ioo (-r) r) ⊆ range g := by
      rintro x ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, hz.2.1.le, hz.2.2.le⟩, rfl⟩
    have himage : g '' V = c '' (A ×ˢ Ioo (-eps) eps) := by
      apply Subset.antisymm
      · rintro x ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z.property.1, hz⟩, rfl⟩
      · rintro x ⟨z, hz, rfl⟩
        refine ⟨⟨z, hz.1, ?_, ?_⟩, hz.2, rfl⟩ <;> linarith [hz.2.1, hz.2.2]
    rw [← himage]
    exact hi.isInducing.df1 hV hopen cpi b7D
end Poincare.Topology
end
section
open Set
variable {E X : Type*} [Qa E] [T2Space E] [Zero E]
  [Qa X] [T2Space X]
theorem ab9L {B : Set E} {K : Set X}
    (hK : Qh K) (hconnected : IsConnected K)
    (hB : Qh B) (bu2 : B.Nonempty)
    (HB : B ≃ₜ frontier K) (c : E × ℝ → X)
    (hc : Qg c (B ×ˢ Icc 0 1))
    (hi : Topology.IsEmbedding (fun z : (B ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)) => c z))
    (lU : MapsTo c (B ×ˢ Icc 0 1) K)
    (hbase : ∀ z : B, c ((z : E), 0) = HB z)
    (kZ : ∀ z : (B ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)),
      c z ∈ frontier K ↔ (z : E × ℝ).2 = 0)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ1 : δ ≤ 1)
    (hopen : IsOpen ((Subtype.val : K → X) ⁻¹' (c '' (B ×ˢ Ico 0 ε)))) :
    Qh (K \ (c '' (B ×ˢ Ico 0 ε))) ∧
      IsConnected (K \ (c '' (B ×ˢ Ico 0 ε))) ∧
      interior (K \ (c '' (B ×ˢ Ico 0 ε))) =
        interior K \ (c '' (B ×ˢ Icc 0 ε)) ∧
      frontier (K \ (c '' (B ×ˢ Ico 0 ε))) = c '' (B ×ˢ {ε}) ∧
      K \ (c '' (B ×ˢ Ico 0 ε)) ⊆ interior K ∧
      (c '' (B ×ˢ Icc 0 ε)) ∩ (K \ (c '' (B ×ˢ Ico 0 ε))) = c '' (B ×ˢ {ε}) ∧
      (c '' (B ×ˢ Icc 0 ε)) ∪ (K \ (c '' (B ×ˢ Ico 0 ε))) = K ∧
      (interior (K \ (c '' (B ×ˢ Ico 0 ε)))).Nonempty ∧
      ∃ r : K → X, Qf r ∧ range r = K \ (c '' (B ×ˢ Ico 0 ε)) ∧
        ∀ x : K, (x : X) ∈ K \ (c '' (B ×ˢ Ico 0 ε)) → r x = x := by
  have hε1 : ε ≤ 1 := hεδ.le.trans hδ1
  have hinj : InjOn c (B ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz w hw heq
    have h : (⟨z, hz⟩ : (B ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ))) = ⟨w, hw⟩ :=
      hi.injective heq
    exact congrArg Subtype.val h
  obtain ⟨hN, hNK, hUN, hclosure, oW, cW⟩ :=
    nbC hB HB c hc hinj lU hbase hε hε1
  obtain ⟨hC, hint, dA3, enT, nZ, hcover⟩ :=
    acab hK hNK hUN hopen hclosure oW cW
  have hsub : B ×ˢ Icc (0 : ℝ) ε ⊆ B ×ˢ Icc 0 1 := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hε1⟩
  have cLI : c '' (B ×ˢ Icc 0 ε) ⊆ c '' (B ×ˢ Icc 0 1) := image_mono hsub
  obtain ⟨k, hk, hleft, _, iNB⟩ := hi.dth
  let r0 : X → X := fun x => c ((k x).1, ε)
  have hr0 : Qg r0 (c '' (B ×ˢ Icc 0 ε)) := by
    apply hc.comp ((hk.mono cLI).fst.prodMk continuousOn_const)
    intro x hx
    exact ⟨(iNB (cLI hx)).1, hε.le, hε1⟩
  have aLk : MapsTo r0 (c '' (B ×ˢ Icc 0 ε)) (c '' (B ×ˢ {ε})) := by
    intro x hx
    exact ⟨((k x).1, ε), ⟨(iNB (cLI hx)).1, rfl⟩, rfl⟩
  have a2N : EqOn r0 id (c '' (B ×ˢ {ε})) := by
    rintro x ⟨z, hz, rfl⟩
    have ht : z.2 = ε := mem_singleton_iff.mp hz.2
    have hzI : z ∈ B ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨hz.1, ?_⟩
      rw [ht]
      exact ⟨hε.le, hε1⟩
    change c ((k (c z)).1, ε) = c z
    rw [hleft z hzI]
    exact congrArg c (Prod.ext rfl ht.symm)
  obtain ⟨r, hr, hrange, hfix⟩ := qPc
    hN.isClosed hNK hUN hopen oW r0 hr0 aLk a2N
  have acac : IsConnected (K \ (c '' (B ×ˢ Ico 0 ε))) := by
    let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconnected
    rw [← hrange]
    exact isConnected_range hr
  refine ⟨hC, acac, hint, dA3, enT, nZ, hcover, ?_, r, hr, hrange, hfix⟩
  obtain ⟨z, hz⟩ := bu2
  have hzI : (z, δ) ∈ B ×ˢ Icc (0 : ℝ) 1 := ⟨hz, (hε.trans hεδ).le, hδ1⟩
  have hzint : c (z, δ) ∈ interior K := by
    apply (mem_interior_iff_notMem_frontier (lU hzI)).mpr
    intro h
    have heq := (kZ ⟨(z, δ), hzI⟩).mp h
    exact (hε.trans hεδ).ne' heq
  have bi6 : c (z, δ) ∉ c '' (B ×ˢ Icc 0 ε) := by
    rintro ⟨w, hw, heq⟩
    have hwz : w = (z, δ) := hinj (hsub hw) hzI heq
    have ht : w.2 = δ := congrArg Prod.snd hwz
    exact (not_le_of_gt hεδ) (ht ▸ hw.2.2)
  refine ⟨c (z, δ), ?_⟩
  rw [hint]
  exact ⟨hzint, bi6⟩
end
section
open Set
namespace Poincare.Topology
theorem acad
    {E X : Type*} [Qa E] [Qa X]
    {K : Set E} {r delta : ℝ} (hd : delta ≤ r)
    (c : E × ℝ → X)
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ico (0 : ℝ) r))) :
    IsOpen (c '' (K ×ˢ Ico (0 : ℝ) delta)) := by
  let P := K ×ˢ Icc (0 : ℝ) r
  let g : P → X := fun z => c z
  let V : Set P := {z | z.val.2 < delta}
  have hV : IsOpen V := isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val)
  have hsub : g '' V ⊆ c '' (K ×ˢ Ico (0 : ℝ) r) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨z.property.1, z.property.2.1, hz.trans_le hd⟩, rfl⟩
  have hrange : c '' (K ×ˢ Ico (0 : ℝ) r) ⊆ range g := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, hz.2.1, hz.2.2.le⟩, rfl⟩
  have heq : g '' V = c '' (K ×ˢ Ico (0 : ℝ) delta) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z.property.1, z.property.2.1, hz⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, hz.2.1, hz.2.2.le.trans hd⟩, hz.2.2, rfl⟩
  rw [← heq]
  exact hi.isInducing.df1 hV ho hsub hrange
theorem acae
    {E X : Type*} [Qa E] [Qa X]
    {K : Set E} {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X)
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => c z))
    {x : X} (hx : x ∉ c '' (K ×ˢ ({0} : Set ℝ))) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ r ∧ x ∉ c '' (K ×ˢ Icc (0 : ℝ) delta) := by
  by_cases hxA : x ∈ c '' (K ×ˢ Icc (0 : ℝ) r)
  · obtain ⟨z, hz, rfl⟩ := hxA
    have hzpos : 0 < z.2 := by
      apply lt_of_le_of_ne hz.2.1
      intro heq
      exact hx ⟨z, ⟨hz.1, heq.symm⟩, rfl⟩
    refine ⟨z.2 / 2, by linarith, by linarith [hz.2.2], ?_⟩
    rintro ⟨w, hw, hweq⟩
    have hwR : w ∈ K ×ˢ Icc (0 : ℝ) r :=
      ⟨hw.1, hw.2.1, by linarith [hw.2.2, hz.2.2]⟩
    have heq := congrArg (fun a : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => a.val.2)
      (hi.injective (show c (⟨w, hwR⟩ : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ))) =
        c (⟨z, hz⟩ : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ))) from hweq))
    change w.2 = z.2 at heq
    linarith [hw.2.2]
  · exact ⟨r, hr, le_rfl, hxA⟩
end Poincare.Topology
end
section
open Set Topology
namespace PoincareMT.aY.aqa
variable (p : ℝ) [Fact (0 < p)]
abbrev Square := Icc (0 : ℝ) p × Icc (0 : ℝ) p
def projection : C(Square p, Qb p × Qb p) :=
  ⟨fun z => ((z.1 : ℝ), (z.2 : ℝ)),
    ((AddCircle.continuous_mk' p).comp
      (continuous_subtype_val.comp continuous_fst)).prodMk
    ((AddCircle.continuous_mk' p).comp
      (continuous_subtype_val.comp continuous_snd))⟩
theorem e5f : Function.Surjective (projection p) := by
  intro z
  obtain ⟨s, hs, hsz⟩ := AddCircle.eq_coe_Ico z.1
  obtain ⟨t, ht, htz⟩ := AddCircle.eq_coe_Ico z.2
  exact ⟨(⟨s, hs.1, hs.2.le⟩, ⟨t, ht.1, ht.2.le⟩), Prod.ext hsz htz⟩
theorem kra : IsQuotientMap (projection p) :=
  .of_surjective_continuous (e5f p) (projection p).continuous
def dvv (z w : Square p) : Prop :=
  ((z.1 : ℝ) = 0 ∧ (w.1 : ℝ) = p ∧ z.2 = w.2) ∨
    ((z.2 : ℝ) = 0 ∧ (w.2 : ℝ) = p ∧ z.1 = w.1)
omit [Fact (0 < p)] in
theorem nde {z w : Square p} (h : dvv p z w) :
    projection p z = projection p w := by
  rcases h with ⟨hz, hw, ht⟩ | ⟨hz, hw, hs⟩
  · apply Prod.ext
    · change ((z.1 : ℝ) : Qb p) = ((w.1 : ℝ) : Qb p)
      rw [hz, hw, AddCircle.coe_zero, AddCircle.coe_period]
    · exact congrArg (fun t : Icc (0 : ℝ) p => ((t : ℝ) : Qb p)) ht
  · apply Prod.ext
    · exact congrArg (fun s : Icc (0 : ℝ) p => ((s : ℝ) : Qb p)) hs
    · change ((z.2 : ℝ) : Qb p) = ((w.2 : ℝ) : Qb p)
      rw [hz, hw, AddCircle.coe_zero, AddCircle.coe_period]
theorem eED {z w : Square p} :
    projection p z = projection p w ↔ Relation.EqvGen (dvv p) z w := by
  constructor
  · intro h
    have hs := (AddCircle.coR z.1.property w.1.property).mp
      (congrArg Prod.fst h)
    have ht := (AddCircle.coR z.2.property w.2.property).mp
      (congrArg Prod.snd h)
    apply Relation.EqvGen.trans (y := (w.1, z.2))
    · rcases hs with hs | ⟨hz, hw⟩ | ⟨hz, hw⟩
      · have he : z.1 = w.1 := Subtype.ext hs
        rw [← he]
        exact .refl z
      · exact .rel _ _ (Or.inl ⟨hz, hw, rfl⟩)
      · exact .symm _ _ (.rel _ _ (Or.inl ⟨hw, hz, rfl⟩))
    · rcases ht with ht | ⟨hz, hw⟩ | ⟨hz, hw⟩
      · have he : z.2 = w.2 := Subtype.ext ht
        simpa only [he] using Relation.EqvGen.refl (r := dvv p) w
      · exact .rel _ _ (Or.inr ⟨hz, hw, rfl⟩)
      · exact .symm _ _ (.rel _ _ (Or.inr ⟨hw, hz, rfl⟩))
  · intro h
    induction h with
    | rel z w h => exact nde p h
    | refl z => rfl
    | symm z w h ih => exact ih.symm
    | trans z w v hzw hwv ndf ndg => exact ndf.trans ndg
noncomputable def achy :
    Quotient (Relation.EqvGen.setoid (dvv p)) ≃ₜ Qb p × Qb p :=
  (Homeomorph.Quotient.congrRight (fun _ _ => (eED p).symm)).trans
    (kra p).homeomorph
@[simp] theorem afA9 (z : Square p) :
    achy p (Quotient.mk _ z) = projection p z := rfl
theorem achz (z : Square p) :
    projection p z = 0 ↔
      ((z.1 : ℝ) = 0 ∨ (z.1 : ℝ) = p) ∧
        ((z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = p) := by
  change (((z.1 : ℝ) : Qb p), ((z.2 : ℝ) : Qb p)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, AddCircle.kqo z.1.property,
    AddCircle.kqo z.2.property]
theorem rwA {X : Type*} [Qa X] [T2Space X]
    (f : C(Square p, X)) (hf : Function.Surjective f)
    (abD : ∀ z w, f z = f w ↔ Relation.EqvGen (dvv p) z w) :
    ∃ h : (Qb p × Qb p) ≃ₜ X,
      ∀ z, h (projection p z) = f z := by
  have hq : IsQuotientMap f := .of_surjective_continuous hf f.continuous
  let e : Quotient (Setoid.ker (projection p)) ≃ₜ Quotient (Setoid.ker f) :=
    Homeomorph.Quotient.congrRight
      (fun z w => (eED p).trans (abD z w).symm)
  refine ⟨(kra p).homeomorph.symm.trans
    (e.trans hq.homeomorph), ?_⟩
  intro z
  change hq.homeomorph (e ((kra p).homeomorph.symm
    ((kra p).homeomorph (Quotient.mk _ z)))) = f z
  rw [Homeomorph.symm_apply_apply]
  rfl
end PoincareMT.aY.aqa
end
section
namespace PoincareMT.aY.buA
def cFm (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (c : Qb p × Qb p) :
    C(Qb p × Qb p, Qb p × Qb p) :=
  ⟨fun x => c + cFn p A x,
    continuous_const.add (cFn p A).continuous⟩
@[simp] theorem acHj (p : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (c x : Qb p × Qb p) :
    cFm p A c x = c + cFn p A x := rfl
@[simp] theorem afBN (p : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (c : Qb p × Qb p) :
    cFm p A c 0 = c := by simp
end PoincareMT.aY.buA
end
section
open scoped unitInterval
namespace PoincareMT.aY.buA
variable (p : ℝ) {X : Type*} [Qa X] {S : Set X}
theorem rFb
    {f g : C(X, Qb p)} (H : f.HomotopyRel g S) :
    ∃ W : C(X, ℝ), (∀ x, (W x : Qb p) = g x - f x) ∧
      ∀ x ∈ S, W x = 0 := by
  let cov := AddCircle.isCoveringMap_coe p
  let D : C(unitInterval × X, Qb p) :=
    ⟨fun tx => H tx - f tx.2, H.continuous.sub (f.continuous.comp continuous_snd)⟩
  have hD0 (x : X) : D (0, x) = ((0 : ℝ) : Qb p) := by
    change H (0, x) - f x = ((0 : ℝ) : Qb p)
    rw [H.apply_zero, sub_self, AddCircle.coe_zero]
  let L : C(unitInterval × X, ℝ) :=
    cov.liftHomotopy D (ContinuousMap.const X 0) hD0
  have hL (t : unitInterval) (x : X) : (L (t, x) : Qb p) = D (t, x) :=
    congrFun (cov.liftHomotopy_lifts D (ContinuousMap.const X 0) hD0) (t, x)
  have hL0 (x : X) : L (0, x) = 0 :=
    cov.liftHomotopy_zero D (ContinuousMap.const X 0) hD0 x
  refine ⟨L.comp ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X)), ?_, ?_⟩
  · intro x
    change (L (1, x) : Qb p) = g x - f x
    rw [hL]
    change H (1, x) - f x = g x - f x
    rw [H.apply_one]
  · intro x hx
    change L (1, x) = 0
    have hconst := cov.const_of_comp
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t t' => show (L (t, x) : AddCircle p) = (L (t', x) : AddCircle p) from by
        rw [hL, hL]
        change H (t, x) - f x = H (t', x) - f x
        rw [H.eq_fst t hx, H.eq_fst t' hx]) (1 : unitInterval) 0
    exact hconst.trans (hL0 x)
theorem naw
    {f g : C(X, Qb p × Qb p)} (H : f.HomotopyRel g S) :
    ∃ W : C(X, ℝ × ℝ), (∀ x, quotientMap p (W x) = g x - f x) ∧
      ∀ x ∈ S, W x = 0 := by
  obtain ⟨W₁, hW₁, hS₁⟩ := rFb p
    (H.compContinuousMap ContinuousMap.fst)
  obtain ⟨W₂, hW₂, hS₂⟩ := rFb p
    (H.compContinuousMap ContinuousMap.snd)
  refine ⟨W₁.prodMk W₂, ?_, ?_⟩
  · intro x
    exact Prod.ext (hW₁ x) (hW₂ x)
  · intro x hx
    exact Prod.ext (hS₁ x hx) (hS₂ x hx)
theorem abZ4
    {f g : C(X, Qb p × Qb p)} (H : f.Homotopy g) :
    ∃ W : C(X, ℝ × ℝ), ∀ x, quotientMap p (W x) = g x - f x := by
  let Hrel : f.HomotopyRel g ∅ := { H with prop' := by simp }
  obtain ⟨W, hW, _⟩ := naw p Hrel
  exact ⟨W, hW⟩
end PoincareMT.aY.buA
end
section
open Set Topology
namespace PoincareMT.aY.buA
variable (p : ℝ)
theorem acHn (E : C(ℝ × ℝ, ℝ))
    (h₁ : ∀ x y, E (x + p, y) = E (x, y))
    (h₂ : ∀ x y, E (x, y + p) = E (x, y)) :
    ∃ e : C(Qb p × Qb p, ℝ), ∀ x, e (quotientMap p x) = E x := by
  classical
  have hrel (x y : ℝ × ℝ) (h : quotientMap p x = quotientMap p y) : E x = E y := by
    have hx : ((x.1 - y.1 : ℝ) : Qb p) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrArg Prod.fst h
    have hy : ((x.2 - y.2 : ℝ) : Qb p) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrArg Prod.snd h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff p).mp hx
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff p).mp hy
    have hx' : x.1 = y.1 + n • p := by linarith
    have hy' : x.2 = y.2 + m • p := by linarith
    have hp₁ : Function.Periodic (fun t => E (t, y.2 + m • p)) p :=
      fun t => h₁ t _
    have hp₂ : Function.Periodic (fun t => E (y.1, t)) p := fun t => h₂ _ t
    calc
      E x = E (y.1 + n • p, y.2 + m • p) := congrArg E (Prod.ext hx' hy')
      _ = E (y.1, y.2 + m • p) := hp₁.zsmul n y.1
      _ = E y := hp₂.zsmul m y.2
  let s := Function.surjInv (niu p).surjective
  let e : Qb p × Qb p → ℝ := E ∘ s
  have he (x : ℝ × ℝ) : e (quotientMap p x) = E x :=
    hrel _ x (Function.surjInv_eq _ _)
  have hc : Qf e := by
    apply (niu p).isQuotientMap.continuous_iff.mpr
    have heq : e ∘ quotientMap p = E := funext he
    rw [heq]
    exact E.continuous
  exact ⟨⟨e, hc⟩, he⟩
theorem rE5 (f : C(Qb p × Qb p, Qb p)) :
    ∃ (n m : ℤ) (e : C(Qb p × Qb p, ℝ)),
      ∀ z, f z = (e z : Qb p) + n • z.1 + m • z.2 := by
  obtain ⟨F, hF⟩ := acHo p f
  obtain ⟨n, m, hn, hm⟩ := acHp p f F hF
  let E : C(ℝ × ℝ, ℝ) :=
    ⟨fun x => F x - n • x.1 - m • x.2, by fun_prop⟩
  have h₁ (x y : ℝ) : E (x + p, y) = E (x, y) := by
    change F (x + p, y) - n • (x + p) - m • y = F (x, y) - n • x - m • y
    rw [hn, smul_add]
    abel
  have h₂ (x y : ℝ) : E (x, y + p) = E (x, y) := by
    change F (x, y + p) - n • x - m • (y + p) = F (x, y) - n • x - m • y
    rw [hm, smul_add]
    abel
  obtain ⟨e, he⟩ := acHn p E h₁ h₂
  refine ⟨n, m, e, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := (niu p).surjective z
  rw [← hF, he]
  have h : F x = E x + n • x.1 + m • x.2 := by dsimp [E]; abel
  simpa only [rFa, AddCircle.coe_add, AddCircle.coe_zsmul] using
    congrArg (fun t : ℝ => (t : Qb p)) h
end PoincareMT.aY.buA
end
section
open Set Topology
namespace PoincareMT.aY.dKg
variable {ι F Y : Type*} [Finite ι] [Qa F] [CompactSpace F] [T2Space F]
  [Qa Y]
  (S : ι → Set F) (hclosed : ∀ i, IsClosed (S i))
  (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
  (hcover : (⋃ i, S i) = univ)
include hclosed hdisjoint hcover
noncomputable def d0T : (Σ i, S i) ≃ₜ F := by
  let : ∀ i, CompactSpace (S i) := fun i => isCompact_iff_compactSpace.mp (hclosed i).isCompact
  let v : (Σ i, S i) → F := fun z => z.2.1
  have hc : Qf v := continuous_sigma fun _ => continuous_subtype_val
  have hb : Function.Bijective v := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have hij : i = j := by
        by_contra hij
        apply Set.disjoint_left.mp (hdisjoint hij) x.property
        change (x : F) = (y : F) at h
        rw [h]
        exact y.property
      cases hij
      exact congrArg (Sigma.mk i) (Subtype.ext h)
    · intro x
      have hx : x ∈ ⋃ i, S i := by rw [hcover]; exact mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩
  exact (Equiv.ofBijective v hb).toHomeomorphOfContinuousClosed hc hc.isClosedMap
@[simp] theorem afBG (i : ι) (x : S i) :
    d0T S hclosed hdisjoint hcover ⟨i, x⟩ = x := rfl
noncomputable def ktW (g : ∀ i, C(S i, Y)) : C(F, Y) :=
  (ContinuousMap.sigma g).comp
    ⟨(d0T S hclosed hdisjoint hcover).symm,
      (d0T S hclosed hdisjoint hcover).symm.continuous⟩
@[simp] theorem acGP (g : ∀ i, C(S i, Y)) (i : ι) (x : S i) :
    ktW S hclosed hdisjoint hcover g x = g i x := by
  change (ContinuousMap.sigma g)
    ((d0T S hclosed hdisjoint hcover).symm
      (d0T S hclosed hdisjoint hcover ⟨i, x⟩)) = _
  rw [Homeomorph.symm_apply_apply]
  rfl
theorem acGQ [T2Space Y] (g : ∀ i, C(S i, Y))
    (hg : ∀ i, IsCoveringMap (g i)) :
    IsCoveringMap (ktW S hclosed hdisjoint hcover g) := by
  let : ∀ i, CompactSpace (S i) := fun i => isCompact_iff_compactSpace.mp (hclosed i).isCompact
  exact (acGR g hg).comp_homeomorph
    (d0T S hclosed hdisjoint hcover).symm
noncomputable def rE3 (f : C(F, Y)) (g : ∀ i, C(S i, Y))
    (H : ∀ i, (f.restrict (S i)).Homotopy (g i)) :
    f.Homotopy (ktW S hclosed hdisjoint hcover g) where
  toFun z := gZT H
    (z.1, (d0T S hclosed hdisjoint hcover).symm z.2)
  continuous_toFun := (gZT H).continuous.comp
    (continuous_fst.prodMk
      ((d0T S hclosed hdisjoint hcover).symm.continuous.comp continuous_snd))
  map_zero_left x := by
    rw [(gZT H).apply_zero]
    change f (d0T S hclosed hdisjoint hcover
      ((d0T S hclosed hdisjoint hcover).symm x)) = f x
    rw [Homeomorph.apply_symm_apply]
  map_one_left x := (gZT H).apply_one _
@[simp] theorem acGS (f : C(F, Y)) (g : ∀ i, C(S i, Y))
    (H : ∀ i, (f.restrict (S i)).Homotopy (g i))
    (t : unitInterval) (i : ι) (x : S i) :
    rE3 S hclosed hdisjoint hcover f g H (t, x) = H i (t, x) := by
  change gZT H (t, (d0T S hclosed hdisjoint hcover).symm
    (d0T S hclosed hdisjoint hcover ⟨i, x⟩)) = _
  rw [Homeomorph.symm_apply_apply]
  rfl
theorem acGT [T2Space Y]
    (f : C(F, Y)) (g : ∀ i, C(S i, Y)) (hg : ∀ i, IsCoveringMap (g i))
    (H : ∀ i, (f.restrict (S i)).Homotopy (g i)) :
    ∃ G : C(F, Y), IsCoveringMap G ∧
      (∀ i (x : S i), G x = g i x) ∧
      ∃ K : f.Homotopy G, ∀ t i (x : S i), K (t, x) = H i (t, x) :=
  ⟨ktW S hclosed hdisjoint hcover g,
    acGQ S hclosed hdisjoint hcover g hg,
    acGP S hclosed hdisjoint hcover g,
    rE3 S hclosed hdisjoint hcover f g H,
    acGS S hclosed hdisjoint hcover f g H⟩
end PoincareMT.aY.dKg
end
section
open Set
namespace AddCircle
variable {Y : Type*} [Qa Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
theorem abXV (period : ℝ) [Fact (0 < period)]
    (f : C(Y, Qb period)) {A : Set Y} (hA : IsConnected A)
    (boundary : C(A, ℝ)) (fq : ∀ y : A, (boundary y : Qb period) = f y) :
    ∃ lift : C(Y, ℝ), (∀ y, (lift y : Qb period) = f y) ∧
      ∀ y : A, lift y = boundary y := by
  obtain ⟨y0, hy0⟩ := hA.nonempty
  let base : A := ⟨y0, hy0⟩
  let cov := isCoveringMap_coe period
  obtain ⟨lift, ⟨gcV, hlift⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts f y0 (boundary base) (fq base)
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp hA
  have heq : (fun y : A => lift y) = boundary :=
    cov.eq_of_comp_eq (lift.continuous.comp continuous_subtype_val) boundary.continuous
      (by funext y; exact (congrFun hlift y).trans (fq y).symm)
      base gcV
  exact ⟨lift, fun y => congrFun hlift y, fun y => congrFun heq y⟩
theorem m8Q
    (period : ℝ) [Fact (0 < period)]
    (f : C(Y, Qb period)) {A : Set Y} (hA : IsConnected A)
    (boundary : C(A, ℝ)) (fq : ∀ y : A, (boundary y : Qb period) = f y)
    (lower upper : ℝ) (horder : lower ≤ upper)
    (cFa : ∀ y : A, boundary y ∈ Icc lower upper) :
    ∃ (lift : C(Y, ℝ)) (endpoint : C(Y, Qb period))
      (H : f.HomotopyRel endpoint A),
      (∀ y, (lift y : Qb period) = f y) ∧
      (∀ y : A, lift y = boundary y) ∧
      (∀ y, endpoint y = ((projIcc lower upper horder (lift y) : ℝ) : Qb period)) ∧
      range endpoint ⊆ ((↑) : ℝ → Qb period) '' Icc lower upper ∧
      ∀ (t : unitInterval) (y : Y), H (t, y) =
        (((1 - (t : ℝ)) * lift y + (t : ℝ) *
          (projIcc lower upper horder (lift y) : ℝ) : ℝ) : Qb period) := by
  obtain ⟨lift, hlift, roU⟩ :=
    abXV period f hA boundary fq
  let clipped : C(Y, ℝ) :=
    ⟨fun y => projIcc lower upper horder (lift y), by fun_prop⟩
  let endpoint : C(Y, AddCircle period) := ⟨fun y => (clipped y : AddCircle period), by fun_prop⟩
  have abXW (y : A) : clipped y = lift y := by
    change (projIcc lower upper horder (lift y) : ℝ) = lift y
    rw [roU y]
    exact congrArg Subtype.val (projIcc_of_mem horder (cFa y))
  let H : f.HomotopyRel endpoint A := {
    toFun := fun z =>
      (((1 - (z.1 : ℝ)) * lift z.2 + (z.1 : ℝ) * clipped z.2 : ℝ) : Qb period)
    continuous_toFun := by fun_prop
    map_zero_left := by intro y; simpa using hlift y
    map_one_left := by intro y; simp [endpoint]
    prop' := by
      intro t y hy
      change (((1 - (t : ℝ)) * lift y + (t : ℝ) * clipped y : ℝ) : Qb period) = f y
      rw [abXW ⟨y, hy⟩]
      convert hlift y using 1
      congr 1
      ring }
  refine ⟨lift, endpoint, H, hlift, roU, fun _ => rfl, ?_, fun _ _ => rfl⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨projIcc lower upper horder (lift y),
    (projIcc lower upper horder (lift y)).property, rfl⟩
end AddCircle
end
section
open CategoryTheory
namespace FundamentalGroup
variable {X Y Z : Type*} [Qa X] [Qa Y]
  [Qa Z]
theorem map_comp_apply (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    (a : Qo X x) :
    map (g.comp f) x a = map g (f x) (map f x a) := by
  obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  rfl
theorem dgG (h : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Function.Bijective (map h.toFun x) := by
  let e := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h
  let : e.functor.Faithful := e.faithful_functor
  let : e.functor.Full := e.full_functor
  exact ⟨e.functor.map_injective, e.functor.map_surjective⟩
end FundamentalGroup
namespace ContinuousMap.HomotopyRel
variable {X : Type*} [Qa X] {f : C(X, X)} {S : Set X}
theorem eji
    (F : (ContinuousMap.id X).HomotopyRel f S) (x : X) :
    Function.Bijective (FundamentalGroup.map f x) :=
  FundamentalGroup.dgG F.nc6 x
end ContinuousMap.HomotopyRel
end
section
open Set
namespace PoincareMT.aY
theorem m9U
    {E X : Type*} (p : ℝ) [Fact (0 < p)]
    (q : X → Qb p) (K : Bool → Set E) (c : Bool → E × ℝ → X)
    {rho a b : ℝ} (jD : 0 < rho) (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hleft : ∀ z ∈ K false ×ˢ Icc (-rho) rho, q (c false z) = ((a + z.2 : ℝ) : Qb p))
    (hright : ∀ z ∈ K true ×ˢ Icc (-rho) rho, q (c true z) = ((b - z.2 : ℝ) : Qb p)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rho ∧ r < a ∧ 2 * r < b - a ∧ r < p - b ∧
      (∀ side : Bool, K side ×ˢ Icc (-r) r ⊆ K side ×ˢ Icc (-rho) rho) ∧
      Disjoint (c false '' (K false ×ˢ Icc (-r) r)) (c true '' (K true ×ˢ Icc (-r) r)) ∧
      ∀ side : Bool, ∀ z ∈ K side ×ˢ Icc (-r) r,
        c side z ∈ q ⁻¹' AddCircle.nV p a b ↔ 0 ≤ z.2 := by
  let r := min rho (min (a / 3) (min ((b - a) / 3) ((p - b) / 3)))
  have hr : 0 < r := lt_min jD (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have a2A : r ≤ rho := min_le_left _ _
  have hra : r ≤ a / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have eHC : r ≤ (b - a) / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrp : r ≤ (p - b) / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub (side : Bool) : K side ×ˢ Icc (-r) r ⊆ K side ×ˢ Icc (-rho) rho := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have fek (t : ℝ) (ht : t ∈ Icc (-r) r) : a + t ∈ Ico (0 : ℝ) (0 + p) := by
    constructor <;> linarith [ht.1, ht.2]
  have gua (t : ℝ) (ht : t ∈ Icc (-r) r) : b - t ∈ Ico (0 : ℝ) (0 + p) := by
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨r, hr, a2A, by linarith, by linarith, by linarith, hsub, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨z, hz, hzx⟩ := hx
    obtain ⟨w, hw, hwx⟩ := hy
    have heq : ((a + z.2 : ℝ) : Qb p) = ((b - w.2 : ℝ) : Qb p) := by
      rw [← hleft z (hsub false hz), ← hright w (hsub true hw), hzx, hwx]
    have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (fek z.2 hz.2) (gua w.2 hw.2)).mp heq
    linarith [hz.2.2, hw.2.2]
  · intro side z hz
    cases side with
    | false =>
      change q (c false z) ∈ AddCircle.nV p a b ↔ _
      rw [hleft z (hsub false hz), AddCircle.dve p ha.le hb
        (by simpa only [zero_add] using fek z.2 hz.2)]
      constructor
      · intro h
        linarith [h.1]
      · intro h
        exact ⟨by linarith, by linarith [hz.2.2]⟩
    | true =>
      change q (c true z) ∈ AddCircle.nV p a b ↔ _
      rw [hright z (hsub true hz), AddCircle.dve p ha.le hb
        (by simpa only [zero_add] using gua z.2 hz.2)]
      constructor
      · intro h
        linarith [h.2]
      · intro h
        exact ⟨by linarith [hz.2.2], by linarith⟩
end PoincareMT.aY
end
section
open Set Topology unitInterval
open scoped unitInterval
namespace PoincareMT.aY
theorem acw3
    {X Y M : Type*} [Qa X] [Qa Y] [Qa M]
    (p : C(X, M)) (R : Set M) (F : Bool → Set M)
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (G : I → X ≃ₜ X) (hG : Qf (fun z : I × X => G z.1 z.2))
    (hzero : ∀ x, G 0 x = x)
    (hmark : ∀ a, (G a) ⁻¹' (p ⁻¹' (F false ∪ F true)) = p ⁻¹' (F false ∪ F true))
    (b : Bool) (j : C(Y, X)) (gamma : C(Y, F b))
    (kN : ∀ y, (gamma y : M) = p (j y)) :
    ∃ (gamma' : C(Y, F b)) (eta : gamma.Homotopy gamma'),
      (∀ y, (gamma' y : M) = p (G 1 (j y))) ∧
      ∀ a y, (eta (a, y) : M) = p (G a (j y)) := by
  have dzD (y : Y) : p (j y) ∈ F false ∪ F true := by
    rw [← kN y]
    cases b with
    | false => exact Or.inl (gamma y).property
    | true => exact Or.inr (gamma y).property
  have hm (a : I) (y : Y) : p (G a (j y)) ∈ F false ∪ F true := by
    change j y ∈ (G a) ⁻¹' (p ⁻¹' (F false ∪ F true))
    rw [hmark]
    exact dzD y
  let H : C(I × Y, ↥(F false ∪ F true)) :=
    ⟨fun z => ⟨p (G z.1 (j z.2)), hm z.1 z.2⟩,
      (p.continuous.comp
        (hG.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd)))).subtype_mk _⟩
  have hH0 (y : Y) : (H (0, y) : M) = (gamma y : M) := by
    change p (G 0 (j y)) = _
    rw [hzero, kN]
  obtain ⟨gamma', eta, jh⟩ :=
    acwZ F hF hopen hdis b gamma H hH0
  refine ⟨gamma', eta, ?_, jh⟩
  intro y
  have he : eta (1, y) = gamma' y := eta.map_one_left y
  exact (congrArg Subtype.val he).symm.trans (jh 1 y)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem acuO
    {E X Z : Type*} (c : E × ℝ → X) (rim : Bool → Z → E)
    (G : X → X) (f : ℝ × Z → X) (a : ℝ) {A : Set Z}
    (hbase : ∀ b z, z ∈ A → c (rim b z, 0) = f (if b then 1 else -1, z))
    (oW : ∀ b z, z ∈ A → G (c (rim b z, 0)) = c (rim b z, a))
    {z : ℝ × Z} (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ A) :
    cqb c rim G f a z = G (f z) := by
  unfold cqb
  split_ifs with nW tW
  · have ht : z.1 = -1 := le_antisymm nW hz.1.1
    rw [ht]
    have hh := (oW false z.2 hz.2).symm.trans (congrArg G (hbase false z.2 hz.2))
    have bgZ : z = (-1, z.2) := Prod.ext ht rfl
    rw [bgZ]
    norm_num at hh ⊢
    exact hh
  · have ht : z.1 = 1 := le_antisymm hz.1.2 tW
    rw [ht]
    have hh := (oW true z.2 hz.2).symm.trans (congrArg G (hbase true z.2 hz.2))
    have bgZ : z = (1, z.2) := Prod.ext ht rfl
    rw [bgZ]
    norm_num at hh ⊢
    exact hh
  · rfl
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem acuU
    {E X : Type*} [Qa E] [Zero E]
    [Qa X] [T2Space X]
    {K : Set E} (hK : Qh K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X) (hc : Qg c (K ×ˢ Icc (0 : ℝ) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) r) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ico (0 : ℝ) r))) :
    ∃ D : C(X, X), Function.Injective D ∧
      range D = (c '' (K ×ˢ Ico (0 : ℝ) (r / 2)))ᶜ ∧
      (∀ z ∈ K ×ˢ Icc (0 : ℝ) r, D (c z) = c (z.1, r / 2 + z.2 / 2)) ∧
      ∀ x, x ∉ c '' (K ×ˢ Icc (0 : ℝ) r) → D x = x := by
  classical
  let P := K ×ˢ Icc (0 : ℝ) r
  let A := c '' P
  have hA : IsClosed A := ((hK.prod isCompact_Icc).image_of_continuousOn hc).isClosed
  obtain ⟨k, hk, hleft, hright, a29⟩ := hi.dth
  have hinj : InjOn c P := by
    intro z hz w hw heq
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) heq)
  have aJy {s : ℝ} (hs : s ∈ Icc (0 : ℝ) r) :
      r / 2 + s / 2 ∈ Icc (0 : ℝ) r := by
    constructor <;> linarith [hs.1, hs.2]
  let d0 : X → X := fun y => c ((k y).1, r / 2 + (k y).2 / 2)
  have hd0 : Qg d0 A := by
    apply hc.comp (hk.fst.prodMk (continuousOn_const.add (hk.snd.div_const 2)))
    intro y hy
    exact ⟨(a29 hy).1, aJy (a29 hy).2⟩
  have hfix : EqOn d0 id (frontier A) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hA.frontier_subset hy
    have hzr : z.2 = r := by
      by_contra hn
      have hzi : c z ∈ interior A :=
        (ho.subset_interior_iff.mpr (image_mono (prod_mono Subset.rfl Ico_subset_Icc_self)))
          ⟨z, ⟨hz.1, hz.2.1, lt_of_le_of_ne hz.2.2 hn⟩, rfl⟩
      exact hy.2 hzi
    change c ((k (c z)).1, r / 2 + (k (c z)).2 / 2) = c z
    rw [hleft z hz]
    apply congrArg c
    refine Prod.ext rfl ?_
    change r / 2 + z.2 / 2 = z.2
    linarith
  let d : X → X := fun y => if y ∈ A then d0 y else y
  have hd : Qf d := by
    apply continuous_if
    · exact fun y hy => hfix hy
    · change Qg d0 (closure A)
      rwa [hA.closure_eq]
    · exact continuous_id.continuousOn
  let D : C(X, X) := ⟨d, hd⟩
  have hvalue (z : E × ℝ) (hz : z ∈ P) :
      D (c z) = c (z.1, r / 2 + z.2 / 2) := by
    change (if c z ∈ A then d0 (c z) else c z) = _
    rw [if_pos (mem_image_of_mem c hz)]
    change c ((k (c z)).1, r / 2 + (k (c z)).2 / 2) = _
    rw [hleft z hz]
  have hout (x : X) (hx : x ∉ A) : D x = x := if_neg hx
  have hDA {x : X} (hx : x ∈ A) : D x ∈ A := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hvalue z hz]
    exact mem_image_of_mem c ⟨hz.1, aJy hz.2⟩
  have hDi : Function.Injective D := by
    intro x y hxy
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨w, hw, rfl⟩ := hy
        rw [hvalue z hz, hvalue w hw] at hxy
        have heq := hinj (x₁ := (z.1, r / 2 + z.2 / 2))
          (x₂ := (w.1, r / 2 + w.2 / 2)) ⟨hz.1, aJy hz.2⟩ ⟨hw.1, aJy hw.2⟩ hxy
        have fO := congrArg Prod.fst heq
        have hlast := congrArg Prod.snd heq
        apply congrArg c
        refine Prod.ext fO ?_
        change r / 2 + z.2 / 2 = r / 2 + w.2 / 2 at hlast
        linarith
      · exact False.elim (hy (by rw [← hout y hy, ← hxy]; exact hDA hx))
    · by_cases hy : y ∈ A
      · exact False.elim (hx (by rw [← hout x hx, hxy]; exact hDA hy))
      · simpa only [hout x hx, hout y hy] using hxy
  refine ⟨D, hDi, ?_, hvalue, hout⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩ ⟨w, hw, heq⟩
    have hwP : w ∈ P := ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩
    by_cases hx : x ∈ A
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hvalue z hz] at heq
      have he := congrArg Prod.snd
        (hinj (x₂ := (z.1, r / 2 + z.2 / 2)) hwP ⟨hz.1, aJy hz.2⟩ heq)
      change w.2 = r / 2 + z.2 / 2 at he
      linarith [hw.2.2, hz.2.1]
    · rw [hout x hx] at heq
      exact hx ⟨w, hwP, heq⟩
  · intro hy
    by_cases hyA : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hyA
      have hge : r / 2 ≤ z.2 := by
        by_contra hn
        exact hy ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge hn⟩, rfl⟩
      have hzP : (z.1, 2 * z.2 - r) ∈ P :=
        ⟨hz.1, by constructor <;> linarith [hz.2.2]⟩
      refine ⟨c (z.1, 2 * z.2 - r), ?_⟩
      rw [hvalue _ hzP]
      apply congrArg c
      refine Prod.ext rfl ?_
      change r / 2 + (2 * z.2 - r) / 2 = z.2
      ring
    · exact ⟨y, hout y hyA⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem acsH
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) {u v p : E} (o8 : A v - A u ≠ 0)
    (hp : p ∈ affineSpan ℝ ({u, v} : Set E)) (hpzero : A p = 0) :
    ∃ F : C3 ≃ᴬ[ℝ] E, F 0 = p ∧
      (∀ z, A (F z) = z.2) ∧ F.symm u = ((0, 0), A u) ∧
      F.symm v = ((0, 0), A v) := by
  let ell : E →ₗ[ℝ] ℝ := A.linear
  let d : E := (A v - A u)⁻¹ • (v - u)
  have hd : ell d = 1 := by
    change A.linear ((A v - A u)⁻¹ • (v - u)) = 1
    have hsub : A.linear (v - u) = A v - A u := A.linearMap_vsub v u
    rw [map_smul, hsub]
    exact inv_mul_cancel₀ o8
  have hell : ell ≠ 0 := by
    intro h
    have h0 : ell d = 0 := by rw [h]; rfl
    linarith
  have hker : Module.finrank ℝ ell.ker = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    omega
  let e : (ℝ × ℝ) ≃ₗ[ℝ] ell.ker := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod, hker])
  let L : C3 →ₗ[ℝ] E :=
    (ell.ker.subtype.comp e.toLinearMap).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ) +
      (LinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight d
  have hL (z : C3) : L z = (e z.1 : E) + z.2 • d := rfl
  have ju (z : C3) : ell (L z) = z.2 := by
    have he0 : ell (e z.1 : E) = 0 := (e z.1).property
    rw [hL, map_add, map_smul, he0, hd]
    simp
  have hi : Function.Injective L := by
    intro x y hxy
    have hlast : x.2 = y.2 := (ju x).symm.trans ((congrArg ell hxy).trans (ju y))
    have fO : (e x.1 : E) = e y.1 := by
      have heq : (e x.1 : E) + y.2 • d = (e y.1 : E) + y.2 • d := by
        simpa only [hL, hlast] using hxy
      exact add_right_cancel heq
    exact Prod.ext (e.injective (Subtype.ext fO)) hlast
  have hsurj : Function.Surjective L := by
    intro x
    let y : ell.ker := ⟨x - ell x • d, by
      change ell (x - ell x • d) = 0
      rw [map_sub, map_smul, hd]
      simp⟩
    refine ⟨(e.symm y, ell x), ?_⟩
    rw [hL, e.apply_symm_apply]
    change x - ell x • d + ell x • d = x
    abel
  let B := (LinearEquiv.ofBijective L ⟨hi, hsurj⟩).toContinuousLinearEquiv
  let F := B.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ E p)
  have hF (z : C3) : F z = L z + p := add_comm _ _
  have hFp : F 0 = p := by rw [hF, map_zero, zero_add]
  have f2U (z : C3) : A (F z) = z.2 := by
    rw [hF]
    change A (L z +ᵥ p) = z.2
    rw [A.map_vadd, hpzero]
    exact (add_zero _).trans (ju z)
  obtain ⟨t, htp⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  have hvalue : u + t • (v - u) = p := by
    rw [AffineMap.lineMap_apply_module] at htp
    calc
      u + t • (v - u) = (1 - t) • u + t • v := by module
      _ = p := htp
  have dB4 : t * (A v - A u) = -A u := by
    have h := congrArg A htp
    rw [A.apply_lineMap, AffineMap.lineMap_apply_module, hpzero] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have eAK : t = -A u * (A v - A u)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (eq_div_iff o8).mpr dB4
  have mJ (r : ℝ) : F ((0, 0), r) = r • d + p := by
    rw [hF, hL]
    change (e (0 : ℝ × ℝ) : E) + r • d + p = r • d + p
    rw [map_zero]
    change (0 : E) + r • d + p = r • d + p
    rw [zero_add]
  have ftl : F ((0, 0), A u) = u := by
    rw [mJ, ← hvalue, eAK]
    dsimp only [d]
    module
  have iN5 : F ((0, 0), A v) = v := by
    calc
      F ((0, 0), A v) = F ((0, 0), A u) + (A v - A u) • d := by
        rw [mJ, mJ]
        module
      _ = u + (v - u) := by
        rw [ftl]
        dsimp only [d]
        rw [smul_smul, mul_inv_cancel₀ o8, one_smul]
      _ = v := by abel
  exact ⟨F, hFp, f2U,
    (congrArg F.symm ftl).symm.trans (F.symm_apply_apply _),
    (congrArg F.symm iN5).symm.trans (F.symm_apply_apply _)⟩
set_option backward.isDefEq.respectTransparency false in
theorem acsE
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    (A : E →ᴬ[ℝ] ℝ) {u v p : E} (hu : A u < 0) (hv : 0 < A v)
    (hp : p ∈ segment ℝ u v) (hpzero : A p = 0)
    {O : Set E} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (F : C3 ≃ᴬ[ℝ] E) (V : Set E),
      IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ F 0 = p ∧
      (∀ z, A (F z) = z.2) ∧
      ∀ z, F z ∈ V → (F z ∈ segment ℝ u v ↔ z.1 = 0) := by
  have o8 : A v - A u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
  obtain ⟨F, hF, ju, hFu, hFv⟩ := acsH hdim
    A.toAffineMap o8 (convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hp)) hpzero
  change (∀ z, A (F z) = z.2) at ju
  change F.symm u = ((0, 0), A u) at hFu
  change F.symm v = ((0, 0), A v) at hFv
  let V := O ∩ A ⁻¹' Ioo (A u) (A v)
  refine ⟨F, V, hO.inter (isOpen_Ioo.preimage A.continuous),
    ⟨hpO, by simpa only [mem_preimage, mem_Ioo, hpzero] using And.intro hu hv⟩,
    inter_subset_left, hF, ju, ?_⟩
  intro z hz
  have hmem : F z ∈ segment ℝ u v ↔
      z ∈ segment ℝ (((0, 0), A u) : C3) ((0, 0), A v) := by
    have heq : F.symm '' segment ℝ u v = segment ℝ (F.symm u) (F.symm v) :=
      image_segment ℝ F.symm.toAffineEquiv.toAffineMap u v
    rw [← hFu, ← hFv, ← heq]
    constructor
    · intro h
      exact ⟨F z, h, F.symm_apply_apply z⟩
    · rintro ⟨y, hy, hyz⟩
      have heq : y = F z := by
        simpa only [F.apply_symm_apply] using congrArg F hyz
      exact heq ▸ hy
  rw [hmem]
  constructor
  · intro cSD
    obtain ⟨t, _, htz⟩ := (segment_eq_image_lineMap ℝ _ _).subset cSD
    have h := congrArg Prod.fst htz
    change z.1 = (0, 0)
    simpa [AffineMap.lineMap_apply_module] using h.symm
  · intro mCK
    let axis : ℝ →ᵃ[ℝ] C3 := (LinearMap.inr ℝ (ℝ × ℝ) ℝ).toAffineMap
    have hlast : z.2 ∈ segment ℝ (A u) (A v) := by
      rw [segment_eq_Icc (hu.trans hv).le]
      have hh : A u < z.2 ∧ z.2 < A v := by
        have hh : A u < A (F z) ∧ A (F z) < A v := hz.2
        simpa only [ju] using hh
      exact ⟨hh.1.le, hh.2.le⟩
    have hh := mem_image_of_mem axis hlast
    rw [image_segment ℝ axis] at hh
    have cmo : axis z.2 = z := Prod.ext mCK.symm rfl
    rw [cmo] at hh
    exact hh
end PoincareMT.aY
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli.bRq
local notation "I" => Icc (0 : ℝ) 1
theorem i2s {C X : Type*} {f : C × I → X}
    (hi : Function.Injective f) (x y : C) (s t : I) :
    f (x,s) = f (y,t) ↔
      f (x,⟨0,by norm_num⟩) = f (y,⟨0,by norm_num⟩) ∧ s = t := by
  constructor
  · intro h
    have hxy := hi h
    exact ⟨congrArg (fun z => f (z,⟨0,by norm_num⟩)) (congrArg Prod.fst hxy),
      congrArg Prod.snd hxy⟩
  · rintro ⟨hxy,hst⟩
    have hbase := hi hxy
    have hxy' : x = y := congrArg Prod.fst hbase
    exact congrArg f (Prod.ext hxy' hst)
theorem ry6 {C D X : Type*}
    {f : C × I → X} {g : D × I → X} (hd : Disjoint (range f) (range g))
    (x : C) (y : D) (s t : I) :
    f (x,s) = g (y,t) ↔
      f (x,⟨0,by norm_num⟩) = g (y,⟨0,by norm_num⟩) ∧ s = t := by
  have hne (s t : I) : f (x,s) ≠ g (y,t) := fun h =>
    disjoint_left.mp hd (mem_range_self (x,s)) (h ▸ mem_range_self (y,t))
  exact iff_of_false (hne s t) (fun h => hne _ _ h.1)
end PoincareMT.aY.dO.Annuli.bRq
end
section
open Set Topology
namespace Homeomorph
variable {T X : Type*} [Qa T] [Qa X]
  {S : Set X}
theorem gYF
    (F : T → S ≃ₜ S) (hS : IsClosed S)
    (hF : Qf (fun z : T × S => F z.1 z.2))
    (hfix : ∀ t (x : S), (x : X) ∈ frontier S → F t x = x) :
    Qf (fun z : T × X => (F z.1).aY7 hS (hfix z.1) z.2) := by
  let G := fun z : T × X => (F z.1).aY7 hS (hfix z.1) z.2
  have lU : Qg G (Prod.snd ⁻¹' S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let a : (Prod.snd ⁻¹' S : Set (T × X)) → T × S :=
      fun z => (z.1.1, ⟨z.1.2, z.property⟩)
    have ha : Continuous a := by fun_prop
    convert continuous_subtype_val.comp (hF.comp ha) using 1
    ext z
    exact (F z.1.1).bBo hS (hfix z.1.1) z.property
  have abY : EqOn G Prod.snd (Prod.snd ⁻¹' closure Sᶜ) := by
    intro z hz
    by_cases hx : z.2 ∈ S
    · exact (F z.1).ga1 hS (hfix z.1)
        (by rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure hx, hz⟩)
    · exact (F z.1).b7E hS (hfix z.1) hx
  have hcover : (Prod.snd ⁻¹' S : Set (T × X)) ∪
      Prod.snd ⁻¹' closure Sᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z.2 ∈ S
    · exact Or.inl hz
    · exact Or.inr (subset_closure hz)
  have h := lU.union_of_isClosed
    (continuous_snd.continuousOn.congr abY)
    (hS.preimage continuous_snd) (isClosed_closure.preimage continuous_snd)
  rw [hcover] at h
  exact continuousOn_univ.mp h
theorem kqN
    (F : T → S ≃ₜ S) (hS : IsClosed S)
    (hF : Qf (fun z : T × S => (F z.1).symm z.2))
    (hfix : ∀ t (x : S), (x : X) ∈ frontier S → F t x = x) :
    Qf (fun z : T × X => ((F z.1).aY7 hS (hfix z.1)).symm z.2) := by
  have cUl (t : T) (x : S) (hx : (x : X) ∈ frontier S) : (F t).symm x = x := by
    apply (F t).injective
    rw [(F t).apply_symm_apply, hfix t x hx]
  exact gYF (fun t => (F t).symm) hS hF cUl
end Homeomorph
end
section
namespace PoincareMT.aY.dh7
universe u
variable {I K : Type u} (G : I → Type u) (J : K → Type u)
  [∀ i, Group (G i)] [∀ k, Group (J k)]
theorem accn [Qk I] [Qk K]
    {H : Type u} [Group H] (i : I) (k : K)
    (f : H →* G i) (g : H →* J k)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ c : Equiv.Perm ((∀ j, G j) × (∀ l, J l)),
      ∀ h (p : (∀ j, G j) × (∀ l, J l)),
        c (Function.update p.1 i (f h * p.1 i), p.2) =
          ((c p).1, Function.update (c p).2 k (g h * (c p).2 k)) := by
  classical
  obtain ⟨c₂, hc₂⟩ := acco f g hf hg
  let E := (Equiv.prodCongr (Equiv.piSplitAt i G) (Equiv.piSplitAt k J)).trans
    (Equiv.prodProdProdComm _ _ _ _)
  let c := E.trans ((Equiv.prodCongr c₂ (Equiv.refl _)).trans E.symm)
  have hE (p : (∀ j, G j) × (∀ l, J l)) :
      E (c p) = (c₂ (E p).1, (E p).2) := by
    exact E.apply_symm_apply _
  have fO (h : H) (p : (∀ j, G j) × (∀ l, J l)) :
      E (Function.update p.1 i (f h * p.1 i), p.2) =
        ((f h * (E p).1.1, (E p).1.2), (E p).2) := by
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
    · exact Function.update_self _ _ _
    · funext j
      exact Function.update_of_ne j.property _ _
  have kJ (h : H) (p : (∀ j, G j) × (∀ l, J l)) :
      E (p.1, Function.update p.2 k (g h * p.2 k)) =
        (((E p).1.1, g h * (E p).1.2), (E p).2) := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
    · exact Function.update_self _ _ _
    · funext j
      exact Function.update_of_ne j.property _ _
  refine ⟨c, ?_⟩
  intro h p
  apply E.injective
  rw [hE, fO, kJ, hE]
  exact Prod.ext (hc₂ h (E p).1) rfl
end PoincareMT.aY.dh7
end
section
namespace FundamentalGroup
variable {X Y : Type*} [Qa X] [Qa Y]
theorem acce
    {Z : Type*} [Qa Z] {x y z : Z}
    (p : Path x y) (q : Path y z) :
    fundamentalGroupMulEquivOfPath (p.trans q) =
      (fundamentalGroupMulEquivOfPath p).trans
        (fundamentalGroupMulEquivOfPath q) := by
  let a := (CategoryTheory.Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk z)).symm
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.trans q)))
  let ap := (CategoryTheory.Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk y)).symm
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))
  let aq := (CategoryTheory.Groupoid.isoEquivHom (FundamentalGroupoid.mk y)
    (FundamentalGroupoid.mk z)).symm
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q))
  have ha : a = ap.trans aq := by
    apply CategoryTheory.Iso.ext
    change Path.Homotopic.Quotient.mk (p.trans q) =
      (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q)
    exact (Path.Homotopic.Quotient.mk_trans p q).symm
  change a.conj = ap.conj.trans aq.conj
  rw [ha]
  ext gamma
  exact CategoryTheory.Iso.trans_conj ap aq gamma
theorem nb3
    {Z : Type*} [Qa Z] {x y : Z} (p : Path x y) :
    fundamentalGroupMulEquivOfPath p.symm =
      (fundamentalGroupMulEquivOfPath p).symm := by
  let a := (CategoryTheory.Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk y)).symm
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))
  let as := (CategoryTheory.Groupoid.isoEquivHom (FundamentalGroupoid.mk y)
    (FundamentalGroupoid.mk x)).symm
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p.symm))
  have ha : as = a.symm := by
    apply CategoryTheory.Iso.ext
    rfl
  change as.conj = a.symm.conj
  rw [ha]
theorem accf (f : C(X, Y)) {x₀ x₁ : X} (p : Path x₀ x₁) :
    (map f x₁).comp (fundamentalGroupMulEquivOfPath p).toMonoidHom =
      (fundamentalGroupMulEquivOfPath (p.map f.continuous)).toMonoidHom.comp (map f x₀) := by
  ext gamma
  change Path.Homotopic.Quotient.map
    ((Path.Homotopic.Quotient.mk p).symm.trans
      (gamma.trans (Path.Homotopic.Quotient.mk p))) f =
    (Path.Homotopic.Quotient.mk (p.map f.continuous)).symm.trans
      ((Path.Homotopic.Quotient.map gamma f).trans
        (Path.Homotopic.Quotient.mk (p.map f.continuous)))
  rw [Path.Homotopic.Quotient.map_trans, Path.Homotopic.Quotient.map_trans,
    Path.Homotopic.Quotient.map_symm, Path.Homotopic.Quotient.mk_map]
theorem accg (f : C(X, Y)) {x₀ x₁ : X} (p : Path x₀ x₁) :
    (map f x₁).range = (map f x₀).range.map
      (fundamentalGroupMulEquivOfPath (p.map f.continuous)).toMonoidHom := by
  have hr : (fundamentalGroupMulEquivOfPath p).toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top.mpr (fundamentalGroupMulEquivOfPath p).surjective
  rw [MonoidHom.map_range, ← accf, MonoidHom.range_comp,
    hr, ← MonoidHom.range_eq_map]
theorem acch
    {E₀ E₁ X : Type*} [Qa E₀] [Qa E₁]
    [Qa X]
    (i₀ : C(E₀, X)) (i₁ : C(E₁, X)) (x₀ : E₀) (x₁ : E₁)
    (k₀ : Path (i₀ x₀) (i₁ x₁))
    (hc : (map i₀ x₀).range.Commensurable
      (((fundamentalGroupMulEquivOfPath k₀.symm).toMonoidHom.comp
        (map i₁ x₁)).range))
    {x : E₀} (l : Path x₀ x) :
    (map i₀ x).range.Commensurable
      (((fundamentalGroupMulEquivOfPath
        ((l.map i₀.continuous).symm.trans k₀).symm).toMonoidHom.comp
        (map i₁ x₁)).range) := by
  let q := l.map i₀.continuous
  let Q := (fundamentalGroupMulEquivOfPath q).toMonoidHom
  let H₀ := (map i₀ x₀).range
  let K₀ := ((fundamentalGroupMulEquivOfPath k₀.symm).toMonoidHom.comp
    (map i₁ x₁)).range
  let Hx := (map i₀ x).range
  let Kx := ((fundamentalGroupMulEquivOfPath (q.symm.trans k₀).symm).toMonoidHom.comp
    (map i₁ x₁)).range
  have hH : Hx = H₀.map Q := by
    exact accg i₀ l
  have hQ :
      (fundamentalGroupMulEquivOfPath (q.symm.trans k₀).symm).toMonoidHom.comp
          (map i₁ x₁) =
        Q.comp ((fundamentalGroupMulEquivOfPath k₀.symm).toMonoidHom.comp
          (map i₁ x₁)) := by
    ext gamma
    rw [nb3,
      acce,
      nb3]
    have hs :
        ((fundamentalGroupMulEquivOfPath q).symm.trans
          (fundamentalGroupMulEquivOfPath k₀)).symm =
        (fundamentalGroupMulEquivOfPath k₀).symm.trans
          (fundamentalGroupMulEquivOfPath q) := by
      ext gamma
      rfl
    rw [hs, nb3]
    rfl
  have hK : Kx = K₀.map Q := by
    change ((fundamentalGroupMulEquivOfPath (q.symm.trans k₀).symm).toMonoidHom.comp
      (map i₁ x₁)).range = _
    rw [hQ, MonoidHom.range_comp]
  change Hx.Commensurable Kx
  rw [hH, hK]
  constructor
  · rw [Subgroup.relIndex_map_map_of_injective H₀ K₀
      (fundamentalGroupMulEquivOfPath q).injective]
    exact hc.1
  · rw [Subgroup.relIndex_map_map_of_injective K₀ H₀
      (fundamentalGroupMulEquivOfPath q).injective]
    exact hc.2
end FundamentalGroup
end
section
open Set Metric SignType
namespace amA
private theorem ruk {X : Type*} [Qa X]
    {T : Set X} (hT : IsPreconnected T) (g : X → ℝ)
    (hg : Qg g T) (hne : ∀ z ∈ T, g z ≠ 0)
    {x y : X} (hx : x ∈ T) (hy : y ∈ T) : sign (g x) = sign (g y) := by
  have hc : Qg (fun z => sign (g z)) T := fun z hz =>
    (continuousAt_sign_of_ne_zero (hne z hz)).comp_continuousWithinAt (hg z hz)
  exact (hT.image _ hc).subsingleton (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
variable {P Q : Type*} [Qa P] [Qt P]
  [Qa Q]
theorem rul
    (e : Qd (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : P) (hp : (p, (0 : ℝ)) ∈ e.source) :
    ∃ s : Qm, bwU e p s := by
  obtain ⟨O, V, hO, hpO, hV, h0V, hOV⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds hp)
  obtain ⟨W, hWO, hW, hpW, hWc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : Qt P) p O (hO.mem_nhds hpO)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let U := W ×ˢ Ioo (-r) r
  let Up := W ×ˢ Ioo (0 : ℝ) r
  let Um := W ×ˢ Ioo (-r) (0 : ℝ)
  have hU : IsOpen U := hW.prod isOpen_Ioo
  have hpU : (p, (0 : ℝ)) ∈ U := ⟨hpW, neg_lt_zero.mpr hr, hr⟩
  have hUs : U ⊆ e.source := by
    intro z hz
    apply hOV
    refine ⟨hWO hz.1, hball ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hz.2
  have hUp : Up ⊆ U := fun z hz =>
    ⟨hz.1, lt_trans (neg_lt_zero.mpr hr) hz.2.1, hz.2.2⟩
  have hUm : Um ⊆ U := fun z hz => ⟨hz.1, hz.2.1, lt_trans hz.2.2 hr⟩
  have iVO : IsPreconnected Up :=
    hWc.isPreconnected.prod (convex_Ioo (0 : ℝ) r).isPreconnected
  have mZV : IsPreconnected Um :=
    hWc.isPreconnected.prod (convex_Ioo (-r) (0 : ℝ)).isPreconnected
  have iVP : ∀ z ∈ Up, (e z).2 ≠ 0 := by
    intro z hz he
    exact (ne_of_gt hz.2.1) ((hpair z (hUs (hUp hz))).mp he)
  have mZW : ∀ z ∈ Um, (e z).2 ≠ 0 := by
    intro z hz he
    exact (ne_of_lt hz.2.2) ((hpair z (hUs (hUm hz))).mp he)
  have hr2 : 0 < r / 2 := by positivity
  have hpr : (p, r / 2) ∈ Up := ⟨hpW, hr2, by linarith⟩
  have hmr : (p, -(r / 2)) ∈ Um := ⟨hpW, by linarith, neg_lt_zero.mpr hr2⟩
  let sp := sign (e (p, r / 2)).2
  let sm := sign (e (p, -(r / 2))).2
  have hsp : sp ≠ 0 := sign_ne_zero.mpr (iVP _ hpr)
  have aeB : ∀ z ∈ Up, sign (e z).2 = sp := by
    intro z hz
    exact ruk iVO (fun z => (e z).2)
      (e.continuousOn.mono (hUp.trans hUs)).snd iVP hz hpr
  have aec : ∀ z ∈ Um, sign (e z).2 = sm := by
    intro z hz
    exact ruk mZV (fun z => (e z).2)
      (e.continuousOn.mono (hUm.trans hUs)).snd mZW hz hmr
  have hcases : ∀ z ∈ U,
      sign (e z).2 = 0 ∨ sign (e z).2 = sp ∨ sign (e z).2 = sm := by
    intro z hz
    rcases lt_trichotomy z.2 0 with hn | he | hpz
    · exact Or.inr (Or.inr (aec z ⟨hz.1, hz.2.1, hn⟩))
    · exact Or.inl (sign_eq_zero_iff.mpr ((hpair z (hUs hz)).mpr he))
    · exact Or.inr (Or.inl (aeB z ⟨hz.1, hpz, hz.2.2⟩))
  have hbase : ((e (p, (0 : ℝ))).1, (0 : ℝ)) = e (p, 0) := by
    apply Prod.ext
    · rfl
    · exact ((hpair (p, 0) hp).mpr rfl).symm
  have aJ1 : IsOpen
      ((fun a : ℝ => ((e (p, 0)).1, a)) ⁻¹' (e '' U)) :=
    (e.isOpen_image_of_subset_source hU hUs).preimage
      (continuous_const.prodMk continuous_id)
  have hzero : (0 : ℝ) ∈ (fun a : ℝ => ((e (p, 0)).1, a)) ⁻¹' (e '' U) := by
    change ((e (p, 0)).1, (0 : ℝ)) ∈ e '' U
    rw [hbase]
    exact mem_image_of_mem e hpU
  obtain ⟨d, hd, dWu⟩ := Metric.isOpen_iff.mp aJ1 0 hzero
  have hd2 : 0 < d / 2 := by positivity
  have himage (a : ℝ) (ha : |a| < d) : ((e (p, 0)).1, a) ∈ e '' U := by
    apply dWu
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ha
  have hpos : (1 : Qm) = 0 ∨ 1 = sp ∨ 1 = sm := by
    obtain ⟨z, hz, he⟩ := himage (d / 2) (by rw [abs_of_pos hd2]; linarith)
    have h := hcases z hz
    rw [he, sign_pos hd2] at h
    exact h
  have hneg : (-1 : Qm) = 0 ∨ -1 = sp ∨ -1 = sm := by
    obtain ⟨z, hz, he⟩ := himage (-(d / 2)) (by
      rw [abs_neg, abs_of_pos hd2]
      linarith)
    have h := hcases z hz
    rw [he, sign_neg (neg_lt_zero.mpr hd2)] at h
    exact h
  have aCw : sm = -sp := by
    have cOt : ∀ a b : Qm,
        ((1 : Qm) = 0 ∨ 1 = a ∨ 1 = b) →
        ((-1 : SignType) = 0 ∨ -1 = a ∨ -1 = b) → b = -a := by decide
    exact cOt sp sm hpos hneg
  refine ⟨sp, hsp, U, hU, hpU, hUs, ?_⟩
  intro z hz
  rcases lt_trichotomy z.2 0 with hn | he | hpz
  · rw [aec z ⟨hz.1, hz.2.1, hn⟩, aCw, sign_neg hn, mul_neg, mul_one]
  · rw [(hpair z (hUs hz)).mpr he, sign_zero, he, sign_zero, mul_zero]
  · rw [aeB z ⟨hz.1, hpz, hz.2.2⟩, sign_pos hpz, mul_one]
noncomputable def nbY
    (e : Qd (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : {p : P // (p, (0 : ℝ)) ∈ e.source}) : Qm :=
  (rul e hpair p.val p.property).choose
theorem nbZ
    (e : Qd (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : {p : P // (p, (0 : ℝ)) ∈ e.source}) :
    bwU e p.val (nbY e hpair p) :=
  (rul e hpair p.val p.property).choose_spec
theorem acbO
    (e : Qd (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0) :
    IsLocallyConstant (nbY e hpair) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨W, hW, hp, hsign⟩ :=
    (nbZ e hpair p).exists_open
  refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hp, ?_⟩
  intro q hq
  exact (nbZ e hpair q).unique (hsign q.val hq)
end amA
end
section
open Set Metric
namespace OpenPartialHomeomorph
variable {E : Type*} [Qc E] [Qe ℝ E]
theorem absK (x : E) {U : Set E}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ e : Qd E E, e.source = univ ∧ e.target ⊆ U ∧
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ EqOn e id V := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hr2 : 0 < r / 2 := by positivity
  let F : E ≃ₜ E := (Homeomorph.smulOfNeZero (r / 2) hr2.ne').trans (Homeomorph.addRight x)
  have hF (z : E) : F z = (r / 2) • z + x := rfl
  have hdist (z : E) : dist (F z) x = (r / 2) * ‖z‖ := by
    rw [hF, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr2]
  let e := F.symm.transOpenPartialHomeomorph
    ((aU7 : Qd E E).transHomeomorph F)
  refine ⟨e, ?_, ?_, F '' ball 0 1, F.isOpenMap _ isOpen_ball, ?_, ?_⟩
  · change F.symm ⁻¹' univ = univ
    exact preimage_univ
  · intro y hy
    change F.symm y ∈ ball (0 : E) 2 at hy
    apply hball
    rw [mem_ball]
    have hn : ‖F.symm y‖ < 2 := mem_ball_zero_iff.mp hy
    have he : dist y x = (r / 2) * ‖F.symm y‖ := by
      simpa only [F.apply_symm_apply] using hdist (F.symm y)
    rw [he]
    nlinarith
  · exact ⟨0, by simp, by simp [hF]⟩
  · rintro z ⟨w, hw, rfl⟩
    change F (NormedSpace.aU7 (F.symm (F w))) = F w
    rw [F.symm_apply_apply,
      NormedSpace.fwH (mem_ball_zero_iff.mp hw).le]
variable {X : Type*} [Qa X]
theorem rdk (C : Qd X E)
    (hCt : C.target = univ) {x : X} (hx : x ∈ C.source)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ e : Qd X X, e.source = C.source ∧ e.target ⊆ U ∧
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ EqOn e id V := by
  have hCU : IsOpen (C '' (C.source ∩ U)) := C.isOpen_image_source_inter hU
  obtain ⟨f, hfs, hft, V, hV, hxV, hfix⟩ :=
    absK (C x) hCU ⟨x, ⟨hx, hxU⟩, rfl⟩
  let e := C.trans (f.trans C.symm)
  have hinner : (f.trans C.symm).source = univ := by
    rw [trans_source, symm_source, hCt, preimage_univ, inter_univ, hfs]
  have heS : e.source = C.source := by
    rw [trans_source, hinner, preimage_univ, inter_univ]
  refine ⟨e, heS, ?_, C.source ∩ C ⁻¹' V, C.isOpen_inter_preimage hV,
    ⟨hx, hxV⟩, ?_⟩
  · intro y hy
    have hfCx : f (C (e.symm y)) ∈ C '' (C.source ∩ U) :=
      hft (f.map_source (by rw [hfs]; trivial))
    obtain ⟨u, ⟨hus, huU⟩, hu⟩ := hfCx
    have heu : e (e.symm y) = u := by
      change C.symm (f (C (e.symm y))) = u
      rw [← hu, C.left_inv hus]
    have hyu : y = u := (e.right_inv hy).symm.trans heu
    exact hyu.symm ▸ huU
  · intro z hz
    change C.symm (f (C z)) = z
    calc
      C.symm (f (C z)) = C.symm (C z) := congrArg C.symm (hfix hz.2)
      _ = z := C.left_inv hz.1
end OpenPartialHomeomorph
end
section
open Set Topology
namespace Homeomorph
variable {X Y : Type*} [Qa X] [Qa Y]
theorem absU {U : Set X} {V : Set Y} (R : U ≃ₜ V)
    (hU : IsOpen U) (hV : IsOpen V) (hne : U.Nonempty) :
    ∃ e : Qd X Y, e.source = U ∧ e.target = V ∧
      ∀ x : U, e x = (R x : Y) := by
  obtain ⟨x, hx⟩ := hne
  let : Nonempty U := ⟨⟨x, hx⟩⟩
  let : Nonempty Y := ⟨(R ⟨x, hx⟩ : Y)⟩
  let f : U → Y := Subtype.val ∘ R
  have hf : IsOpenEmbedding f := hV.isOpenEmbedding_subtypeVal.comp R.isOpenEmbedding
  let a := hf.toOpenPartialHomeomorph f
  let e := a.lift_openEmbedding hU.isOpenEmbedding_subtypeVal
  refine ⟨e, ?_, ?_, ?_⟩
  · change Subtype.val '' a.source = U
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source, image_univ, Subtype.range_val]
  · change a.target = V
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    change range (Subtype.val ∘ R) = V
    rw [range_comp, R.surjective.range_eq, image_univ, Subtype.range_val]
  · intro z
    exact a.lift_openEmbedding_apply hU.isOpenEmbedding_subtypeVal
end Homeomorph
namespace Topology.IsQuotientMap
variable {X Y : Type*} [Qa X] [Qa Y]
theorem absV {q : X → Y} (hq : IsQuotientMap q)
    {T : Set Y} (hT : IsOpen T) (hne : T.Nonempty) (hinj : InjOn q (q ⁻¹' T)) :
    ∃ e : Qd X Y, e.source = q ⁻¹' T ∧ e.target = T ∧
      EqOn e q (q ⁻¹' T) := by
  obtain ⟨R, hR⟩ := hq.absp hT hinj
  have hpre : (q ⁻¹' T).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hx⟩ := hq.surjective y
    refine ⟨x, ?_⟩
    change q x ∈ T
    rw [hx]
    exact hy
  obtain ⟨e, hes, het, he⟩ := R.absU (hT.preimage hq.continuous) hT hpre
  refine ⟨e, hes, het, ?_⟩
  intro x hx
  exact (he ⟨x, hx⟩).trans (hR ⟨x, hx⟩)
end Topology.IsQuotientMap
end
section
open Set
namespace amA
variable {X P : Type*} [Qa X] [Qa P]
theorem rcW
    (e : Qd X (P × ℝ)) (S : Set X)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ q : Qd (S × ℝ) X,
      (x, (0 : ℝ)) ∈ q.source ∧ q.target ⊆ e.source ∧
      (∀ s, (s, (0 : ℝ)) ∈ q.source → q (s, 0) = (s : X)) ∧
      ∀ z ∈ q.source, (e (q z)).2 = z.2 := by
  obtain ⟨phi, eNq, _, oA⟩ := absv e S hpair x hx
  let q := (phi.prod (OpenPartialHomeomorph.refl ℝ)).trans e.symm
  have jU (s : S) (hs : s ∈ phi.source) :
      (phi s, (0 : ℝ)) = e (s : X) := by
    apply Prod.ext
    · exact oA s hs
    · have hsA : (s : X) ∈ e.source := by
        simpa only [eNq, mem_preimage] using hs
      exact ((hpair _ hsA).mp s.property).symm
  have eMW : x ∈ phi.source := by
    rw [eNq]
    exact hx
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨eMW, mem_univ _⟩, ?_⟩
    change (phi x, (0 : ℝ)) ∈ e.target
    rw [jU x eMW]
    exact e.map_source hx
  · intro y hy
    exact hy.1
  · intro s hs
    change e.symm (phi s, (0 : ℝ)) = (s : X)
    rw [jU s hs.1.1]
    apply e.left_inv
    simpa only [eNq, mem_preimage] using hs.1.1
  · intro z hz
    have hzE : (phi z.1, z.2) ∈ e.target := hz.2
    change (e (e.symm (phi z.1, z.2))).2 = z.2
    rw [e.right_inv hzE]
end amA
end
section
open Set
namespace amA
variable {X P Q R : Type*} [Qa X] [Qa P]
  [Qa Q] [Qa R]
theorem bwU.rdg
    {e f : Qd (P × ℝ) (Q × ℝ)} {p : P} {s : Qm}
    (h : bwU e p s) (hsource : e.source ⊆ f.source)
    (heq : EqOn e f e.source) : bwU f p s := by
  obtain ⟨hs, U, hU, hp, hUs, hsign⟩ := h
  refine ⟨hs, U, hU, hp, hUs.trans hsource, ?_⟩
  intro z hz
  rw [← heq (hUs hz)]
  exact hsign z hz
theorem rdh
    (e : Qd X (P × ℝ))
    (f : Qd X (Q × ℝ))
    (g : Qd X (R × ℝ)) :
    ((e.symm.trans f).trans (f.symm.trans g)).source ⊆ (e.symm.trans g).source ∧
      EqOn ((e.symm.trans f).trans (f.symm.trans g)) (e.symm.trans g)
        ((e.symm.trans f).trans (f.symm.trans g)).source := by
  constructor
  · intro z hz
    refine ⟨hz.1.1, ?_⟩
    have hfs : e.symm z ∈ f.source := hz.1.2
    have hfg := hz.2.2
    change f.symm (f (e.symm z)) ∈ g.source at hfg
    rw [f.left_inv hfs] at hfg
    exact hfg
  · intro z hz
    have hfs : e.symm z ∈ f.source := hz.1.2
    change g (f.symm (f (e.symm z))) = g (e.symm z)
    rw [f.left_inv hfs]
theorem absr
    (e : Qd X (P × ℝ))
    (f : Qd X (Q × ℝ))
    (g : Qd X (R × ℝ))
    (x : X) (hx : x ∈ e.source) (he0 : (e x).2 = 0)
    {s t u : Qm}
    (hef : bwU (e.symm.trans f) (e x).1 s)
    (hfg : bwU (f.symm.trans g) (f x).1 t)
    (heg : bwU (e.symm.trans g) (e x).1 u) : t * s = u := by
  have hbase : ((e x).1, (0 : ℝ)) = e x := by
    apply Prod.ext
    · rfl
    · exact he0.symm
  have hfg' : bwU (f.symm.trans g)
      ((e.symm.trans f) ((e x).1, 0)).1 t := by
    change bwU (f.symm.trans g) (f (e.symm ((e x).1, 0))).1 t
    rw [hbase, e.left_inv hx]
    exact hfg
  obtain ⟨hsource, heq⟩ := rdh e f g
  exact ((hef.trans hfg').rdg hsource heq).unique heg
end amA
end
section
open Set Metric
open scoped OnePoint
namespace cxa
theorem rdj {t : ℝ} (ht : -1 < t) (ht' : t < 1) :
    0 < cML t :=
  div_pos (by linarith) (sub_pos.mpr ht')
noncomputable def absJ : Ioo (-1 : ℝ) 1 ≃ₜ Ioi (0 : ℝ) where
  toFun t := ⟨cML t, rdj t.property.1 t.property.2⟩
  invFun r := ⟨((r : ℝ) - 1) / ((r : ℝ) + 1), by
    have hr : 0 < (r : ℝ) := r.property
    have hp : 0 < (r : ℝ) + 1 := by linarith
    exact ⟨(lt_div_iff₀ hp).mpr (by linarith),
      (div_lt_iff₀ hp).mpr (by linarith)⟩⟩
  left_inv t := by
    apply Subtype.ext
    change (cML t - 1) / (cML t + 1) = (t : ℝ)
    have hp : 0 < cML t + 1 := by
      have h := rdj t.property.1 t.property.2
      linarith
    apply (div_eq_iff hp.ne').mpr
    have hd : (1 : ℝ) - (t : ℝ) ≠ 0 := (sub_pos.mpr t.property.2).ne'
    dsimp only [cML]
    field_simp [hd]
    ring
  right_inv r := by
    apply Subtype.ext
    change cML (((r : ℝ) - 1) / ((r : ℝ) + 1)) = (r : ℝ)
    have hr : 0 < (r : ℝ) := r.property
    have hp : 0 < (r : ℝ) + 1 := by linarith
    have ht : ((r : ℝ) - 1) / ((r : ℝ) + 1) < 1 :=
      (div_lt_iff₀ hp).mpr (by linarith)
    apply (div_eq_iff (sub_pos.mpr ht).ne').mpr
    field_simp [hp.ne']
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.add continuous_subtype_val).div
      (continuous_const.sub continuous_subtype_val)
      (fun t => (sub_pos.mpr t.property.2).ne')
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).div
      (continuous_subtype_val.add continuous_const)
      (fun r => ne_of_gt (by
        have hr : 0 < (r : ℝ) := r.property
        linarith))
variable {E : Type*} [Qc E] [Qe ℝ E]
noncomputable def gWl :
    (sphere (0 : E) 1 × Ioo (-1 : ℝ) 1) ≃ₜ ↥(({0} : Set E)ᶜ) :=
  ((Homeomorph.refl (sphere (0 : E) 1)).prodCongr absJ).trans
    (homeomorphUnitSphereProd E).symm
theorem m0p (z : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1) :
    bux (z.1, ⟨(z.2 : ℝ), z.2.property.1.le, z.2.property.2.le⟩) =
      ((gWl z : E) : OnePoint E) := by
  rw [bux, if_neg (ne_of_lt z.2.property.2)]
  rfl
end cxa
end
section
open Set
namespace OpenPartialHomeomorph
variable {X Y : Type*} [Qa X] [Qa Y] [RegularSpace Y]
theorem abtm {q : X → Y} (hq : Qf q) (c : Y)
    {W : Set Y} (R : Qd X Y)
    (hRs : R.source = (q ⁻¹' {c})ᶜ) (hRt : R.target = W \ {c})
    (hRq : EqOn R q R.source) (k : Qd Y Y)
    (hks : k.source = univ) (hkW : k.target ⊆ W)
    {V : Set Y} (hV : IsOpen V) (hc : c ∈ V) (bML : EqOn k id V) :
    ∃ H : Qd X X, H.source = univ ∧
      EqOn H id (q ⁻¹' V) ∧ ∀ x, q (H x) = k (q x) := by
  have hkc : k c = c := bML hc
  have klV (y : Y) : y ∈ k.source := hks.symm ▸ mem_univ y
  have cIE {y : Y} (hy : y ≠ c) : k y ≠ c := by
    intro he
    exact hy (k.injOn (klV y) (klV c) (he.trans hkc.symm))
  have dg8 {x : X} (hx : x ∈ R.source) : R x ≠ c :=
    (hRt ▸ R.map_source hx).2
  have abtA {y : Y} (hy : y ∈ R.target) : q (R.symm y) = y :=
    (hRq (R.map_target hy)).symm.trans (R.right_inv hy)
  let e := R.trans (k.trans R.symm)
  have hes : e.source = (q ⁻¹' {c})ᶜ := by
    rw [← hRs]
    ext x
    change (x ∈ R.source ∧ R x ∈ k.source ∧ k (R x) ∈ R.target) ↔ x ∈ R.source
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx, klV _, hRt.symm ▸
        ⟨hkW (k.map_source (klV _)), cIE (dg8 hx)⟩⟩
  have hetA : e.target ⊆ (q ⁻¹' {c})ᶜ := by
    intro x hx
    have hxs : x ∈ R.source := hx.1.1
    simpa only [hRs] using hxs
  have a4o : EqOn e id ((q ⁻¹' V) \ (q ⁻¹' {c})) := by
    intro x hx
    have hxs : x ∈ R.source := hRs.symm ▸ hx.2
    have hxV : R x ∈ V := (hRq hxs).symm ▸ hx.1
    change R.symm (k (R x)) = x
    calc
      R.symm (k (R x)) = R.symm (R x) := congrArg R.symm (bML hxV)
      _ = x := R.left_inv hxs
  have heq (x : X) (hx : x ∈ e.source) : q (e x) = k (q x) := by
    have hxs : x ∈ R.source := hx.1
    have hxt : k (R x) ∈ R.target := hx.2.2
    change q (R.symm (k (R x))) = k (q x)
    rw [abtA hxt, hRq hxs]
  obtain ⟨C, hC, hAC, hCV⟩ := mZY hq c hV hc
  have klQ : EqOn e id (C \ (q ⁻¹' {c})) := by
    intro x hx
    exact a4o ⟨hCV hx.1, hx.2⟩
  have het : e.target = (e.target ∪ C) \ (q ⁻¹' {c}) := by
    ext x
    constructor
    · intro hx
      exact ⟨Or.inl hx, hetA hx⟩
    · rintro ⟨hx | hx, hxc⟩
      · exact hx
      · have hxs : x ∈ e.source := hes.symm ▸ hxc
        have hm := e.map_source hxs
        have he : e x = x := klQ ⟨hx, hxc⟩
        rwa [he] at hm
  obtain ⟨H, hHs, _, hHC, hHe⟩ := abq3 e hes het
    hC hAC subset_union_right klQ
  have l7 {x : X} (hx : x ∉ C) : x ∈ e.source := by
    rw [hes]
    exact fun h => hx (interior_subset (hAC h))
  refine ⟨H, hHs, ?_, ?_⟩
  · intro x hx
    by_cases hxC : x ∈ C
    · exact hHC hxC
    · have hxA : x ∈ (q ⁻¹' {c})ᶜ := by simpa only [hes] using l7 hxC
      exact (hHe hxC).trans (a4o ⟨hx, hxA⟩)
  · intro x
    by_cases hxC : x ∈ C
    · exact (congrArg q (hHC hxC)).trans (bML (hCV hxC)).symm
    · exact (congrArg q (hHe hxC)).trans (heq x (l7 hxC))
end OpenPartialHomeomorph
end
section
open Set Metric SignType
namespace amA
private theorem rcL {X : Type*} [Qa X]
    {T : Set X} (hT : IsPreconnected T) (g : X → ℝ)
    (hg : Qg g T) (hne : ∀ z ∈ T, g z ≠ 0)
    {x y : X} (hx : x ∈ T) (hy : y ∈ T) : sign (g x) = sign (g y) := by
  have hc : Qg (fun z => sign (g z)) T := fun z hz =>
    (continuousAt_sign_of_ne_zero (hne z hz)).comp_continuousWithinAt (hg z hz)
  exact (hT.image _ hc).subsingleton (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
variable {P Q : Type*} [Qc P] [Qe ℝ P] [Qa Q]
theorem mZU (e : Qd (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : P) (hp : (p, (0 : ℝ)) ∈ e.source) :
    ∃ s : Qm, bwU e p s := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_source (p, 0) hp
  let U := ball p r ×ˢ Ioo (-r) r
  let Up := ball p r ×ˢ Ioo (0 : ℝ) r
  let Um := ball p r ×ˢ Ioo (-r) (0 : ℝ)
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hpU : (p, (0 : ℝ)) ∈ U :=
    ⟨mem_ball_self hr, neg_lt_zero.mpr hr, hr⟩
  have hUs : U ⊆ e.source := by
    intro z hz
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
    exact hz
  have hUp : Up ⊆ U := by
    intro z hz
    exact ⟨hz.1, lt_trans (neg_lt_zero.mpr hr) hz.2.1, hz.2.2⟩
  have hUm : Um ⊆ U := by
    intro z hz
    exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hr⟩
  have iVO : IsPreconnected Up :=
    (convex_ball p r).isPreconnected.prod (convex_Ioo (0 : ℝ) r).isPreconnected
  have mZV : IsPreconnected Um :=
    (convex_ball p r).isPreconnected.prod (convex_Ioo (-r) (0 : ℝ)).isPreconnected
  have iVP : ∀ z ∈ Up, (e z).2 ≠ 0 := by
    intro z hz he
    exact (ne_of_gt hz.2.1) ((hpair z (hUs (hUp hz))).mp he)
  have mZW : ∀ z ∈ Um, (e z).2 ≠ 0 := by
    intro z hz he
    exact (ne_of_lt hz.2.2) ((hpair z (hUs (hUm hz))).mp he)
  have hr2 : 0 < r / 2 := by positivity
  have hpr : (p, r / 2) ∈ Up := by
    exact ⟨mem_ball_self hr, hr2, by linarith⟩
  have hmr : (p, -(r / 2)) ∈ Um := by
    exact ⟨mem_ball_self hr, by linarith, neg_lt_zero.mpr hr2⟩
  let sp := sign (e (p, r / 2)).2
  let sm := sign (e (p, -(r / 2))).2
  have hsp : sp ≠ 0 := sign_ne_zero.mpr (iVP _ hpr)
  have aeB : ∀ z ∈ Up, sign (e z).2 = sp := by
    intro z hz
    exact rcL iVO (fun z => (e z).2)
      (e.continuousOn.mono (hUp.trans hUs)).snd iVP hz hpr
  have aec : ∀ z ∈ Um, sign (e z).2 = sm := by
    intro z hz
    exact rcL mZV (fun z => (e z).2)
      (e.continuousOn.mono (hUm.trans hUs)).snd mZW hz hmr
  have hcases : ∀ z ∈ U,
      sign (e z).2 = 0 ∨ sign (e z).2 = sp ∨ sign (e z).2 = sm := by
    intro z hz
    rcases lt_trichotomy z.2 0 with hn | he | hpz
    · exact Or.inr (Or.inr (aec z ⟨hz.1, hz.2.1, hn⟩))
    · exact Or.inl (sign_eq_zero_iff.mpr ((hpair z (hUs hz)).mpr he))
    · exact Or.inr (Or.inl (aeB z ⟨hz.1, hpz, hz.2.2⟩))
  have hbase : ((e (p, (0 : ℝ))).1, (0 : ℝ)) = e (p, 0) := by
    apply Prod.ext
    · rfl
    · exact ((hpair (p, 0) hp).mpr rfl).symm
  have aJ1 : IsOpen
      ((fun a : ℝ => ((e (p, 0)).1, a)) ⁻¹' (e '' U)) :=
    (e.isOpen_image_of_subset_source hU hUs).preimage
      (continuous_const.prodMk continuous_id)
  have hzero : (0 : ℝ) ∈ (fun a : ℝ => ((e (p, 0)).1, a)) ⁻¹' (e '' U) := by
    change ((e (p, 0)).1, (0 : ℝ)) ∈ e '' U
    rw [hbase]
    exact mem_image_of_mem e hpU
  obtain ⟨d, hd, dWu⟩ := Metric.isOpen_iff.mp aJ1 0 hzero
  have hd2 : 0 < d / 2 := by positivity
  have himage (a : ℝ) (ha : |a| < d) : ((e (p, 0)).1, a) ∈ e '' U := by
    apply dWu
    simpa only [mem_ball, Real.dist_eq, sub_zero] using ha
  have hpos : (1 : Qm) = 0 ∨ 1 = sp ∨ 1 = sm := by
    obtain ⟨z, hz, he⟩ := himage (d / 2) (by rw [abs_of_pos hd2]; linarith)
    have h := hcases z hz
    rw [he, sign_pos hd2] at h
    exact h
  have hneg : (-1 : Qm) = 0 ∨ -1 = sp ∨ -1 = sm := by
    obtain ⟨z, hz, he⟩ := himage (-(d / 2)) (by
      rw [abs_neg, abs_of_pos hd2]
      linarith)
    have h := hcases z hz
    rw [he, sign_neg (neg_lt_zero.mpr hd2)] at h
    exact h
  have aCw : sm = -sp := by
    have cOt : ∀ a b : Qm,
        ((1 : Qm) = 0 ∨ 1 = a ∨ 1 = b) →
        ((-1 : Qm) = 0 ∨ -1 = a ∨ -1 = b) → b = -a := by
      decide
    exact cOt sp sm hpos hneg
  refine ⟨sp, hsp, U, hU, hpU, hUs, ?_⟩
  intro z hz
  rcases lt_trichotomy z.2 0 with hn | he | hpz
  · rw [aec z ⟨hz.1, hz.2.1, hn⟩, aCw, sign_neg hn, mul_neg, mul_one]
  · rw [(hpair z (hUs hz)).mpr he, sign_zero, he, sign_zero, mul_zero]
  · rw [aeB z ⟨hz.1, hpz, hz.2.2⟩, sign_pos hpz, mul_one]
noncomputable def e3I
    (e : Qd (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : {p : P // (p, (0 : ℝ)) ∈ e.source}) : Qm :=
  (mZU e hpair p.val p.property).choose
theorem gV6
    (e : Qd (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0)
    (p : {p : P // (p, (0 : ℝ)) ∈ e.source}) :
    bwU e p.val (e3I e hpair p) :=
  (mZU e hpair p.val p.property).choose_spec
theorem abqX
    (e : Qd (P × ℝ) (Q × ℝ))
    (hpair : ∀ z ∈ e.source, (e z).2 = 0 ↔ z.2 = 0) :
    IsLocallyConstant (e3I e hpair) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨W, hW, hp, hsign⟩ := (gV6 e hpair p).exists_open
  refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hp, ?_⟩
  intro q hq
  exact (gV6 e hpair q).unique (hsign q.val hq)
end amA
end
section
open Set Metric
namespace amA
variable {B : Type*} [MetricSpace B]
def aeM (b : B) : B × Ico (0 : ℝ) 1 := (b, ⟨0, by constructor <;> norm_num⟩)
theorem rcN {U : Set B} (hU : IsOpen U)
    {O : Set (B × Ico (0 : ℝ) 1)} (hO : IsOpen O)
    (hUO : ∀ b ∈ closure U, aeM b ∈ O) :
    ∃ height : C(B, ℝ), (∀ b, height b ∈ Icc (0 : ℝ) 1) ∧
      (∀ b, 0 < height b ↔ b ∈ U) ∧
      closure {z : B × Ico (0 : ℝ) 1 | (z.2 : ℝ) < height z.1} ⊆ O := by
  classical
  have hsupp : ∃ a : C(B, ℝ), (∀ b, a b ∈ Icc (0 : ℝ) 1) ∧
      ∀ b, 0 < a b ↔ b ∈ U := by
    by_cases hUc : Uᶜ.Nonempty
    · refine ⟨⟨fun b => min 1 (infDist b Uᶜ),
        continuous_const.min (continuous_infDist_pt Uᶜ)⟩, ?_, ?_⟩
      · intro b
        exact ⟨le_min zero_le_one infDist_nonneg, min_le_left _ _⟩
      · intro b
        change 0 < min 1 (infDist b Uᶜ) ↔ b ∈ U
        rw [lt_min_iff, and_iff_right zero_lt_one]
        simpa only [notMem_compl_iff] using
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc).symm
    · have mhJ : U = univ := eq_univ_of_forall fun b => by
        by_contra hb
        exact hUc ⟨b, hb⟩
      refine ⟨⟨fun _ => 1, continuous_const⟩, ?_, ?_⟩
      · intro b
        exact ⟨zero_le_one, le_rfl⟩
      · intro b
        simp only [ContinuousMap.coe_mk, mhJ, mem_univ, zero_lt_one]
  obtain ⟨a, ha, hapos⟩ := hsupp
  let F : Set (B × Ico (0 : ℝ) 1) := Oᶜ ∪ {z | (1 / 2 : ℝ) ≤ (z.2 : ℝ)}
  have ju : Qf (fun z : B × Ico (0 : ℝ) 1 => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hF : IsClosed F := hO.isClosed_compl.union (isClosed_le continuous_const ju)
  have hFne (b : B) : F.Nonempty := by
    refine ⟨(b, ⟨1 / 2, by constructor <;> norm_num⟩), Or.inr ?_⟩
    change (1 / 2 : ℝ) ≤ 1 / 2
    exact le_rfl
  let d : B → ℝ := fun b => infDist (aeM b) F
  have hd : Qf d := (continuous_infDist_pt F).comp
    (continuous_id.prodMk continuous_const)
  have akF (b : B) (hb : b ∈ closure U) : 0 < d b := by
    apply (hF.notMem_iff_infDist_pos (hFne b)).mp
    rintro (hbO | eQp)
    · exact hbO (hUO b hb)
    · change (1 / 2 : ℝ) ≤ 0 at eQp
      norm_num at eQp
  let height : C(B, ℝ) := ⟨fun b => min (a b) (d b) / 2, (a.continuous.min hd).div_const 2⟩
  have hlea (b : B) : height b ≤ a b / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hled (b : B) : height b ≤ d b / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hbounds (b : B) : height b ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (le_min (ha b).1 infDist_nonneg) (by norm_num)
    · have hb := (ha b).2
      have hb' := hlea b
      linarith
  have hpos (b : B) : 0 < height b ↔ b ∈ U := by
    constructor
    · intro hb
      apply (hapos b).mp
      have hb' := hlea b
      linarith
    · intro hb
      exact div_pos (lt_min ((hapos b).mpr hb) (akF b (subset_closure hb))) (by norm_num)
  refine ⟨height, hbounds, hpos, ?_⟩
  let A := {z : B × Ico (0 : ℝ) 1 | (z.2 : ℝ) < height z.1}
  have r8 : closure A ⊆ (Prod.fst : B × Ico (0 : ℝ) 1 → B) ⁻¹' closure U := by
    apply closure_minimal _ (isClosed_closure.preimage continuous_fst)
    intro z hz
    exact subset_closure ((hpos z.1).mp (z.2.property.1.trans_lt hz))
  have j4 : closure A ⊆ {z : B × Ico (0 : ℝ) 1 | (z.2 : ℝ) ≤ height z.1} :=
    closure_minimal (by
      intro z hz
      change (z.2 : ℝ) ≤ height z.1
      exact hz.le)
      (isClosed_le ju (height.continuous.comp continuous_fst))
  intro z hz
  have qFF := akF z.1 (r8 hz)
  have hlt : (z.2 : ℝ) < d z.1 := (j4 hz).trans_lt
    ((hled z.1).trans_lt (by linarith))
  have hdist : dist (aeM z.1) z = (z.2 : ℝ) := by
    rcases z with ⟨b, t⟩
    simp only [aeM, dist_prod_same_left, Subtype.dist_eq, Real.dist_eq,
      zero_sub, abs_neg, abs_of_nonneg t.property.1]
  have cQ : dist (aeM z.1) z < infDist (aeM z.1) F := by
    rw [hdist]
    exact hlt
  have hnF : z ∉ F := notMem_of_dist_lt_infDist cQ
  by_contra hzO
  exact hnF (Or.inl hzO)
end amA
end
section
open Set
namespace ContinuousMap
variable {X Y : Type*} [Qa X] [Qa Y] [RegularSpace Y]
theorem absO (q : C(X, Y)) (hq : Function.Surjective q)
    (a b : Y) (hab : a ≠ b)
    (abD : ∀ x y, q x = q y ↔ x = y ∨
      (q x = a ∧ q y = a) ∨ (q x = b ∧ q y = b))
    (R : Qd X Y)
    (hRs : R.source = (q ⁻¹' ({a, b} : Set Y))ᶜ) (hRt : R.target = ({a, b} : Set Y)ᶜ)
    (hRq : EqOn R q R.source) (h : Qd Y Y)
    (hhs : h.source = univ) (hb : b ∉ h.target)
    {V : Set Y} (hV : IsOpen V) (ha : a ∈ V) (hfix : EqOn h id V) :
    ∃ (g : C(X, X)) (c : X),
      q c = h b ∧ q c ≠ a ∧ q c ≠ b ∧
      EqOn g id (q ⁻¹' V) ∧
      (∀ x, q x ≠ a → g x = R.symm (h (q x))) ∧
      (∀ x, q (g x) = h (q x)) ∧
      (∀ x y, g x = g y ↔ x = y ∨ (q x = b ∧ q y = b)) ∧
      range g = q ⁻¹' h.target := by
  classical
  have b74 (y : Y) : y ∈ h.source := hhs.symm ▸ mem_univ y
  have hha : h a = a := hfix ha
  have klP {y : Y} (hy : y ≠ a) : h y ≠ a := by
    intro he
    exact hy (h.injOn (b74 y) (b74 a) (he.trans hha.symm))
  have hhb (y : Y) : h y ≠ b := fun he => hb (he ▸ h.map_source (b74 y))
  have hVb : b ∉ V := by
    intro hbV
    have hm := h.map_source (b74 b)
    have he : h b = b := hfix hbV
    rw [he] at hm
    exact hb hm
  have bAm (x : X) : x ∈ R.source ↔ q x ≠ a ∧ q x ≠ b := by
    rw [hRs]
    simp only [mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or]
  have l7 (y : Y) (hy : y ≠ a) : h y ∈ R.target := by
    rw [hRt]
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨klP hy, hhb y⟩
  have bZr {y : Y} (hy : y ∈ R.target) : q (R.symm y) = y :=
    (hRq (R.map_target hy)).symm.trans (R.right_inv hy)
  have jpn : Qf h := continuousOn_univ.mp (hhs ▸ h.continuousOn)
  let f : X → X := fun x => R.symm (h (q x))
  have hfcont : Qg f (q ⁻¹' {a})ᶜ :=
    R.symm.continuousOn.comp (jpn.comp q.continuous).continuousOn
      (fun x hx => l7 (q x) hx)
  have gWm (x : X) (hxV : q x ∈ V) (hxa : q x ≠ a) : f x = x := by
    have hxb : q x ≠ b := fun he => hVb (he ▸ hxV)
    have hxs : x ∈ R.source := (bAm x).mpr ⟨hxa, hxb⟩
    calc
      f x = R.symm (h (q x)) := rfl
      _ = R.symm (q x) := congrArg R.symm (hfix hxV)
      _ = R.symm (R x) := congrArg R.symm (hRq hxs).symm
      _ = x := R.left_inv hxs
  obtain ⟨C, hC, hAC, hCV⟩ :=
    OpenPartialHomeomorph.mZY q.continuous a hV ha
  have abY {x : X} (hx : x ∉ C) : q x ≠ a :=
    fun he => hx (interior_subset (hAC he))
  have hcl : closure Cᶜ ⊆ (q ⁻¹' {a})ᶜ := by
    rw [closure_compl]
    intro x hx hxa
    exact hx (hAC hxa)
  let rdn : X → X := C.piecewise id f
  have bK4 : Qf rdn := by
    apply continuous_piecewise _ continuous_id.continuousOn (hfcont.mono hcl)
    intro x hx
    exact (gWm x (hCV (hC.frontier_subset hx)) (fun he => hx.2 (hAC he))).symm
  let g : C(X, X) := ⟨rdn, bK4⟩
  have hgC {x : X} (hx : x ∈ C) : g x = x := by
    exact piecewise_eq_of_mem C id f hx
  have cpx {x : X} (hx : x ∉ C) : g x = f x :=
    piecewise_eq_of_notMem C id f hx
  have a5W : EqOn g id (q ⁻¹' V) := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact hgC hxC
    · exact (cpx hxC).trans (gWm x hx (abY hxC))
  have fwI (x : X) (hxa : q x ≠ a) : g x = R.symm (h (q x)) := by
    by_cases hxC : x ∈ C
    · exact (hgC hxC).trans (gWm x (hCV hxC) hxa).symm
    · exact cpx hxC
  have hqg (x : X) : q (g x) = h (q x) := by
    by_cases hxa : q x = a
    · have hxV : q x ∈ V := hxa.symm ▸ ha
      exact (congrArg q (a5W hxV)).trans (hfix hxV).symm
    · rw [fwI x hxa]
      exact bZr (l7 (q x) hxa)
  have e3M (x y : X) : g x = g y ↔ x = y ∨ (q x = b ∧ q y = b) := by
    constructor
    · intro he
      have evw : q x = q y := h.injOn (b74 _) (b74 _)
        ((hqg x).symm.trans ((congrArg q he).trans (hqg y)))
      rcases (abD x y).mp evw with hxy | hA | hB
      · exact Or.inl hxy
      · have hxV : q x ∈ V := hA.1.symm ▸ ha
        have hyV : q y ∈ V := hA.2.symm ▸ ha
        exact Or.inl ((a5W hxV).symm.trans (he.trans (a5W hyV)))
      · exact Or.inr hB
    · rintro (rfl | ⟨hxb, hyb⟩)
      · rfl
      · rw [fwI x (by simpa only [hxb] using hab.symm),
          fwI y (by simpa only [hyb] using hab.symm), hxb, hyb]
  have cDv : range g = q ⁻¹' h.target := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change q (g x) ∈ h.target
      rw [hqg]
      exact h.map_source (b74 _)
    · intro hy
      change q y ∈ h.target at hy
      by_cases hya : q y = a
      · have hyV : q y ∈ V := hya.symm ▸ ha
        exact ⟨y, a5W hyV⟩
      · obtain ⟨x, hx⟩ := hq (h.symm (q y))
        have hhx : h (q x) = q y := by rw [hx, h.right_inv hy]
        have hxa : q x ≠ a := by
          intro he
          rw [he, hha] at hhx
          exact hya hhx.symm
        have hyb : q y ≠ b := fun he => hb (he ▸ hy)
        have hys : y ∈ R.source := (bAm y).mpr ⟨hya, hyb⟩
        refine ⟨x, ?_⟩
        rw [fwI x hxa, hhx, ← hRq hys, R.left_inv hys]
  let c := R.symm (h b)
  have hqc : q c = h b := bZr (l7 b hab.symm)
  have gWh : q c ≠ a := by rw [hqc]; exact klP hab.symm
  have gWi : q c ≠ b := by rw [hqc]; exact hhb b
  exact ⟨g, c, hqc, gWh, gWi,
    a5W, fwI, hqg, e3M, cDv⟩
end ContinuousMap
end
section
open Set
namespace PoincareMT.aY.Smoothing
variable {n : ℕ} {theta : ℝ}
def a9H (w : Fin (n + 3) → ℝ) (i : Fin (n + 3)) : ℝ :=
  ∑ j ∈ Finset.Iio i, w j
@[simp] theorem koN (w : Fin (n + 3) → ℝ) : a9H w 0 = 0 := by
  change (∑ j ∈ Finset.Iio (⊥ : Fin (n + 3)), w j) = 0
  rw [Finset.Iio_bot, Finset.sum_empty]
theorem fxZ (w : Fin (n + 3) → ℝ) (i : Fin (n + 2)) :
    a9H w i.succ = a9H w i.castSucc + w i.castSucc := by
  have hset : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  simp only [a9H]
  rw [hset, Finset.sum_insert (by simp)]
  exact add_comm _ _
theorem m7C {w : Fin (n + 3) → ℝ} (hw : w ∈ a0f n theta) :
    StrictMono (a9H w) := by
  intro i j hij
  apply Finset.sum_lt_sum_of_subset
    (fun k hk => Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hk).trans hij))
    (Finset.mem_Iio.mpr hij) (by simp) (hw.1 i).1
  intro k _ _
  exact (hw.1 k).1.le
theorem gcE {w : Fin (n + 3) → ℝ} (hw : w ∈ a0f n theta)
    (i : Fin (n + 3)) : a9H w i ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  refine ⟨Finset.sum_nonneg (fun j _ => (hw.1 j).1.le), ?_⟩
  calc
    a9H w i < ∑ j, w j :=
      Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ i)
        (by simp) (hw.1 i).1 (fun j _ _ => (hw.1 j).1.le)
    _ = 2 * Real.pi := hw.2.1
theorem abTR {w : Fin (n + 3) → ℝ} (hw : w ∈ a0f n theta) :
    a9H w 1 = theta := by
  have h := fxZ w (0 : Fin (n + 2))
  simpa [hw.2.2] using h
theorem abTE (i : Fin (n + 3)) :
    Qf (fun w : Fin (n + 3) → ℝ => a9H w i) :=
  continuous_finsetSum _ fun j _ => continuous_apply j
noncomputable def dZ8 (w : a0f n theta) (i : Fin (n + 3)) :
    Qb (2 * Real.pi) := (a9H w i : Qb (2 * Real.pi))
theorem abTC (w : a0f n theta) :
    Function.Injective (dZ8 w) := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  intro i j hij
  apply (m7C w.property).injective
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    (by simpa using gcE w.property i)
    (by simpa using gcE w.property j)).mp hij
end PoincareMT.aY.Smoothing
end
section
open scoped Manifold ContDiff
namespace PoincareMT.aY
variable {ι M : Type*} [Qa M]
theorem abTS
    (c : ι → Qd M (Ql ℝ (Fin 3)))
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source)
    (lV : ∀ i j, ContDiffOn ℝ ∞ ((c i).symm.trans (c j))
      ((c i).symm.trans (c j)).source) :
    ∃ a : ChartedSpace (Ql ℝ (Fin 3)) M,
      letI := a; IsManifold (𝓡 3) ∞ M :=
  ⟨ChartedSpace.cwj c hcover,
    ChartedSpace.abTT c hcover ∞ lV⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
variable {X Y : Type*} [Qa X] [Qa Y]
  {s u : Set X} {t v : Set Y}
private theorem abIX
    (hs : IsClosed ((Subtype.val : (s ∪ u : Set X) → X) ⁻¹' s))
    (hu : IsClosed ((Subtype.val : (s ∪ u : Set X) → X) ⁻¹' u))
    (ht : IsClosed ((Subtype.val : (t ∪ v : Set Y) → Y) ⁻¹' t))
    (hv : IsClosed ((Subtype.val : (t ∪ v : Set Y) → Y) ⁻¹' v))
    (e : s ≃ₜ t) (f : u ≃ₜ v)
    (adq : ∀ x : s, (x : X) ∈ u ↔ (e x : Y) ∈ v)
    (hagree : ∀ (x : X) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x, hxs⟩ : Y) = (f ⟨x, hxu⟩ : Y)) :
    ∃ H : (s ∪ u : Set X) ≃ₜ (t ∪ v : Set Y),
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : Y) = e x) ∧
      (∀ x : u, (H ⟨x, Or.inr x.property⟩ : Y) = f x) := by
  classical
  let F : (s ∪ u : Set X) → (t ∪ v : Set Y) := fun x =>
    if hx : (x : X) ∈ s then ⟨e ⟨x, hx⟩, Or.inl (e ⟨x, hx⟩).property⟩
    else ⟨f ⟨x, x.property.resolve_left hx⟩,
      Or.inr (f ⟨x, x.property.resolve_left hx⟩).property⟩
  have hFs (x : s) : F ⟨x, Or.inl x.property⟩ =
      ⟨e x, Or.inl (e x).property⟩ := by
    simp only [F, dif_pos x.property]
  have hFu (x : u) : F ⟨x, Or.inr x.property⟩ =
      ⟨f x, Or.inr (f x).property⟩ := by
    by_cases hx : (x : X) ∈ s
    · apply Subtype.ext
      simpa only [F, dif_pos hx] using hagree x hx x.property
    · simp only [F, dif_neg hx]
  let S : Set (s ∪ u : Set X) := Subtype.val ⁻¹' s
  let U : Set (s ∪ u : Set X) := Subtype.val ⁻¹' u
  have hcS : Qg F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qf (fun x : S =>
        (⟨e ⟨x.val.val, x.property⟩, Or.inl (e ⟨x.val.val, x.property⟩).property⟩ :
          (t ∪ v : Set Y))) := by fun_prop
    convert hc using 1
    funext x
    exact hFs ⟨x.val.val, x.property⟩
  have hcU : Qg F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qf (fun x : U =>
        (⟨f ⟨x.val.val, x.property⟩, Or.inr (f ⟨x.val.val, x.property⟩).property⟩ :
          (t ∪ v : Set Y))) := by fun_prop
    convert hc using 1
    funext x
    exact hFu ⟨x.val.val, x.property⟩
  have hcover : S ∪ U = univ := eq_univ_of_forall fun x => x.property
  have hc : Qf F := by
    have h := hcS.union_of_isClosed hcU hs hu
    rw [hcover] at h
    exact continuousOn_univ.mp h
  have mD (x : s) (y : u) (hxy : (e x : Y) = f y) : (x : X) = y := by
    have hxu : (x : X) ∈ u := (adq x).mpr (hxy.symm ▸ (f y).property)
    have heq : f ⟨x, hxu⟩ = f y := Subtype.ext ((hagree x x.property hxu).symm.trans hxy)
    exact congrArg Subtype.val (f.injective heq)
  have hinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · have heq := congrArg Subtype.val hxy
      rw [hFs ⟨x, hx⟩, hFs ⟨y, hy⟩] at heq
      exact congrArg (fun z : s => (z : X)) (e.injective (Subtype.ext heq))
    · have heq := congrArg Subtype.val hxy
      rw [hFs ⟨x, hx⟩, hFu ⟨y, hy⟩] at heq
      exact mD ⟨x, hx⟩ ⟨y, hy⟩ heq
    · have heq := congrArg Subtype.val hxy
      rw [hFu ⟨x, hx⟩, hFs ⟨y, hy⟩] at heq
      exact (mD ⟨y, hy⟩ ⟨x, hx⟩ heq.symm).symm
    · have heq := congrArg Subtype.val hxy
      rw [hFu ⟨x, hx⟩, hFu ⟨y, hy⟩] at heq
      exact congrArg (fun z : u => (z : X)) (f.injective (Subtype.ext heq))
  have hsurj : Function.Surjective F := by
    intro y
    rcases y.property with hy | hy
    · let x := e.symm ⟨y, hy⟩
      refine ⟨⟨x, Or.inl x.property⟩, ?_⟩
      rw [hFs]
      apply Subtype.ext
      exact congrArg (fun z : t => (z : Y)) (e.apply_symm_apply ⟨y, hy⟩)
    · let x := f.symm ⟨y, hy⟩
      refine ⟨⟨x, Or.inr x.property⟩, ?_⟩
      rw [hFu]
      apply Subtype.ext
      exact congrArg (fun z : v => (z : Y)) (f.apply_symm_apply ⟨y, hy⟩)
  let E := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have hEt (y : t) : E.symm ⟨y, Or.inl y.property⟩ =
      ⟨e.symm y, Or.inl (e.symm y).property⟩ := by
    apply E.injective
    rw [E.apply_symm_apply]
    change (⟨y, Or.inl y.property⟩ : (t ∪ v : Set Y)) =
      F ⟨e.symm y, Or.inl (e.symm y).property⟩
    rw [hFs, e.apply_symm_apply]
  have hEv (y : v) : E.symm ⟨y, Or.inr y.property⟩ =
      ⟨f.symm y, Or.inr (f.symm y).property⟩ := by
    apply E.injective
    rw [E.apply_symm_apply]
    change (⟨y, Or.inr y.property⟩ : (t ∪ v : Set Y)) =
      F ⟨f.symm y, Or.inr (f.symm y).property⟩
    rw [hFu, f.apply_symm_apply]
  let T : Set (t ∪ v : Set Y) := Subtype.val ⁻¹' t
  let V : Set (t ∪ v : Set Y) := Subtype.val ⁻¹' v
  have hiT : Qg E.symm T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hi : Qf (fun y : T =>
        (⟨e.symm ⟨y.val.val, y.property⟩,
          Or.inl (e.symm ⟨y.val.val, y.property⟩).property⟩ : (s ∪ u : Set X))) := by
      fun_prop
    convert hi using 1
    funext y
    exact hEt ⟨y.val.val, y.property⟩
  have hiV : Qg E.symm V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hi : Qf (fun y : V =>
        (⟨f.symm ⟨y.val.val, y.property⟩,
          Or.inr (f.symm ⟨y.val.val, y.property⟩).property⟩ : (s ∪ u : Set X))) := by
      fun_prop
    convert hi using 1
    funext y
    exact hEv ⟨y.val.val, y.property⟩
  have htarget : T ∪ V = univ := eq_univ_of_forall fun y => y.property
  have hi : Qf E.symm := by
    have h := hiT.union_of_isClosed hiV ht hv
    rw [htarget] at h
    exact continuousOn_univ.mp h
  let H : (s ∪ u : Set X) ≃ₜ (t ∪ v : Set Y) :=
    { toEquiv := E, continuous_toFun := hc, continuous_invFun := hi }
  exact ⟨H, fun x => congrArg Subtype.val (hFs x),
    fun x => congrArg Subtype.val (hFu x)⟩
theorem abIY
    (hsource : IsOpen (s ∪ u)) (htarget : IsOpen (t ∪ v))
    (hne : (s ∪ u).Nonempty)
    (hs : IsClosed ((Subtype.val : (s ∪ u : Set X) → X) ⁻¹' s))
    (hu : IsClosed ((Subtype.val : (s ∪ u : Set X) → X) ⁻¹' u))
    (ht : IsClosed ((Subtype.val : (t ∪ v : Set Y) → Y) ⁻¹' t))
    (hv : IsClosed ((Subtype.val : (t ∪ v : Set Y) → Y) ⁻¹' v))
    (e : s ≃ₜ t) (f : u ≃ₜ v)
    (adq : ∀ x : s, (x : X) ∈ u ↔ (e x : Y) ∈ v)
    (hagree : ∀ (x : X) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x, hxs⟩ : Y) = (f ⟨x, hxu⟩ : Y)) :
    ∃ H : Qd X Y,
      H.source = s ∪ u ∧ H.target = t ∪ v ∧
      (∀ x : s, H x = (e x : Y)) ∧ (∀ x : u, H x = (f x : Y)) := by
  obtain ⟨E, hEs, hEu⟩ := abIX hs hu ht hv e f adq hagree
  let : Nonempty (s ∪ u : Set X) := hne.to_subtype
  let : Nonempty (t ∪ v : Set Y) := ⟨E (Classical.choice hne.to_subtype)⟩
  let a := hsource.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : (s ∪ u : Set X) → X)
  let b := htarget.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : (t ∪ v : Set Y) → Y)
  let H := (a.symm.transHomeomorph E).trans b
  have has : a.source = univ := rfl
  have hbs : b.source = univ := rfl
  have hat : a.target = s ∪ u := by
    simp [a]
    rfl
  have hbt : b.target = t ∪ v := by
    simp [b]
    rfl
  have hval (x : (s ∪ u : Set X)) : H x = (E x : Y) := by
    change (E (a.symm (a x)) : Y) = (E x : Y)
    rw [a.left_inv (has.symm ▸ mem_univ x)]
  refine ⟨H, ?_, ?_, fun x => (hval ⟨x, Or.inl x.property⟩).trans (hEs x),
    fun x => (hval ⟨x, Or.inr x.property⟩).trans (hEu x)⟩
  · ext x
    change (x ∈ a.target ∧ E (a.symm x) ∈ b.source) ↔ x ∈ s ∪ u
    simp only [hat, hbs, mem_univ, and_true]
  · ext y
    change (y ∈ b.target ∧ E.symm (b.symm y) ∈ a.source) ↔ y ∈ t ∪ v
    simp only [hbt, has, mem_univ, and_true]
end PoincareMT.aY
end
section
open Set
open scoped NNReal
namespace PoincareMT.aY
variable {ι : Type*} [Fintype ι]
private noncomputable def gXr (x : ι → ℝ) : ℝ := max 0 (2 - ‖x‖)
private noncomputable def dZ5 (x : ι → ℝ) : ι → ℝ :=
  fun i => max (-gXr x) (min (x i) (gXr x))
private theorem abND : Qn 1 (dZ5 (ι := ι)) := by
  have hm : Qn 1 (gXr (ι := ι)) := by
    have h : Qn 1 (fun x : ι → ℝ => 2 - ‖x‖) := by
      simpa using (LipschitzWith.const (2 : ℝ)).sub
        (lipschitzWith_one_norm : Qn 1 (norm : (ι → ℝ) → ℝ))
    exact h.const_max 0
  have hc (i : ι) : Qn 1 (fun x : ι → ℝ => x i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, Pi.sub_apply] using
      norm_le_pi_norm (x - y) i
  have hi (i : ι) : Qn 1 (fun x : ι → ℝ => dZ5 x i) := by
    simpa only [dZ5, Pi.neg_apply, max_self] using hm.neg.max ((hc i).min hm)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr
  intro i
  simpa only [Pi.sub_apply, NNReal.coe_one, one_mul] using (hi i).norm_sub_le x y
private theorem abNE (x : ι → ℝ) (hx : ‖x‖ ≤ 1) : dZ5 x = x := by
  have aby : ‖x‖ ≤ gXr x := by
    exact (show ‖x‖ ≤ 2 - ‖x‖ by linarith).trans (le_max_right _ _)
  funext i
  have hi : |x i| ≤ gXr x :=
    (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i).trans aby
  rw [dZ5, min_eq_left (le_trans (le_abs_self _) hi),
    max_eq_right (le_trans (neg_le_neg hi) (neg_abs_le _))]
private theorem abNF (x : ι → ℝ) (hx : 2 ≤ ‖x‖) : dZ5 x = 0 := by
  have hm : gXr x = 0 := max_eq_left (sub_nonpos.mpr hx)
  funext i
  simp only [dZ5, hm, neg_zero, Pi.zero_apply]
  exact max_eq_left (min_le_right _ _)
private theorem abNG :
    ∃ H : (ι → ℝ) ≃ₜ (ι → ℝ),
      (∀ x, ‖x‖ ≤ 1 → H x = (1 / 2 : ℝ) • x) ∧
      ∀ x, 2 ≤ ‖x‖ → H x = x := by
  let u : (ι → ℝ) → (ι → ℝ) := fun x => (-1 / 2 : ℝ) • dZ5 x
  have hu : Qn (1 / 2) u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(-1 / 2 : ℝ) • dZ5 x - (-1 / 2 : ℝ) • dZ5 y‖ ≤
      ((1 / 2 : ℝ≥0) : ℝ) * ‖x - y‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    norm_num
    have aKo := (abND (ι := ι)).norm_sub_le x y
    simpa only [Pi.sub_apply, NNReal.coe_one, one_mul] using aKo
  obtain ⟨H, hH⟩ := hu.iY9 (by norm_num)
  refine ⟨H, ?_, ?_⟩
  · intro x hx
    rw [hH]
    change x + (-1 / 2 : ℝ) • dZ5 x = (1 / 2 : ℝ) • x
    rw [abNE x hx]
    calc
      x + (-1 / 2 : ℝ) • x = (1 + (-1 / 2) : ℝ) • x := by rw [add_smul, one_smul]
      _ = (1 / 2 : ℝ) • x := by norm_num
  · intro x hx
    rw [hH]
    change x + (-1 / 2 : ℝ) • dZ5 x = x
    rw [abNF x hx, smul_zero, add_zero]
theorem abKG (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ (r : ℝ) (H : (ι → ℝ) ≃ₜ (ι → ℝ)),
      0 < r ∧ r ≤ 1 ∧ r < epsilon ∧
      (∀ x, ‖x‖ ≤ 1 → H x = r • x) ∧
      ∀ x, 2 ≤ ‖x‖ → H x = x := by
  obtain ⟨H, bk8, cAH⟩ := abNG (ι := ι)
  let S : ℕ → ((ι → ℝ) ≃ₜ (ι → ℝ)) :=
    Nat.rec (Homeomorph.refl _) (fun _ e => e.trans H)
  have hS (n : ℕ) :
      (∀ x, ‖x‖ ≤ 1 → S n x = (1 / 2 : ℝ) ^ n • x) ∧
      ∀ x, 2 ≤ ‖x‖ → S n x = x := by
    induction n with
    | zero => exact ⟨fun _ _ => by simp [S], fun _ _ => rfl⟩
    | succ n ih =>
      constructor
      · intro x hx
        change H (S n x) = (1 / 2 : ℝ) ^ (n + 1) • x
        rw [ih.1 x hx, bk8]
        · rw [smul_smul, pow_succ']
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) _)]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n,
            pow_le_one₀ (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1),
            norm_nonneg x]
      · intro x hx
        change H (S n x) = x
        rw [ih.2 x hx, cAH x hx]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hepsilon (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨(1 / 2 : ℝ) ^ n, S n, pow_pos (by norm_num) _,
    pow_le_one₀ (by norm_num) (by norm_num), hn, (hS n).1, (hS n).2⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
universe u v w
namespace PoincareMT.M38
variable {I : Type u} {P : I → Type v} {O : Type w}
  [∀ i, Qa (P i)] [Qa O]
noncomputable def bJY (e : ∀ i, Qd (P i) O)
    (i j : I) : Qd (P i) (P j) := by
  classical
  exact if h : i = j then h ▸ OpenPartialHomeomorph.refl (P i)
    else (e i).trans (e j).symm
@[simp] theorem iKU (e : ∀ i, OpenPartialHomeomorph (P i) O)
    (i : I) : bJY e i i = OpenPartialHomeomorph.refl (P i) := by
  simp [bJY]
theorem c4h (e : ∀ i, Qd (P i) O)
    {i j : I} (hij : i ≠ j) (x : P i) (y : P j) :
    (x ∈ (bJY e i j).source ∧ bJY e i j x = y) ↔
      x ∈ (e i).source ∧ y ∈ (e j).source ∧ e i x = e j y := by
  simp only [bJY, dif_neg hij, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_source]
  constructor
  · rintro ⟨⟨hx, hxy⟩, rfl⟩
    exact ⟨hx, (e j).map_target hxy, ((e j).right_inv hxy).symm⟩
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · change e i x ∈ (e j).target
      rw [hxy]
      exact (e j).map_source hy
    rw [hxy, (e j).left_inv hy]
noncomputable def dXb (e : ∀ i, Qd (P i) O) :
    Poincare.Gluing.avO P where
  transition := bJY e
  self := fun i => by simp [bJY]
  inverse := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [bJY]
    · simp [bJY, hij, Ne.symm hij,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  ir0 := by
    intro i j k x hx hy
    by_cases hij : i = j
    · subst j
      simpa only [iKU,
        OpenPartialHomeomorph.refl_apply, id_eq] using hy
    by_cases hjk : j = k
    · subst k
      exact hx
    by_cases hik : i = k
    · subst k
      simp [bJY]
    have hxy := (c4h e hij x (bJY e i j x)).mp
      ⟨hx, rfl⟩
    have hyz := (c4h e hjk (bJY e i j x)
      (bJY e j k (bJY e i j x))).mp ⟨hy, rfl⟩
    exact ((c4h e hik x _).mpr
      ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩).1
  comp_apply := by
    intro i j k x hx hy
    by_cases hij : i = j
    · subst j
      simp [bJY]
    by_cases hjk : j = k
    · subst k
      simp [bJY]
    have hxy := (c4h e hij x (bJY e i j x)).mp
      ⟨hx, rfl⟩
    have hyz := (c4h e hjk (bJY e i j x)
      (bJY e j k (bJY e i j x))).mp ⟨hy, rfl⟩
    by_cases hik : i = k
    · subst k
      simpa only [iKU,
        OpenPartialHomeomorph.refl_apply, id_eq] using
        (e i).injOn hyz.2.1 hxy.1 (hxy.2.2.trans hyz.2.2).symm
    · exact ((c4h e hik x _).mpr
        ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩).2.symm
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
variable {n : ℕ} {M N : Type*} [Qa M] [Qa N]
  [ChartedSpace (Ql ℝ (Fin n)) M]
  [ChartedSpace (Ql ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
theorem z9y {f : M → N} {g : N → M} {U : Set M}
    (hU : IsOpen U) (hf : Qr (𝓡 n) (𝓡 n) ∞ f U)
    (hg : Qr (𝓡 n) (𝓡 n) ∞ g (f '' U))
    (hinv : Set.LeftInvOn g f U) {x : M} (hx : x ∈ U) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) := by
  have hfx := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcomp : (mfderivWithin (𝓡 n) (𝓡 n) g (f '' U) (f x)).comp
      (mfderiv (𝓡 n) (𝓡 n) f x) = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x) := by
    rw [← mfderivWithin_eq_mfderiv (hU.uniqueMDiffOn x hx) hfx]
    rw [← mfderivWithin_comp x
      ((hg (f x) (Set.mem_image_of_mem f hx)).mdifferentiableWithinAt (by simp))
      (hfx.mdifferentiableWithinAt) (fun y hy => Set.mem_image_of_mem f hy)
      (hU.uniqueMDiffOn x hx)]
    exact (mfderivWithin_congr (f₁ := g ∘ f) (f := id)
      (fun y hy => hinv hy) (hinv hx)).trans (mfderivWithin_id (hU.uniqueMDiffOn x hx))
  have hleft : Function.LeftInverse
      (mfderivWithin (𝓡 n) (𝓡 n) g (f '' U) (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) := by
    intro v
    exact congrArg (fun L => L v) hcomp
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 n) x) =
      Module.finrank ℝ (TangentSpace (𝓡 n) (f x)) := by
    unfold TangentSpace
    rfl
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  exact ⟨hleft.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hleft.injective⟩
theorem iKK {f : M → N} {g : N → M} {U V : Set M}
    (hU : IsOpen U) (hf : Qr (𝓡 n) (𝓡 n) ∞ f U)
    (hg : Qr (𝓡 n) (𝓡 n) ∞ g (f '' U))
    (hinv : Set.LeftInvOn g f U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsOpen (f '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [← Poincare.bVy
    (hf.contMDiffAt (hU.mem_nhds (hVU hx)))
    (z9y hU hf hg hinv (hVU hx))]
  exact image_mem_map (hV.mem_nhds hx)
theorem dW2 {f : M → N} {g : N → M} {U : Set M}
    (hU : IsOpen U) (hf : Qr (𝓡 n) (𝓡 n) ∞ f U)
    (hg : Qr (𝓡 n) (𝓡 n) ∞ g (f '' U))
    (hinv : Set.LeftInvOn g f U) :
    Topology.IsOpenEmbedding (fun x : U => f x.val) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hf.continuousOn.domRestrict
  · intro x y hxy
    exact Subtype.ext (hinv.injOn x.property y.property hxy)
  · intro V hV
    change IsOpen ((fun x : U => f x.val) '' V)
    have hval := hU.isOpenEmbedding_subtypeVal.isOpenMap V hV
    have hsub : Subtype.val '' V ⊆ U := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    simpa only [Set.image_image] using
      iKK hU hf hg hinv hval hsub
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Topology ContinuousMap
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [ChartedSpace (Ql ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
structure gwZ where
  orientation : Nonempty (eKF M)
  zYf : Topology.CWComplex (Set.univ : Set M)
  basepoint : M
  zYg : Subsingleton (Qo M basepoint)
  ff4 : Subsingleton (HomotopyGroup.Pi 2 M basepoint)
  dng :
    Nonempty (HomotopyGroup.Pi 3 M basepoint ≃* Multiplicative ℤ)
  icN : Nonempty (M ≃ₕ aBi)
end PoincareMT
end
section
open scoped BigOperators
universe u
namespace Poincare.Topology
variable {E : Type u} [Qc E] [Qe Real E]
noncomputable local instance (K : Geometry.SimplicialComplex Real E) :
    Qk (K.vertices → Real) := fun _ _ => Classical.propDecidable _
theorem qBz
    (K : Geometry.SimplicialComplex Real E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (w w' : E → Real)
    (hw : ∀ v ∈ s, 0 ≤ w v) (hw' : ∀ v ∈ t, 0 ≤ w' v)
    (bDH : ∑ v ∈ s, w v = 1) (iJQ : ∑ v ∈ t, w' v = 1)
    (ara : ∀ v, v ∉ s → w v = 0) (mxQ : ∀ v, v ∉ t → w' v = 0)
    (heq : (∑ v ∈ s, w v • v) = ∑ v ∈ t, w' v • v) : w = w' := by
  classical
  let x := ∑ v ∈ s, w v • v
  have hxs : x ∈ convexHull Real (s : Set E) :=
    Finset.mem_convexHull'.mpr ⟨w, hw, bDH, rfl⟩
  have hxt : x ∈ convexHull Real (t : Set E) :=
    Finset.mem_convexHull'.mpr ⟨w', hw', iJQ, heq.symm⟩
  have hxi : x ∈ convexHull Real ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  obtain ⟨u, _, mxR, hux⟩ := Finset.mem_convexHull'.mp hxi
  let z : E → Real := fun v => if v ∈ s ∩ t then u v else 0
  have frM (a : Finset E) (ha : s ∩ t ⊆ a) : ∑ v ∈ a, z v = 1 := by
    calc
      ∑ v ∈ a, z v = ∑ v ∈ s ∩ t, z v := by
        apply (Finset.sum_subset ha _).symm
        intro v _ hv
        simp only [z, if_neg hv]
      _ = ∑ v ∈ s ∩ t, u v := Finset.sum_congr rfl
        (fun v hv => by simp only [z, if_pos hv])
      _ = 1 := mxR
  have aB0 (a : Finset E) (ha : s ∩ t ⊆ a) : (∑ v ∈ a, z v • v) = x := by
    calc
      ∑ v ∈ a, z v • v = ∑ v ∈ s ∩ t, z v • v := by
        apply (Finset.sum_subset ha _).symm
        intro v _ hv
        simp only [z, if_neg hv, zero_smul]
      _ = ∑ v ∈ s ∩ t, u v • v := Finset.sum_congr rfl
        (fun v hv => by simp only [z, if_pos hv])
      _ = x := hux
  have hsz : ∀ v ∈ s, w v = z v :=
    (K.indep hs).eq_of_sum_eq_sum_subtype
      (bDH.trans (frM s Finset.inter_subset_left).symm)
      (aB0 s Finset.inter_subset_left).symm
  have htz : ∀ v ∈ t, w' v = z v :=
    (K.indep ht).eq_of_sum_eq_sum_subtype
      (iJQ.trans (frM t Finset.inter_subset_right).symm)
      (heq.symm.trans (aB0 t Finset.inter_subset_right).symm)
  funext v
  have cv8 (a : Finset E) (ha : s ∩ t ⊆ a) (hv : v ∉ a) : z v = 0 := by
    simp only [z, if_neg (fun h => hv (ha h))]
  have hvw : w v = z v := by
    by_cases hv : v ∈ s
    · exact hsz v hv
    · exact (ara v hv).trans (cv8 s Finset.inter_subset_left hv).symm
  have hvw' : w' v = z v := by
    by_cases hv : v ∈ t
    · exact htz v hv
    · exact (mxQ v hv).trans (cv8 t Finset.inter_subset_right hv).symm
  exact hvw.trans hvw'.symm
end Poincare.Topology
end
section
open scoped BigOperators
universe u v
namespace Poincare.Topology
theorem j82
    {I : Type u} [PartialOrder I]
    {V : Type v} (support : I → Finset V)
    (hsupport : ∀ i, (support i).Nonempty)
    (hstrict : ∀ {i j : I}, i < j → support i ⊂ support j)
    (t : Finset I) (ht : t.Nonempty)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) :
    ∃ i ∈ t, ∃ v ∈ support i,
      ∀ j ∈ t, j ≠ i → v ∉ support j := by
  classical
  obtain ⟨i, hi⟩ := Finset.exists_maximal ht
  have hi_mem : i ∈ t := hi.1
  by_cases hempty : t.erase i = ∅
  · obtain ⟨v, hv⟩ := hsupport i
    refine ⟨i, hi_mem, v, hv, ?_⟩
    intro j hj hji
    have z0Q : j ∉ t.erase i := by simp [hempty]
    exact (z0Q (Finset.mem_erase.mpr ⟨hji, hj⟩)).elim
  · have z0R : (t.erase i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨j, hj⟩ := Finset.exists_maximal z0R
    have hj_mem : j ∈ t := Finset.mem_of_mem_erase hj.1
    have z0S : j ≤ i ∨ i ≤ j := hchain j hj_mem i hi_mem
    have hji : j < i := by
      rcases z0S with hle | hle
      · exact lt_of_le_of_ne hle (fun heq => (Finset.mem_erase.mp hj.1).1 heq)
      · have heq : i = j := hi.eq_of_le hj_mem hle
        exact ((Finset.mem_erase.mp hj.1).1 heq.symm).elim
    obtain ⟨hsub, eZp⟩ := hstrict hji
    have hnot : ¬ support i ⊆ support j := by
      intro h
      exact eZp h
    obtain ⟨v, hvi, hvj⟩ := Finset.not_subset.mp hnot
    refine ⟨i, hi_mem, v, hvi, ?_⟩
    intro k hk hki
    have z0T : k ≤ i := by
      rcases hchain k hk i hi_mem with hle | hle
      · exact hle
      · exact (hi.eq_of_le hk hle).symm.le
    have afwa : k < i := lt_of_le_of_ne z0T hki
    have z0U : k ≤ j ∨ j ≤ k := hchain k hk j hj_mem
    rcases z0U with hkj | hkj
    · intro hvk
      by_cases hkj' : k = j
      · exact hvj (hkj' ▸ hvk)
      · have hlt : k < j := lt_of_le_of_ne hkj hkj'
        obtain ⟨z0V, _⟩ := hstrict hlt
        exact hvj (z0V hvk)
    · have heq : j = k := hj.eq_of_le (Finset.mem_erase.mpr ⟨hki, hk⟩) hkj
      simpa [heq] using hvj
end Poincare.Topology
end
