/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Maps.Proper.Basic
import PoincareCore.Part047
import PoincareCore.Part046
import PoincareCore.Part048
import PoincareCore.Part049
local notation:max "Qa" => TangentSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => MDifferentiableAt
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => HasDerivAt
local notation:max "Qk" => DifferentiableAt
local notation:max "Ql" => OpenPartialHomeomorph
local notation:max "Qm" => IsContinuousRiemannianBundle
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => AddCircle
local notation:max "Qq" => ContMDiffAt
local notation:max "Qr" => ContDiffAt
local notation:max "Qs" => ContMDiff
local notation:max "Qt" => ContMDiffWithinAt
local notation:max "Qu" => MeasurableSpace
local notation:max "Qv" => IntervalIntegrable
local notation:max "Qw" => HasDerivWithinAt
local notation:max "Qx" => IsCompact
local notation:max "Qy" => LipschitzOnWith
local notation:max "Qz" => ModelProd
local notation:max "Ja" => ConnectedSpace
local notation:max "Jb" => EMetricSpace
local notation:max "Jc" => BorelSpace
local notation:max "Jd" => LocallyCompactSpace
local notation:max "Je" => FormalMultilinearSeries
local notation:max "Jf" => TangentBundle
local notation:max "Jg" => ContinuousMap
local notation:max "Jh" => MultilinearMap
local notation:max "Ji" => HasFDerivAt
local notation:max "Jj" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem li1
    {cold aCO : Ql M E}
    (hoi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ cold.symm cold.target)
    (hn : Qf (𝓡 n) 𝓘(ℝ, E) ∞ aCO aCO.source) :
    Qo ℝ ∞ (aCO ∘ cold.symm)
      (cold.target ∩ cold.symm ⁻¹' aCO.source) := by
  exact (hn.comp (hoi.mono inter_subset_left) (fun _ h => h.2)).contDiffOn
set_option backward.isDefEq.respectTransparency false in
theorem li7
    {cold aCO : Ql M E}
    (hoi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ cold.symm cold.target)
    (hn : Qf (𝓡 n) 𝓘(ℝ, E) ∞ aCO aCO.source)
    {z : E} (hz : z ∈ cold.target) (hy : cold.symm z ∈ aCO.source) :
    fderiv ℝ (aCO ∘ cold.symm) z =
      (mvfderiv (𝓡 n) aCO (cold.symm z)).comp
        (mfderiv 𝓘(ℝ, E) (𝓡 n) cold.symm z) := by
  have h := mfderiv_comp z
    ((hn.contMDiffAt (aCO.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hoi.contMDiffAt (cold.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  simpa only [mfderiv_eq_fderiv] using! h
set_option backward.isDefEq.respectTransparency false in
theorem oK6
    {cold aCO : Ql M E}
    (ho : Qf (𝓡 n) 𝓘(ℝ, E) ∞ cold cold.source)
    (hoi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ cold.symm cold.target)
    (hn : Qf (𝓡 n) 𝓘(ℝ, E) ∞ aCO aCO.source)
    (hni : Qf 𝓘(ℝ, E) (𝓡 n) ∞ aCO.symm aCO.target)
    {z : E} (hz : z ∈ cold.target) (hy : cold.symm z ∈ aCO.source) (v : E) :
    ayx aCO (fderiv ℝ (aCO ∘ cold.symm) z v) (cold.symm z) =
      ayx cold v (cold.symm z) := by
  apply (eqM hn hni hy).injective
  change mvfderiv (𝓡 n) aCO (cold.symm z)
      (ayx aCO (fderiv ℝ (aCO ∘ cold.symm) z v) (cold.symm z)) =
    mvfderiv (𝓡 n) aCO (cold.symm z) (ayx cold v (cold.symm z))
  rw [cZC hn hni hy, bvt ho hoi hz,
    li7 hoi hn hz hy, ContinuousLinearMap.comp_apply]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem uXS
    {cold aCO : Ql M E}
    (ho : Qf (𝓡 n) 𝓘(ℝ, E) ∞ cold cold.source)
    (hoi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ cold.symm cold.target)
    (hn : Qf (𝓡 n) 𝓘(ℝ, E) ∞ aCO aCO.source)
    {z : E} (hz : z ∈ cold.target) (hy : cold.symm z ∈ aCO.source) (v : E) :
    dBi aCO (ayx cold v) ((aCO ∘ cold.symm) z) =
      fderiv ℝ (aCO ∘ cold.symm) z v := by
  dsimp only [dBi, Function.comp_apply]
  erw [aCO.left_inv hy, bvt ho hoi hz,
    li7 hoi hn hz hy, ContinuousLinearMap.comp_apply]
set_option backward.isDefEq.respectTransparency false in
theorem uXv [T2Space M] (D : aO g)
    {cold aCO : Ql M E}
    (ho : Qf (𝓡 n) 𝓘(ℝ, E) ∞ cold cold.source)
    (hoi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ cold.symm cold.target)
    (hn : Qf (𝓡 n) 𝓘(ℝ, E) ∞ aCO aCO.source)
    (hni : Qf 𝓘(ℝ, E) (𝓡 n) ∞ aCO.symm aCO.target)
    {z : E} (hz : z ∈ cold.target) (hy : cold.symm z ∈ aCO.source) (u v : E) :
    fderiv ℝ (fderiv ℝ (aCO ∘ cold.symm)) z u v +
        axl D aCO ((aCO ∘ cold.symm) z)
          (fderiv ℝ (aCO ∘ cold.symm) z u)
          (fderiv ℝ (aCO ∘ cold.symm) z v) =
      fderiv ℝ (aCO ∘ cold.symm) z (axl D cold z u v) := by
  let tau : E → E := aCO ∘ cold.symm
  let U : Set M := cold.source ∩ aCO.source
  let W : Set E := cold.target ∩ cold.symm ⁻¹' aCO.source
  let Y := ayx cold v
  let V := dBi aCO Y
  have hU : IsOpen U := cold.open_source.inter aCO.open_source
  have hW : IsOpen W := cold.isOpen_inter_preimage_symm aCO.open_source
  have hzW : z ∈ W := ⟨hz, hy⟩
  have hyU : cold.symm z ∈ U := ⟨cold.map_target hz, hy⟩
  have hw : tau z ∈ aCO.target := aCO.map_source hy
  have wL : aCO.symm (tau z) = cold.symm z := aCO.left_inv hy
  have hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% Y) U :=
    (caj ho hoi v).mono inter_subset_left
  have hYw : Qq (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% Y) (aCO.symm (tau z)) := by
    rw [wL]
    exact hY.contMDiffAt (hU.mem_nhds hyU)
  have hV : Qr ℝ ∞ V (tau z) := li4 hn hni hw hYw
  have aC3 : Qr ℝ ∞ tau z :=
    (li1 hoi hn).contDiffAt (hW.mem_nhds hzW)
  have cAn : (V ∘ tau) =ᶠ[𝓝 z] (fun d => fderiv ℝ tau d v) := by
    filter_upwards [hW.mem_nhds hzW] with d hd
    exact uXS ho hoi hn hd.1 hd.2 v
  have hD := (aC3.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have aZA := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
  have hComp := ((hV.differentiableAt (by simp)).hasFDerivAt.comp z
    (aC3.differentiableAt (by simp)).hasFDerivAt).fderiv
  have uXU :
      fderiv ℝ V (tau z) (fderiv ℝ tau z u) =
        fderiv ℝ (fderiv ℝ tau) z u v := by
    calc
      _ = fderiv ℝ (V ∘ tau) z u :=
        (congrArg (fun A : E →L[ℝ] E => A u) hComp).symm
      _ = fderiv ℝ (fun d => fderiv ℝ tau d v) z u :=
        congrArg (fun A : E →L[ℝ] E => A u) (cAn.fderiv_eq (𝕜 := ℝ))
      _ = _ := by
        simpa only [map_zero, add_zero, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] using!
          congrArg (fun A : E →L[ℝ] E => A u) aZA
  have dQI : V (tau z) = fderiv ℝ tau z v := cAn.eq_of_nhds
  have hconn :
      mvfderiv (𝓡 n) aCO (cold.symm z)
        (D.connection Y (cold.symm z) (ayx cold u (cold.symm z))) =
      fderiv ℝ V (tau z) (fderiv ℝ tau z u) +
        axl D aCO (tau z) (fderiv ℝ tau z u) (V (tau z)) := by
    have h := oLn D hn hni hU inter_subset_right hY hw
      (by simpa only [wL] using hyU) (fderiv ℝ tau z u)
    rw [← bvt hn hni hw] at h
    erw [wL, oK6 ho hoi hn hni hz hy] at h
    exact h
  have b9X :
      fderiv ℝ tau z (axl D cold z u v) =
      mvfderiv (𝓡 n) aCO (cold.symm z)
        (D.connection Y (cold.symm z) (ayx cold u (cold.symm z))) := by
    rw [eOm D ho hoi hz,
      li7 hoi hn hz hy, ContinuousLinearMap.comp_apply]
    have hInv := ib4 ho hoi hz
      (D.connection (ayx cold v) (cold.symm z)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) cold.symm z u))
    simpa only [Y, bvt ho hoi hz] using!
      congrArg (fun a : Qa (𝓡 n) (cold.symm z) =>
        mvfderiv (𝓡 n) aCO (cold.symm z) a) hInv
  rw [uXU, dQI] at hconn
  exact hconn.symm.trans b9X.symm
end PoincareMT.aaH
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle NNReal
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem gtG
    {c : Ql M E}
    (hc : Qf (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {y : M} (hy : y ∈ c.source) (v w : E) :
    aIf g c (c y) v w =
      g.inner y (ayx c v y) (ayx c w y) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have he := c.left_inv hy
  change g.inner (c.symm (c y))
    (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm (c y) v)
    (mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm (c y) w) = _
  rw [← bvt hc hi (c.map_source hy) v,
    ← bvt hc hi (c.map_source hy) w]
  exact congrArg (fun z => g.inner z (ayx c v z) (ayx c w z)) he
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uXm [T2Space M] (D : aO g)
    {c : Ql M E}
    (hc : Qf (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {a b : ℝ} (hab : a < b) {γ : ℝ → M}
    (hγ : Qs 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (lU : MapsTo γ (Icc a b) c.source) (K : ℝ≥0)
    (hK : ∀ t ∈ Icc a b,
      ‖axl D c (c (γ t)) (deriv (c ∘ γ) t)‖ ≤ (K : ℝ))
    (tO : b - a ≤ 1 / (2 * (K : ℝ) + 1)) (Pb : E →L[ℝ] E) :
    ∃ P : ℝ → E →L[ℝ] E,
      Qo ℝ 1 P (Icc a b) ∧ P b = Pb ∧
      (∀ t ∈ Icc a b, Qw P
        (-((axl D c (c (γ t)) (deriv (c ∘ γ) t)).comp (P t)))
        (Icc a b) t) ∧
      ∀ t ∈ Icc a b, ∀ v w,
        aIf g c (c (γ t)) (P t v) (P t w) =
          aIf g c (c (γ b)) (Pb v) (Pb w) := by
  let U : Set ℝ := γ ⁻¹' c.source
  let x : ℝ → E := c ∘ γ
  let A : ℝ → E →L[ℝ] E := fun t => axl D c (x t) (deriv x t)
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t => aIf g c (x t)
  let G' : ℝ → E →L[ℝ] E →L[ℝ] ℝ :=
    fun t => fderiv ℝ (aIf g c) (x t) (deriv x t)
  have hU : IsOpen U := c.open_source.preimage hγ.continuous
  have hI : Icc a b ⊆ U := lU
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hx : Qo ℝ 1 x U :=
    ((hc.of_le h1).comp hγ.contMDiffOn (fun _ ht => ht)).contDiffOn
  have hxt : MapsTo x U c.target := fun t ht => c.map_source ht
  have hA : Qn A (Icc a b) := by
    exact (((d5L D hc hi).continuousOn.comp
      hx.continuousOn hxt).clm_apply
        (hx.continuousOn_deriv_of_isOpen hU le_rfl)).mono hI
  let tb : Icc a b := ⟨b, hab.le, le_rfl⟩
  obtain ⟨P, hP, hPb, hPd⟩ := uXn hab tb A hA K hK tO Pb
  have hG : ∀ t ∈ Icc a b, Qw G (G' t) (Icc a b) t := by
    intro t ht
    have hxd := ((hx.contDiffAt (hU.mem_nhds (hI ht))).differentiableAt
      (by norm_num)).hasDerivAt
    have hGd := ((fMA g hc hi).contDiffAt
      (c.open_target.mem_nhds (hxt (hI ht)))).differentiableAt (by simp)
    have hdG : Ji (aIf g c)
        (fderiv ℝ (aIf g c) (x t)) (x t) := hGd.hasFDerivAt
    have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ)
      («E» := E →L[ℝ] E →L[ℝ] ℝ) (F := E)
      (l := aIf g c) (l' := fderiv ℝ (aIf g c) (x t))
      (f := x) (f' := deriv x t) t hdG hxd
    simpa only [G, G', Function.comp_apply] using! hd.hasDerivWithinAt
  have lV : ∀ t ∈ Icc a b, ∀ v w,
      G' t v w = G t (A t v) w + G t v (A t w) := by
    intro t ht v w
    exact oK5 D hc hi (hxt (hI ht)) v (deriv x t) w
  refine ⟨P, hP, hPb, hPd, ?_⟩
  intro t ht v w
  simpa only [G, x, Function.comp_apply, tb, hPb] using!
    uXo hab tb A P G G' hPd hG lV t ht v w
set_option backward.isDefEq.respectTransparency false in
theorem uXl [T2Space M]
    (D : aO g) {c : Ql M E}
    (hc : Qf (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {a b : ℝ} (hab : a < b) {γ : ℝ → M}
    (hγ : Qs 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (lU : MapsTo γ (Icc a b) c.source) (K : ℝ≥0)
    (hK : ∀ t ∈ Icc a b,
      ‖axl D c (c (γ t)) (deriv (c ∘ γ) t)‖ ≤ (K : ℝ))
    (tO : b - a ≤ 1 / (2 * (K : ℝ) + 1))
    (J : E →L[ℝ] Qa (𝓡 n) (γ b)) :
    ∃ P : ℝ → E →L[ℝ] E,
      Qo ℝ 1 P (Icc a b) ∧
      (∀ t ∈ Icc a b, Qw P
        (-((axl D c (c (γ t)) (deriv (c ∘ γ) t)).comp (P t)))
        (Icc a b) t) ∧
      (∀ v, ayx c (P b v) (γ b) = J v) ∧
      ∀ t ∈ Icc a b, ∀ v w,
        g.inner (γ t) (ayx c (P t v) (γ t))
            (ayx c (P t w) (γ t)) = g.inner (γ b) (J v) (J w) := by
  let Pb : E →L[ℝ] E := (mvfderiv (𝓡 n) c (γ b)).comp J
  obtain ⟨P, hP, hPb, hPd, hpair⟩ :=
    uXm D hc hi hab hγ lU K hK tO Pb
  have hb : γ b ∈ c.source := lU ⟨hab.le, le_rfl⟩
  have j6 (v : E) : ayx c (P b v) (γ b) = J v := by
    rw [hPb]
    exact (eqM hc hi hb).inverse_apply_self (J v)
  refine ⟨P, hP, hPd, j6, ?_⟩
  intro t ht v w
  have he := hpair t ht v w
  rw [gtG hc hi (lU ht),
    gtG hc hi hb] at he
  rw [← hPb, j6, j6] at he
  exact he
end PoincareMT.aaH
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
private theorem oLD {Y : Type*}
    [Qg Y] [Qi ℝ Y]
    {H : E → Y} {F : E → E} {z : E}
    (hH : Qk ℝ H (F z)) (hF : Qk ℝ F z) :
    Ji (fun a => H (F a))
      ((fderiv ℝ H (F z)).comp (fderiv ℝ F z)) z := by
  exact HasFDerivAt.comp (𝕜 := ℝ) (F := E) (G := Y)
    (f := F) (g := H) z hH.hasFDerivAt hF.hasFDerivAt
set_option backward.isDefEq.respectTransparency false in
private theorem uYH {Y : Type*}
    [Qg Y] [Qi ℝ Y]
    {B : E → E →L[ℝ] Y} {z : E} (hB : Qk ℝ B z)
    (u v : E) :
    fderiv ℝ (fun a => B a v) z u = (fderiv ℝ B z u) v := by
  have h := hB.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, zero_add] using!
    congrArg (fun L : E →L[ℝ] Y => L u) h.fderiv
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem oLE [T2Space M] (D : aO g)
    {c : Ql M E}
    (hc : Qf (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {F U V : E → E} {z : E} (hz : F z ∈ c.target)
    (hF : Qk ℝ F z) (hU : Qk ℝ U z)
    (hV : Qk ℝ V z) (v : E) :
    fderiv ℝ (fun a => aIf g c (F a) (U a) (V a)) z v =
      aIf g c (F z)
        (fderiv ℝ U z v + axl D c (F z) (fderiv ℝ F z v) (U z))
        (V z) +
      aIf g c (F z) (U z)
        (fderiv ℝ V z v + axl D c (F z) (fderiv ℝ F z v) (V z)) := by
  have hG : Qk ℝ (aIf g c) (F z) :=
    ((fMA g hc hi).contDiffAt
      (c.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hGF : Ji (fun a => aIf g c (F a))
      ((fderiv ℝ (aIf g c) (F z)).comp (fderiv ℝ F z)) z := by
    exact oLD (Y := E →L[ℝ] E →L[ℝ] ℝ)
      (H := aIf g c) (F := F) hG hF
  have h := (hGF.clm_apply hU.hasFDerivAt).clm_apply hV.hasFDerivAt
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply] at hv
  rw [hv, oK5 D hc hi hz]
  simp only [map_add, add_apply]
  ring
private theorem oLF [T2Space M] (D : aO g)
    {c : Ql M E}
    (hc : Qf (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {F W : E → E} {z : E} (hz : F z ∈ c.target)
    (hF : Qk ℝ F z) (hW : Qk ℝ W z) (v : E) :
    fderiv ℝ (fun a => aIf g c (F a) (W a) (W a)) z v =
      2 * aIf g c (F z)
        (fderiv ℝ W z v + axl D c (F z) (W z) (fderiv ℝ F z v))
        (W z) := by
  rw [oLE D hc hi hz hF hW hW v,
    gwH D hc hi hz (fderiv ℝ F z v) (W z),
    uXL g c (F z) (W z)]
  ring
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uYG [T2Space M] (D : aO g)
    {c : Ql M E}
    (hc : Qf (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qf 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {x : E} (hx : x ∈ c.target)
    {F W : E → E} (hF : Qr ℝ 2 F 0)
    (hW : Qr ℝ 2 W 0)
    {A P : E →L[ℝ] E} {T : E}
    (hF0 : F 0 = x) (hW0 : W 0 = T)
    (hF1 : fderiv ℝ F 0 = A)
    (hW1 : fderiv ℝ W 0 = P - (axl D c x T).comp A)
    (hF2 : ∀ v, (fderiv ℝ (fderiv ℝ F) 0 v) v =
      -axl D c x (A v) (A v))
    (hW2 : ∀ v, (fderiv ℝ (fderiv ℝ W) 0 v) v =
      -(fderiv ℝ (axl D c) x T) (A v) (A v) -
        (2 : ℝ) • axl D c x (fderiv ℝ W 0 v) (A v)) :
    let e : E → ℝ := fun z => aIf g c (F z) (W z) (W z)
    let S := mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm x
    Qr ℝ 2 e 0 ∧
      (∀ v, fderiv ℝ e 0 v = 2 * aIf g c x (P v) T) ∧
      ∀ v, (fderiv ℝ (fderiv ℝ e) 0 v) v =
        2 * (aIf g c x (P v) (P v) -
          D.jW (c.symm x) (S T) (S (A v)) (S T) (S (A v))) := by
  let G := aIf g c
  let Γ := axl D c
  let e : E → ℝ := fun z => G (F z) (W z) (W z)
  have hx0 : F 0 ∈ c.target := hF0 ▸ hx
  have hG : Qr ℝ 2 G (F 0) :=
    ((fMA g hc hi).contDiffAt
      (c.open_target.mem_nhds hx0)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have he : Qr ℝ 2 e 0 :=
    ((hG.comp 0 hF).clm_apply hW).clm_apply hW
  have hFd : DifferentiableAt ℝ F 0 := hF.differentiableAt (by norm_num)
  have hWd : DifferentiableAt ℝ W 0 := hW.differentiableAt (by norm_num)
  have hFF : Qk ℝ (fderiv ℝ F) 0 :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hWW : Qk ℝ (fderiv ℝ W) 0 :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΓ : Qk ℝ Γ (F 0) :=
    ((d5L D hc hi).contDiffAt
      (c.open_target.mem_nhds hx0)).differentiableAt (by simp)
  refine ⟨he, ?_, ?_⟩
  · intro v
    rw [oLF D hc hi hx0 hFd hWd v, hF0, hW0, hF1, hW1]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      sub_add_cancel]
  · intro v
    let K : E → E := fun z =>
      fderiv ℝ W z v + Γ (F z) (W z) (fderiv ℝ F z v)
    have hK0 : K 0 = P v := by
      dsimp only [K, Γ]
      rw [hF0, hW0, hF1, hW1]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        sub_add_cancel]
    have hFe := hFF.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)
    have hWe := hWW.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)
    have hΓF : Ji (fun z => Γ (F z))
        ((fderiv ℝ Γ (F 0)).comp (fderiv ℝ F 0)) 0 := by
      exact oLD (Y := E →L[ℝ] E →L[ℝ] E)
        (H := Γ) (F := F) hΓ hFd
    have hKd := hWe.add ((hΓF.clm_apply hWd.hasFDerivAt).clm_apply hFe)
    have hK : Qk ℝ K 0 := hKd.differentiableAt
    have hDK : fderiv ℝ K 0 v =
        (fderiv ℝ (fderiv ℝ W) 0 v) v +
          (fderiv ℝ Γ (F 0) (fderiv ℝ F 0 v)) (W 0) (fderiv ℝ F 0 v) +
          Γ (F 0) (fderiv ℝ W 0 v) (fderiv ℝ F 0 v) +
          Γ (F 0) (W 0) ((fderiv ℝ (fderiv ℝ F) 0 v) v) := by
      have hv := congrArg (fun L : E →L[ℝ] E => L v) hKd.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        add_apply, zero_apply, map_zero, zero_add] at hv
      simpa only [K, Pi.add_apply, add_assoc, add_left_comm, add_comm] using! hv
    have hcov : fderiv ℝ K 0 v + Γ x (A v) (P v) =
        (fderiv ℝ Γ x (A v)) T (A v) - (fderiv ℝ Γ x T) (A v) (A v) +
          Γ x (A v) (Γ x T (A v)) - Γ x T (Γ x (A v) (A v)) := by
      have hP : fderiv ℝ W 0 v + Γ x T (A v) = P v := by
        rw [hW1]
        simp only [Γ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          sub_add_cancel]
      rw [hDK, hF0, hW0, hF1, hF2 v, hW2 v, ← hP]
      simp only [map_add, map_neg, two_smul]
      rw [gwH D hc hi hx (A v) (fderiv ℝ W 0 v)]
      abel
    have fO : (fun z => fderiv ℝ e z v) =ᶠ[𝓝 (0 : E)]
        (fun z => 2 * G (F z) (K z) (W z)) := by
      have htarget := hF.continuousAt.eventually_mem (c.open_target.mem_nhds hx0)
      filter_upwards [hF.eventually (by norm_num), hW.eventually (by norm_num),
        htarget] with z hFz hWz hz
      exact oLF D hc hi hz (hFz.differentiableAt (by norm_num))
        (hWz.differentiableAt (by norm_num)) v
    have hpair : Qk ℝ (fun z => G (F z) (K z) (W z)) 0 :=
      (((hG.differentiableAt (by norm_num)).comp 0 hFd).clm_apply hK).clm_apply hWd
    have hEE : Qk ℝ (fderiv ℝ e) 0 :=
      (he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have kJ : (fderiv ℝ (fderiv ℝ e) 0 v) v =
        2 * (G x (P v) (P v) +
          G x (fderiv ℝ K 0 v + Γ x (A v) (P v)) T) := by
      calc
        _ = fderiv ℝ (fun z => fderiv ℝ e z v) 0 v :=
          (uYH hEE v v).symm
        _ = fderiv ℝ (fun z => 2 * G (F z) (K z) (W z)) 0 v :=
          congrArg (fun L : E →L[ℝ] ℝ => L v) (fO.fderiv_eq (𝕜 := ℝ))
        _ = 2 * fderiv ℝ (fun z => G (F z) (K z) (W z)) 0 v := by
          rw [fderiv_const_mul hpair]
          rfl
        _ = _ := by
          rw [oLE D hc hi hx0 hFd hK hWd v,
            hF0, hW0, hF1, hK0,
            gwH D hc hi hx (A v) T]
          have hP : fderiv ℝ W 0 v + Γ x T (A v) = P v := by
            rw [hW1]
            simp only [Γ, ContinuousLinearMap.sub_apply,
              ContinuousLinearMap.comp_apply, sub_add_cancel]
          rw [hP]
          ring
    let Q := (fderiv ℝ Γ x (A v)) T (A v) -
      (fderiv ℝ Γ x T) (A v) (A v) +
      Γ x (A v) (Γ x T (A v)) - Γ x T (Γ x (A v) (A v))
    let S : E →L[ℝ] Qa (𝓡 n) (c.symm x) :=
      mfderiv 𝓘(ℝ, E) (𝓡 n) c.symm x
    have kq : G x Q T =
        -D.jW (c.symm x) (S T) (S (A v)) (S T) (S (A v)) := by
      let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      have jU : mvfderiv (𝓡 n) c (c.symm x)
          (D.curvature (c.symm x) (S (A v)) (S T) (S (A v))) = Q := by
        exact oLp D hc hi hx (A v) T (A v)
      have hSQ : S Q = D.curvature (c.symm x) (S (A v)) (S T) (S (A v)) := by
        calc
          S Q = S (mvfderiv (𝓡 n) c (c.symm x)
              (D.curvature (c.symm x) (S (A v)) (S T) (S (A v)))) :=
            congrArg S jU.symm
          _ = _ := ib4 hc hi hx _
      change g.inner (c.symm x) (S Q) (S T) = _
      rw [hSQ]
      change D.jW (c.symm x) (S (A v)) (S T) (S T) (S (A v)) = _
      exact awa D (c.symm x) (S T) (S (A v)) (S T) (S (A v))
    change (fderiv ℝ (fderiv ℝ e) 0 v) v = _
    rw [kJ, hcov]
    change 2 * (G x (P v) (P v) + G x Q T) = _
    rw [kq]
    rfl
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uT9 (F : bY n M J)
    {t : ℝ} (x : M) (u v : Qa (𝓡 n) x)
    (r : Qa (𝓡 n) x → Qa (𝓡 n) x → ℝ)
    (ht : t ∈ interior J)
    (er9 : ∀ a b,
      Qj (fun s ↦ (F.connection s).jW x u a v b) (r a b) t) :
    Qj (fun s ↦ (F.connection s).e4 x u v)
      ((∑ i, r ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x i)) +
        2 * (∑ i, ∑ j, (F.connection t).e4 x
          ((F.metric t).orthonormalBasis x i) ((F.metric t).orthonormalBasis x j) *
          (F.connection t).jW x u ((F.metric t).orthonormalBasis x i)
            v ((F.metric t).orthonormalBasis x j))) t := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let E := Qa (𝓡 n) x
  let : FiniteDimensional ℝ E := VectorBundle.finiteDimensional ℝ
    (Qb ℝ (Fin n)) (Qa (𝓡 n) : M → Type _) x
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : Qg (E →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (E →L[ℝ] ℝ) := inferInstance
  let : Qg (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : Qg (E →L[ℝ] E) := inferInstance
  let : Qi ℝ (E →L[ℝ] E) := inferInstance
  have b4T {V W : Type} [Qg V] [Qi ℝ V]
      [FiniteDimensional ℝ V] [Qg W] [Qi ℝ W]
      {L : ℝ → V →L[ℝ] W}
      (hL : ∀ a, Qk ℝ (fun s ↦ L s a) t) :
      Qk ℝ L t := by
    let d := Module.finrank ℝ V
    have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
    let e1 := ContinuousLinearEquiv.ofFinrankEq hd
    let e2 := (e1.arrowCongr (1 : W ≃L[ℝ] W)).trans (ContinuousLinearEquiv.piRing (Fin d))
    have hc : Qk ℝ (fun s ↦ e2 (L s)) t :=
      differentiableAt_pi.mpr fun _ ↦ hL _
    have he := e2.symm.toContinuousLinearMap.differentiableAt.comp t hc
    have heq : (fun s ↦ e2.symm (e2 (L s))) = L := by
      funext s
      exact e2.symm_apply_apply (L s)
    have he' : Qk ℝ (fun s ↦ e2.symm (e2 (L s))) t := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using! he
    rwa [heq] at he'
  choose T hT using fun s : ℝ ↦
    (isSmoothCovariantTensor_riemannEvaluation (F.connection s)).1 x
  have aZA (s : ℝ) (a b : E) :
      (F.connection s).jW x u a v b = T s ![u, a, v, b] :=
    hT s ![u, a, v, b]
  have hu1 (a b z : E) : Function.update ![u, a, v, b] 1 z = ![u, z, v, b] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hu3 (a b z : E) : Function.update ![u, a, v, b] 3 z = ![u, a, v, z] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have ha1 (s : ℝ) (a b z : E) : (F.connection s).jW x u (a + b) v z =
      (F.connection s).jW x u a v z +
        (F.connection s).jW x u b v z := by
    simp only [aZA]
    simpa only [hu1] using (T s).map_update_add ![u, a, v, z] 1 a b
  have ha2 (s : ℝ) (a b z : E) : (F.connection s).jW x u z v (a + b) =
      (F.connection s).jW x u z v a +
        (F.connection s).jW x u z v b := by
    simp only [aZA]
    simpa only [hu3] using (T s).map_update_add ![u, z, v, a] 3 a b
  have hs1 (s c : ℝ) (a b : E) : (F.connection s).jW x u (c • a) v b =
      c • (F.connection s).jW x u a v b := by
    simp only [aZA]
    simpa only [hu1] using (T s).map_update_smul ![u, a, v, b] 1 c a
  have hs2 (s c : ℝ) (a b : E) : (F.connection s).jW x u a v (c • b) =
      c • (F.connection s).jW x u a v b := by
    simp only [aZA]
    simpa only [hu3] using (T s).map_update_smul ![u, a, v, b] 3 c b
  let R : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ LinearMap.toContinuousLinearMap
        { toFun := fun b ↦ (F.connection s).jW x u a v b
          map_add' := fun b c ↦ ha2 s b c a
          map_smul' := fun c b ↦ hs2 s c a b }
      map_add' := by intro a b; ext z; exact ha1 s a b z
      map_smul' := by intro c a; ext b; exact hs1 s c a b }
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ (F.metric s).inner x
  have hRd : Qk ℝ R t := by
    apply b4T (V := E) (W := E →L[ℝ] ℝ) (L := R)
    intro a
    apply b4T (V := E) (W := ℝ) (L := fun s ↦ R s a)
    intro b
    exact (er9 a b).differentiableAt
  have hg (a b : E) : Qj (fun s ↦ G s a b)
      (-2 * (F.connection t).e4 x a b) t :=
    (F.equation t (interior_subset ht) x a b).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have hGd : Qk ℝ G t := by
    apply b4T (V := E) (W := E →L[ℝ] ℝ) (L := G)
    intro a
    apply b4T (V := E) (W := ℝ) (L := fun s ↦ G s a)
    intro b
    exact (hg a b).differentiableAt
  have oJR : Qj R (deriv R t) t := hRd.hasDerivAt
  have aBC : Qj G (deriv G t) t := hGd.hasDerivAt
  have hR' (a b : E) : deriv R t a b = r a b := by
    have he : Qj (fun s ↦ R s a b) (deriv R t a b) t := by
      simpa only [map_zero, zero_apply, zero_add, add_zero] using!
        (oJR.clm_apply (F := E) (G := E →L[ℝ] ℝ)
          (hasDerivAt_const t a)).clm_apply (F := E) (G := ℝ) (hasDerivAt_const t b)
    exact he.unique (er9 a b)
  have hG' (a b : E) : deriv G t a b = -2 * (F.connection t).e4 x a b := by
    have he : Qj (fun s ↦ G s a b) (deriv G t a b) t := by
      simpa only [map_zero, zero_apply, zero_add, add_zero] using!
        (aBC.clm_apply (F := E) (G := E →L[ℝ] ℝ)
          (hasDerivAt_const t a)).clm_apply (F := E) (G := ℝ) (hasDerivAt_const t b)
    exact he.unique (hg a b)
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let B : ℝ → E →L[ℝ] E := fun s ↦ Q.toContinuousLinearMap.comp (G s)
  let C : ℝ → E →L[ℝ] E := fun s ↦ Q.toContinuousLinearMap.comp (R s)
  let V : E →L[ℝ] E := Q.toContinuousLinearMap.comp (deriv G t)
  have hBd : Qj B V t := by
    simpa only [ContinuousLinearMap.zero_comp, zero_add, V, B] using!
      (hasDerivAt_const t Q.toContinuousLinearMap).clm_comp aBC
  have hCd : Qj C (Q.toContinuousLinearMap.comp (deriv R t)) t := by
    simpa only [ContinuousLinearMap.zero_comp, zero_add, C] using!
      (hasDerivAt_const t Q.toContinuousLinearMap).clm_comp oJR
  have d7v : deriv C t = Q.toContinuousLinearMap.comp (deriv R t) :=
    HasDerivAt.deriv (𝕜 := ℝ) (F := E →L[ℝ] E) hCd
  have hBt : B t = ContinuousLinearMap.id ℝ E := by
    ext a
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply a
  have hInv (s : ℝ) : (B s).IsInvertible := by
    have hz (a : E) (ha : B s a = 0) : a = 0 := by
      have hg0 : G s a = 0 := Q.injective (by simpa [B] using ha)
      have hi : (F.metric s).inner x a a = 0 := by
        simpa [G] using congrArg (fun L : E →L[ℝ] ℝ ↦ L a) hg0
      by_contra hne
      exact (ne_of_gt ((F.metric s).pos x a hne)) hi
    have hinj : Function.Injective (B s) := by
      intro a b h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (B s) := LinearMap.injective_iff_surjective.mp hinj
    exact ⟨(LinearEquiv.ofBijective (B s).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext a; rfl⟩
  let L : ℝ → E →L[ℝ] E := fun s ↦ (B s).inverse.comp (C s)
  have hLd : Qk ℝ L t :=
    (((hInv t).contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)
      |>.comp t hBd.differentiableAt).clm_comp hCd.differentiableAt
  have aET : Qj L (deriv L t) t := hLd.hasDerivAt
  have hBL (s : ℝ) (a : E) : B s (L s a) = C s a := (hInv s).self_apply_inverse _
  have hpair (s : ℝ) (a b : E) : (F.metric s).inner x (L s a) b =
      (F.connection s).jW x u a v b := by
    have he := Q.injective (hBL s a)
    exact congrArg (fun f : E →L[ℝ] ℝ ↦ f b) he
  have hprod : Qj C (V.comp (L t) + (B t).comp (deriv L t)) t := by
    have heq : (fun s ↦ (B s).comp (L s)) = C := by
      funext s
      ext a
      exact hBL s a
    simpa only [heq] using hBd.clm_comp (E := E) (F := E) (G := E) aET
  have hL' : deriv L t = deriv C t - V.comp (L t) := by
    have he := hprod.unique hCd
    rw [hBt, ContinuousLinearMap.id_comp] at he
    apply eq_sub_iff_add_eq.mpr
    simpa only [d7v, add_comm] using he
  have uUa (a b : E) : (F.metric t).inner x (deriv C t a) b = r a b := by
    rw [d7v]
    change inner ℝ ((InnerProductSpace.toDual ℝ E).symm (deriv R t a)) b = r a b
    rw [InnerProductSpace.toDual_symm_apply, hR']
  have lhU (a b : E) : (F.metric t).inner x (V a) b =
      -2 * (F.connection t).e4 x a b := by
    change inner ℝ ((InnerProductSpace.toDual ℝ E).symm (deriv G t a)) b = _
    rw [InnerProductSpace.toDual_symm_apply, hG']
  let b := (F.metric t).orthonormalBasis x
  have lhV (s : ℝ) : (∑ i, inner ℝ (b i) (L s (b i))) =
      (F.connection s).e4 x u v := by
    calc
      _ = LinearMap.trace ℝ E (L s).toLinearMap := by
        symm
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
        rfl
      _ = ∑ i, (F.metric s).inner x ((F.metric s).orthonormalBasis x i)
          (L s ((F.metric s).orthonormalBasis x i)) := by
        let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
          ⟨(F.metric s).toRiemannianMetric⟩
        rw [LinearMap.trace_eq_matrix_trace ℝ ((F.metric s).orthonormalBasis x).toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
        rfl
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(F.metric s).symm, hpair]
  have caO (a : E) : L t a =
      ∑ j, (F.connection t).jW x u a v (b j) • b j := by
    calc
      _ = ∑ j, inner ℝ (b j) (L t a) • b j := (b.sum_repr' (L t a)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        change (F.metric t).inner x (b j) (L t a) • b j = _
        rw [(F.metric t).symm, hpair]
  have d7w : (∑ i, inner ℝ (b i) (V.comp (L t) (b i))) =
      -2 * (∑ i, ∑ j, (F.connection t).e4 x (b i) (b j) *
        (F.connection t).jW x u (b i) v (b j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousLinearMap.comp_apply, caO (b i), map_sum, map_smul,
      inner_sum, inner_smul_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (F.connection t).jW x u (b i) v (b j) *
      (F.metric t).inner x (b i) (V (b j)) = _
    rw [(F.metric t).symm, lhU, ricci_symm (F.connection t) x (b j) (b i)]
    ring
  have uUb : (∑ i, inner ℝ (b i) (deriv C t (b i))) = ∑ i, r (b i) (b i) := by
    apply Finset.sum_congr rfl
    intro i _
    change (F.metric t).inner x (b i) (deriv C t (b i)) = _
    rw [(F.metric t).symm, uUa]
  have hd : Qj (fun s ↦ ∑ i, inner ℝ (b i) (L s (b i)))
      (∑ i, inner ℝ (b i) (deriv L t (b i))) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [map_zero, zero_apply, zero_add, add_zero] using!
      (hasDerivAt_const t (innerSL ℝ (b i))).clm_apply (F := E) (G := ℝ)
        (aET.clm_apply (F := E) (G := E) (hasDerivAt_const t (b i)))
  have lhW : Qj (fun s ↦ (F.connection s).e4 x u v)
      (∑ i, inner ℝ (b i) (deriv L t (b i))) t :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (lhV s).symm)
  apply lhW.congr_deriv
  rw [hL']
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib, uUb, d7w]
  ring
end PoincareMT.aaH
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.oY
open PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem bSs {g : RiemannianMetric n M}
    (D : aO g) {γ : ℝ → M}
    {Y Z : (s : ℝ) → Qa (𝓡 n) (γ s)} {x : ℝ}
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ x)
    (hY : Qh (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun s ↦ (⟨γ s, Y s⟩ : Jf (𝓡 n) M)) x)
    (hZ : Qh (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun s ↦ (⟨γ s, Z s⟩ : Jf (𝓡 n) M)) x) :
    Qj (fun s ↦ g.inner (γ s) (Y s) (Z s))
      (g.inner (γ x) (adf D γ Y x) (Z x) +
        g.inner (γ x) (Y x) (adf D γ Z x)) x := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let p := γ x
  let e := trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let y : ℝ → Qb ℝ (Fin n) := fun s ↦ (e ⟨γ s, Y s⟩).2
  let z : ℝ → Qb ℝ (Fin n) := fun s ↦ (e ⟨γ s, Z s⟩).2
  let v : ℝ → Qa (𝓡 n) p := fun s ↦ e.symmL ℝ p (y s)
  let w : ℝ → Qa (𝓡 n) p := fun s ↦ e.symmL ℝ p (z s)
  have hy : Qk ℝ y x := by
    rw [mdifferentiableAt_totalSpace] at hY
    exact hY.2.differentiableAt
  have hz : Qk ℝ z x := by
    rw [mdifferentiableAt_totalSpace] at hZ
    exact hZ.2.differentiableAt
  have hv : Qj v (e.symmL ℝ p (deriv y x)) x :=
    (e.symmL ℝ p).hasFDerivAt.comp_hasDerivAt x hy.hasDerivAt
  have hw : Qj w (e.symmL ℝ p (deriv z x)) x :=
    (e.symmL ℝ p).hasFDerivAt.comp_hasDerivAt x hz.hasDerivAt
  have hvx : v x = Y x := by
    change e.symmL ℝ p (e ⟨p, Y x⟩).2 = Y x
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
    exact e.symmL_continuousLinearMapAt hp _
  have hwx : w x = Z x := by
    change e.symmL ℝ p (e ⟨p, Z x⟩).2 = Z x
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
    exact e.symmL_continuousLinearMapAt hp _
  let G := cKw g p
  have hG : Qh (𝓡 n)
      (𝓘(ℝ, Qa (𝓡 n) p →L[ℝ] Qa (𝓡 n) p →L[ℝ] ℝ)) G p :=
    ((iDQ g p).contMDiffAt (e.open_baseSet.mem_nhds hp)).mdifferentiableAt
      (by simp)
  have yTH : Qj (fun s ↦ G (γ s))
      (mvfderiv (𝓡 n) G p (jV γ x)) x := by
    exact (hG.hasMFDerivAt.comp x hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have hpair := (yTH.clm_apply hv).clm_apply hw
  have heval (a b : Qa (𝓡 n) p) :
      mvfderiv (𝓡 n) G p (jV γ x) a b =
        g.inner p (bsW D p (jV γ x) a) b +
          g.inner p a (bsW D p (jV γ x) b) := by
    let L := (ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ (Qa (𝓡 n) p →L[ℝ] ℝ) a)
    have h := L.hasMFDerivAt.comp p hG.hasMFDerivAt
    have hvalue : mvfderiv (𝓡 n) (fun q ↦ G q a b) p (jV γ x) =
        mvfderiv (𝓡 n) G p (jV γ x) a b := by
      exact congrArg (fun A : Qa (𝓡 n) p →L[ℝ] ℝ ↦ A (jV γ x))
        h.mfderiv
    rw [← hvalue]
    exact j1l D p (jV γ x) a b
  have iJ : ∀ᶠ s in 𝓝 x, γ s ∈ e.baseSet :=
    hγ.continuousAt (e.open_baseSet.mem_nhds hp)
  have hrep (s : ℝ) (hs : γ s ∈ e.baseSet)
      (A : (r : ℝ) → Qa (𝓡 n) (γ r)) :
      aO4 p (γ s) (e.symmL ℝ p (e ⟨γ s, A s⟩).2) = A s := by
    change e.symmL ℝ (γ s)
      (e.continuousLinearMapAt ℝ p (e.symmL ℝ p (e ⟨γ s, A s⟩).2)) = A s
    rw [e.continuousLinearMapAt_symmL hp,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hs]
    exact e.symmL_continuousLinearMapAt hs _
  have heq : (fun s ↦ g.inner (γ s) (Y s) (Z s)) =ᶠ[𝓝 x]
      (fun s ↦ G (γ s) (v s) (w s)) := by
    filter_upwards [iJ] with s hs
    dsimp only [G, gLX, v, w, y, z]
    rw [hrep s hs Y, hrep s hs Z]
  apply (hpair.congr_of_eventuallyEq heq).congr_deriv
  simp only [hvx, hwx, add_apply, heval, G, p,
    iDP, adf,
    gLU, map_add]
  ring
end PoincareMT.oY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem bOJ (t x : ℝ) : 0 ≤ abB F c t x := by
  exact ((F.metric t).toRiemannianMetric.toCore (c x t)).re_inner_nonneg _
theorem bIe (t x : ℝ) : 0 ≤ ah2 F c t x :=
  Real.sqrt_nonneg _
theorem bLo (t x : ℝ) :
    ah2 F c t x ^ 2 = abB F c t x :=
  Real.sq_sqrt (bOJ F c t x)
theorem h4c {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    0 < abB F c t x + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (bOJ F c t x) (sq_pos_of_pos hε)
theorem d5I {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    0 < ati F c ε t x :=
  Real.sqrt_pos.mpr (h4c F c hε t x)
theorem mg9 (ε t x : ℝ) :
    ati F c ε t x ^ 2 = abB F c t x + ε ^ 2 :=
  Real.sq_sqrt (add_nonneg (bOJ F c t x) (sq_nonneg ε))
theorem fIA (ε t x : ℝ) :
    ah2 F c t x ≤ ati F c ε t x :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
theorem k1j {ε : ℝ} (hε : 0 ≤ ε) (t x : ℝ) :
    ati F c ε t x - ah2 F c t x ≤ ε := by
  have hk := bIe F c t x
  have hk2 := bLo F c t x
  have j4 : ati F c ε t x ≤ ah2 F c t x + ε := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨add_nonneg hk hε, by nlinarith [mul_nonneg hk hε]⟩
  linarith
theorem dPa {ε : ℝ} (hε : 0 < ε)
    (hq : Qo ℝ ∞ (fun z : ℝ × ℝ ↦ abB F c z.2 z.1)
      (Set.univ ×ˢ Set.Ioo a b)) :
    Qo ℝ ∞ (fun z : ℝ × ℝ ↦ ati F c ε z.2 z.1)
      (Set.univ ×ˢ Set.Ioo a b) := by
  exact (hq.add contDiffOn_const).sqrt
    (fun z _ ↦ (h4c F c hε z.2 z.1).ne')
theorem k1y {ε t x q' : ℝ} (hε : 0 < ε)
    (hq : Qj (fun s ↦ abB F c s x) q' t) :
    Qj (fun s ↦ ati F c ε s x)
      (q' / (2 * ati F c ε t x)) t := by
  exact (hq.add_const (ε ^ 2)).sqrt (h4c F c hε t x).ne'
theorem yTv {ε t x q' : ℝ} (hε : 0 < ε)
    (hq : Qj (abB F c t) q' x) :
    Qj (ati F c ε t)
      (q' / (2 * ati F c ε t x)) x := by
  exact (hq.add_const (ε ^ 2)).sqrt (h4c F c hε t x).ne'
end PoincareMT.oY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
section lj1
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
def a0w (F : Jg abk (yW (M := M))) :
    Prop :=
  ∀ c, a9Q (F c)
noncomputable def bCs (g : RiemannianMetric 3 M)
    (F : Jg abk (yW (M := M))) : ℝ :=
  sSup (Set.range (fun c => als g (F c)))
def esA (g : RiemannianMetric 3 M)
    (F : Jg abk (yW (M := M))) : Set ℝ :=
  {w | ∃ G : Jg abk (yW (M := M)),
    a0w G ∧ F.Homotopic G ∧ bCs g G = w}
noncomputable def b04 (g : RiemannianMetric 3 M)
    (F : Jg abk (yW (M := M))) : ℝ :=
  sInf (esA g F)
def bLY (q : aGf) (x : M)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x))
    (F : Jg abk (yW (M := M))) : Prop :=
  ∃ Gamma : beX (M := M),
    bvG q x Gamma ∧ bCF Gamma = ⟨x, alpha⟩ ∧
      F.Homotopic (boF Gamma)
def icJ (q : aGf) (g : RiemannianMetric 3 M)
    (x : M)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :
    Set ℝ :=
  {w | ∃ F : Jg abk (yW (M := M)),
    a0w F ∧ bLY q x alpha F ∧ bCs g F = w}
noncomputable def bdN (q : aGf)
    (g : RiemannianMetric 3 M) (x : M)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) : ℝ :=
  sInf (icJ q g x alpha)
end lj1
section Spheres
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def lj0 (g : RiemannianMetric n M) : Set ℝ :=
  {a | ∃ f : aZ → M, Qs (𝓡 2) (𝓡 n) 1 f ∧
    ¬ aFp f ∧ aGY g f = a}
noncomputable def jzY (g : RiemannianMetric n M) : ℝ :=
  sInf (lj0 g)
end Spheres
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
noncomputable def aSJ
    {M : Type u} [Qc M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    {t₀ t₁ : ℝ} (F : bY 3 M (Set.Icc t₀ t₁)) (t : ℝ) : ℝ :=
  sInf (Set.range (fun x : M => (F.connection t).aF x))
noncomputable def aVD
    {M : Type u} [Qc M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    {t₀ t₁ : ℝ} (F : bY 3 M (Set.Icc t₀ t₁)) (a t : ℝ) : ℝ :=
  Real.exp (-(∫ s in t₀..t,
      sInf (Set.range (fun x : M => (F.connection s).aF x)) / 2)) *
    (a - 2 * Real.pi * (∫ s in t₀..t,
      Real.exp (∫ v in t₀..s,
        sInf (Set.range (fun x : M => (F.connection v).aF x)) / 2)))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle NNReal
namespace PoincareMT
variable {E F M : Type*} [Qg E] [Qi ℝ E]
  [Qg F] [Qi ℝ F]
  [Jb M] [Qd F M] [Qe 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (Qa 𝓘(ℝ, F) : M → Type _)]
  [Qm F (Qa 𝓘(ℝ, F) : M → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, F) M]
theorem u2Z {f : E → M} {S : Set E}
    (hS : IsOpen S) {K : ℝ≥0} (hf : Qy K f S)
    {z : E} (hz : z ∈ S) (v : E) :
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z v‖ ≤ (K : ℝ) * ‖v‖ := by
  by_cases hd : Qh 𝓘(ℝ, E) 𝓘(ℝ, F) f z
  · apply (le_iff_forall_one_lt_le_mul₀ (mul_nonneg K.coe_nonneg (norm_nonneg v))).mpr
    intro c hc
    let C : ℝ≥0 := ⟨c, zero_lt_one.trans hc |>.le⟩
    have hC : 1 < C := hc
    let e := chartAt F (f z)
    have he : e.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) := mdifferentiable_chart (f z)
    have hx : f z ∈ e.source := mem_chart_source F (f z)
    let n := M40.bzU e he hx
    have hn : f z ∈ n.source := by
      simpa only [n, M40.cOO] using hx
    have hns : Qf 𝓘(ℝ, F) 𝓘(ℝ, Qa 𝓘(ℝ, F) (f z)) ∞ n n.source :=
      M40.dxN e he hx contMDiffOn_chart
    obtain ⟨R, hR, _, _, zO⟩ :=
      M40.dxO e he hx
        contMDiffOn_chart contMDiffOn_chart_symm C hC
    have hN : n.symm '' Metric.ball (n (f z)) R ∈ 𝓝 (f z) := by
      simpa only [n.left_inv hn] using
        n.symm.image_mem_nhds (n.map_source hn) (Metric.ball_mem_nhds _ hR)
    let U := S ∩ f ⁻¹' (n.symm '' Metric.ball (n (f z)) R)
    have hU : U ∈ 𝓝 z := inter_mem (hS.mem_nhds hz)
      (hd.continuousAt.preimage_mem_nhds hN)
    have hcomp : Qy (C * K) (n ∘ f) U :=
      zO.comp (hf.mono inter_subset_left) (fun _ hu => hu.2)
    have hbound := norm_fderiv_le_of_lipschitzOn ℝ hU hcomp
    have hnd := (hns.contMDiffAt (n.open_source.mem_nhds hn)).mdifferentiableAt
      (by norm_num)
    have hchain : fderiv ℝ (n ∘ f) z v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z v := by
      have hc := M40.eID e he hx
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z v)
      rw [← mfderiv_comp_apply z hnd hd, mfderiv_eq_fderiv] at hc
      exact hc
    rw [← hchain]
    calc
      _ ≤ ‖fderiv ℝ (n ∘ f) z‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((C * K : ℝ≥0) : ℝ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      _ = _ := by change (c * (K : ℝ)) * ‖v‖ = _; ring
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    erw [zero_apply, norm_zero]
    positivity
end PoincareMT
namespace PoincareMT
variable {E F M N : Type*}
  [Qg E] [Qi ℝ E]
  [Qg F] [Qi ℝ F]
  [Jb M] [Qd E M] [Qe 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (Qa 𝓘(ℝ, E) : M → Type _)]
  [Qm E (Qa 𝓘(ℝ, E) : M → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]
  [Jb N] [Qd F N] [Qe 𝓘(ℝ, F) ∞ N]
  [RiemannianBundle (Qa 𝓘(ℝ, F) : N → Type _)]
  [Qm F (Qa 𝓘(ℝ, F) : N → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, F) N]
theorem u2N
    {f : M → N} (hd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, F) f)
    {K : ℝ≥0} (hf : LipschitzWith K f) (x : M)
    (v : Qa 𝓘(ℝ, E) x) :
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v‖ ≤ (K : ℝ) * ‖v‖ := by
  apply (le_iff_forall_one_lt_le_mul₀ (mul_nonneg K.coe_nonneg (norm_nonneg v))).mpr
  intro c hc
  let C : ℝ≥0 := ⟨c, zero_lt_one.trans hc |>.le⟩
  have hC : 1 < C := hc
  let e := chartAt E x
  have he : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) := mdifferentiable_chart x
  have hx : x ∈ e.source := mem_chart_source E x
  let n := M40.bzU e he hx
  have hn : x ∈ n.source := by
    simpa only [n, M40.cOO] using hx
  have hns := M40.dxN e he hx contMDiffOn_chart
  have hni := au6.Transport.lkh
    e he hx contMDiffOn_chart_symm
  obtain ⟨R, hR, htarget, zO, _⟩ :=
    M40.dxO e he hx
      contMDiffOn_chart contMDiffOn_chart_symm C hC
  have hcomp : Qy (K * C) (f ∘ n.symm) (Metric.ball (n x) R) :=
    hf.comp_lipschitzOnWith zO
  have hb := u2Z (F := F) Metric.isOpen_ball hcomp
    (Metric.mem_ball_self hR) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Qa 𝓘(ℝ, E) x) n x v)
  have hnd := (hns.contMDiffAt (n.open_source.mem_nhds hn)).mdifferentiableAt
    (by norm_num)
  have jAi := (hni.contMDiffAt
    (n.open_target.mem_nhds (n.map_source hn))).mdifferentiableAt (by norm_num)
  have hlocal : (f ∘ n.symm) ∘ n =ᶠ[𝓝 x] f := by
    filter_upwards [n.open_source.mem_nhds hn] with y hy
    exact congrArg f (n.left_inv hy)
  have hchain := mfderiv_comp x ((hd _).comp (n x) jAi) hnd
  rw [hlocal.mfderiv_eq] at hchain
  have hnorm : ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Qa 𝓘(ℝ, E) x) n x v‖ = ‖v‖ := by
    rw [norm_tangentSpace_vectorSpace]
    exact congrArg norm (M40.eID e he hx v)
  have hb' : ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v‖ ≤
      ((K * C : ℝ≥0) : ℝ) * ‖v‖ := by
    have icR (w : Qa 𝓘(ℝ, F) (f x)) :
        ‖(show TangentSpace 𝓘(ℝ, F) (f (n.symm (n x))) from w)‖ = ‖w‖ := by
      rw [n.left_inv hn]
    rw [icR, hnorm] at hb
    have happ := congrArg (fun L => L v) hchain
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v =
      mfderiv 𝓘(ℝ, Qa 𝓘(ℝ, E) x) 𝓘(ℝ, F) (f ∘ n.symm) (n x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Qa 𝓘(ℝ, E) x) n x v) at happ
    rw [← happ] at hb
    exact hb
  calc
    _ ≤ ((K * C : ℝ≥0) : ℝ) * ‖v‖ := hb'
    _ = _ := by change ((K : ℝ) * c) * ‖v‖ = _; ring
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
noncomputable section
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
private lemma fTq
    {E G : Type*} [Qg E] [Qi ℝ E]
    [Qg G] [Qi ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {J : Set ℝ} {t : ℝ}
    (hf : ∀ v, ContDiffWithinAt ℝ ∞ (fun s => f s v) J t) :
    ContDiffWithinAt ℝ ∞ f J t := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp_contDiffWithinAt t
    (contDiffWithinAt_pi.mpr fun i => hf _)
theorem lGo (F : bY n M (Ico a b)) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    letI : Qg (Qa (𝓡 n) x) := inferInstance
    letI : Qi ℝ (Qa (𝓡 n) x) := inferInstance
    Qo ℝ ∞ (fun t => (F.metric t).inner x) (Ico a b) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qg (Qa (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qa (𝓡 n) x) := inferInstance
  let : FiniteDimensional ℝ (Qa (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) x
  intro t ht
  exact fTq fun v => fTq fun w =>
    F.dQ6 ht x v w
def evp (F : bY n M (Ico a b)) (x : M) (t : ℝ) :
    Qa (𝓡 n) x →L[ℝ] Qa (𝓡 n) x →L[ℝ] ℝ :=
  cmG F x t
theorem pgG (F : bY n M (Ico a b)) (x : M)
    {t : ℝ} (ht : t ∈ Ico a b) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    letI : Qg (Qa (𝓡 n) x) := inferInstance
    letI : Qi ℝ (Qa (𝓡 n) x) := inferInstance
    Qw (fun s => (F.metric s).inner x)
      ((-2 : ℝ) • evp F x t) (Ico a b) t := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qg (Qa (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qa (𝓡 n) x) := inferInstance
  let : Qg (Qa (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (Qa (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  have hd := ((lGo F x t ht).differentiableWithinAt
    (by simp)).hasDerivWithinAt
  simpa only [evp, cmG, smul_smul, show (-2 : ℝ) * -(1 / 2) = 1 by norm_num,
    one_smul] using hd
theorem lGp (F : bY n M (Ico a b)) (x : M)
    {t : ℝ} (ht : t ∈ Ico a b) (v w : Qa (𝓡 n) x) :
    evp F x t v w = (F.connection t).e4 x v w := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qg (Qa (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qa (𝓡 n) x) := inferInstance
  have hd := ((pgG F x ht).clm_apply
    (hasDerivWithinAt_const t (Ico a b) v)).clm_apply
      (hasDerivWithinAt_const t (Ico a b) w)
  have heq := (uniqueDiffOn_Ico a b t ht).eq_deriv (Ico a b) hd (F.equation t ht x v w)
  simp only [smul_apply, map_zero, smul_eq_mul, add_zero] at heq
  linarith
theorem wkS (F : bY n M (Ico a b)) (x : M)
    {t : ℝ} (ht : t ∈ Ico a b) (v w : Qa (𝓡 n) x) :
    evp F x t v w = evp F x t w v := by
  have heq := (uniqueDiffOn_Ico a b t ht).eq_deriv (Ico a b) (F.equation t ht x v w)
    (by simpa only [(F.metric _).symm] using F.equation t ht x w v)
  rw [lGp F x ht, lGp F x ht]
  linarith
theorem lGq (F : bY n M (Ico a b)) (x : M)
    (t : ℝ) (v w : Qa (𝓡 n) x) :
    (F.metric t).inner x (bC2 F x t v) w = evp F x t v w := by
  exact congrArg (fun f : Qa (𝓡 n) x →L[ℝ] ℝ => f w)
    (((F.metric t).akx x).self_apply_inverse (evp F x t v))
theorem wkT (F : bY n M (Ico a b)) (x : M)
    {t : ℝ} (ht : t ∈ Ico a b) (v w : Qa (𝓡 n) x) :
    (F.metric t).inner x v (bC2 F x t w) = evp F x t v w := by
  rw [(F.metric t).symm, lGq, wkS F x ht]
theorem wkU (F : bY n M (Ico a b)) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    letI : Qg (Qa (𝓡 n) x) := inferInstance
    letI : Qi ℝ (Qa (𝓡 n) x) := inferInstance
    Qo ℝ ∞ (evp F x) (Ico a b) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qg (Qa (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qa (𝓡 n) x) := inferInstance
  let : Qg (Qa (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (Qa (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  exact ((lGo F x).derivWithin (uniqueDiffOn_Ico a b) (by simp)).const_smul _
theorem pgH (F : bY n M (Ico a b)) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    letI : Qg (Qa (𝓡 n) x) := inferInstance
    letI : Qi ℝ (Qa (𝓡 n) x) := inferInstance
    Qo ℝ ∞ (bC2 F x) (Ico a b) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qg (Qa (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qa (𝓡 n) x) := inferInstance
  let : Qg (Qa (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (Qa (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qa (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) x
  intro t ht
  have hi := ((F.metric t).akx x).contDiffAt_map_inverse.comp_contDiffWithinAt t
    (lGo F x t ht)
  exact hi.clm_comp (wkU F x t ht)
end PoincareMT.bY.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
omit [Qe (𝓡 n) ∞ M] in
private lemma dA7
    {E G : Type*} [Qg E] [Qi ℝ E]
    [Qg G] [Qi ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ × M → E →L[ℝ] G} {S : Set (ℝ × M)} {p : ℝ × M}
    (hf : ∀ v, Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, G) ∞
      (fun q => f q v) S p) :
    Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] G) ∞ f S p := by
  let d := Module.finrank ℝ E
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt p
    (contMDiffWithinAt_pi_space.mpr fun i => hf _)
private lemma lyr
    {J : Set ℝ} {f : ℝ × M → ℝ} {t : ℝ} {x : M} (ht : t ∈ J)
    (hJ : UniqueDiffOn ℝ J)
    (hf : Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f
      (J ×ˢ univ) (t, x)) :
    Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => derivWithin (fun s => f (s, p.2)) J p.1)
      (J ×ˢ univ) (t, x) := by
  have hc : Qt ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × ℝ => f (p.2, p.1.2))
      ((J ×ˢ univ) ×ˢ J) ((t, x), t) := by
    exact hf.comp_of_eq (contMDiffWithinAt_snd.prodMk
      (contMDiffWithinAt_snd.comp _ contMDiffWithinAt_fst (fun _ _ => mem_univ _)))
      (fun p hp => ⟨hp.2, mem_univ _⟩) rfl
  have hd := hc.mfderivWithin (f := fun p s => f (s, p.2))
    (g := Prod.fst) contMDiffWithinAt_fst
    (show (t, x) ∈ J ×ˢ (univ : Set M) from ⟨ht, mem_univ _⟩)
    (fun p hp => hp.1) (m := ∞) (by simp) hJ.uniqueMDiffOn
  have h := hd.clm_apply (contMDiffWithinAt_const (c := (1 : ℝ)))
  convert h using 1
  funext p
  rw [inTangentCoordinates_model_space]
  simp only [mfderivWithin_eq_fderivWithin, derivWithin]
theorem jGL
    (F : bY n M (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b) {x : M}
    {X Y : (y : M) → Qa (𝓡 n) y}
    (hX : Qq (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qq (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Y) x) :
    Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).e4 p.2 (X p.2) (Y p.2))
      (Ico a b ×ˢ univ) (t, x) := by
  have h := lyr ht (uniqueDiffOn_Ico a b)
    (F.fQX ht hX hY)
  apply (h.div_const (-2 : ℝ)).congr_of_eventuallyEq_of_mem
    (hx := show (t, x) ∈ Ico a b ×ˢ (univ : Set M) from ⟨ht, mem_univ _⟩)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [(F.equation p.1 hp.1 p.2 (X p.2) (Y p.2)).derivWithin
    (uniqueDiffOn_Ico a b p.1 hp.1)]
  ring
theorem lys
    (F : bY n M (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b) (x : M) :
    Qt (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n)) ∞
      (fun p : ℝ × M => ContinuousLinearMap.inCoordinates
        (Qb ℝ (Fin n)) (Qa (𝓡 n))
        (Qb ℝ (Fin n)) (Qa (𝓡 n))
        x p.2 x p.2 (bC2 F p.2 p.1))
      (Ico a b ×ˢ univ) (t, x) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let E := Qb ℝ (Fin n)
  let V := Qa (𝓡 n) (M := M)
  let e := trivializationAt E V x
  let e' := trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x
  let G (p : ℝ × M) := ContinuousLinearMap.inCoordinates E V (E →L[ℝ] ℝ)
    (fun y => V y →L[ℝ] ℝ) x p.2 x p.2 ((F.metric p.1).inner p.2)
  let R (p : ℝ × M) := ContinuousLinearMap.inCoordinates E V (E →L[ℝ] ℝ)
    (fun y => V y →L[ℝ] ℝ) x p.2 x p.2 (cmG F p.2 p.1)
  have hG : Qt (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ G (Ico a b ×ˢ univ) (t, x) :=
    (contMDiffWithinAt_hom_bundle _).mp (F.smooth (t, x) ⟨ht, mem_univ _⟩) |>.2
  have hR : Qt (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ R (Ico a b ×ˢ univ) (t, x) := by
    apply dA7
    intro v
    apply dA7
    intro w
    have aaL (z : E) : Qq (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun y => TotalSpace.mk' E y (e.symmL ℝ y z)) x := by
      have hz : Qq (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
          (fun y => TotalSpace.mk' E y z) x := by
        rw [contMDiffAt_totalSpace]
        exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := z)⟩
      exact (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞)
        (FiberBundle.mem_baseSet_trivializationAt E V x)).clm_bundle_apply hz
    have h := jGL F ht (aaL v) (aaL w)
    apply h.congr_of_eventuallyEq_of_mem (hx := ⟨ht, mem_univ x⟩)
    have he' : ∀ᶠ p : ℝ × M in 𝓝[Ico a b ×ˢ univ] (t, x),
        p.2 ∈ e'.baseSet :=
      continuousAt_snd.continuousWithinAt.eventually
        (e'.open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
            (fun y => V y →L[ℝ] ℝ) x))
    filter_upwards [he', self_mem_nhdsWithin] with p hp hpJ
    dsimp only [R]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
    change (ContinuousLinearMap.inCoordinates E V ℝ (fun _ : M => ℝ)
      x p.2 x p.2 (cmG F p.2 p.1 (e.symmL ℝ p.2 v))) w = _
    have lyt : trivializationAt ℝ (fun _ : M => ℝ) x =
        Bundle.Trivial.trivialization M ℝ := rfl
    simp only [ContinuousLinearMap.inCoordinates, lyt,
      ContinuousLinearMap.comp_apply, Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_apply]
    exact fQV F p.2 hpJ.1 _ _
  have apS (p : ℝ × M) (hp : p.2 ∈ e.baseSet) (hp' : p.2 ∈ e'.baseSet) :
      (G p).IsInvertible := by
    dsimp only [G]
    rw [ContinuousLinearMap.inCoordinates_eq hp hp']
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (((F.metric p.1).akx p.2).comp ContinuousLinearMap.isInvertible_equiv)
  have hinv := (apS (t, x) (FiberBundle.mem_baseSet_trivializationAt E V x)
    (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
      (fun y => V y →L[ℝ] ℝ) x)).contDiffAt_map_inverse (n := ∞)
  have h := (hinv.contMDiffAt.comp_contMDiffWithinAt (t, x) hG).clm_comp hR
  apply h.congr_of_eventuallyEq_of_mem (hx := ⟨ht, mem_univ x⟩)
  have he : ∀ᶠ p : ℝ × M in 𝓝[Ico a b ×ˢ univ] (t, x),
      p.2 ∈ e.baseSet ∧ p.2 ∈ e'.baseSet := by
    apply (continuousAt_snd : ContinuousAt (Prod.snd : ℝ × M → M) (t, x)).continuousWithinAt.eventually
      (p := fun y => y ∈ e.baseSet ∧ y ∈ e'.baseSet)
    exact inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E V x))
      (e'.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
        (fun y => V y →L[ℝ] ℝ) x))
  filter_upwards [he] with p hp
  apply ContinuousLinearMap.ext
  intro v
  symm
  apply (apS p hp.1 hp.2).inverse_apply_eq.mpr
  symm
  dsimp only [G, R]
  rw [ContinuousLinearMap.inCoordinates_eq hp.1 hp.2,
    ContinuousLinearMap.inCoordinates_eq hp.1 hp.1,
    ContinuousLinearMap.inCoordinates_eq hp.1 hp.2]
  change (e'.continuousLinearEquivAt ℝ p.2 hp.2)
    ((F.metric p.1).inner p.2
      ((e.continuousLinearEquivAt ℝ p.2 hp.1).symm
        ((e.continuousLinearEquivAt ℝ p.2 hp.1)
          (((F.metric p.1).inner p.2).inverse
            (cmG F p.2 p.1 ((e.continuousLinearEquivAt ℝ p.2 hp.1).symm v)))))) =
      (e'.continuousLinearEquivAt ℝ p.2 hp.2)
        (cmG F p.2 p.1 ((e.continuousLinearEquivAt ℝ p.2 hp.1).symm v))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [((F.metric p.1).akx p.2).self_apply_inverse]
theorem ij4
    (F : bY n M (Ico a b)) :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk'
        (Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n))
        (E := fun y : M => Qa (𝓡 n) y →L[ℝ] Qa (𝓡 n) y)
        p.2 (bC2 F p.2 p.1)) (Ico a b ×ˢ univ) := by
  intro p hp
  rw [contMDiffWithinAt_hom_bundle]
  exact ⟨contMDiffWithinAt_snd,
    lys F hp.1 p.2⟩
end PoincareMT.bY.Frame
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def idA (l8 : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
    ∀ C : ℝ, 0 < C → ∀ A : ℝ, 0 ≤ A →
      ∃ D₀ D : ℝ, 0 < D₀ ∧ 0 < D ∧
        ∀ F : uO.{u},
          dnj F →
          ∀ t, t ∈ F.interval → ∀ x : (F.slice t).carrier,
            D₀ ≤ F.scalar ⟨t, x⟩ →
            cIf F epsilon C
              (4 * F.scalar ⟨t, x⟩) t →
            esL F A D t x
def jA4 (l8 : ℝ) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
    ∀ C : ℝ, 0 < C → ∀ A : ℝ, 0 ≤ A →
      ∃ D₀ D : ℝ, 0 < D₀ ∧ 0 < D ∧
        ∀ F : uO.{u},
          dnj F →
          ∀ t, t ∈ F.interval → ∀ x : (F.slice t).carrier,
            D₀ ≤ F.scalar ⟨t, x⟩ →
            c0I F epsilon C t x →
            esL F A D t x
structure esw : Prop where
  bounds : ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
    idA.{u} l8 ∧ jA4.{u} l8
namespace esw
end esw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
  {T : ayA K} {C : Type v} [Qc C]
  [Qd (Qb ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {e : aFv F T C}
structure c0J (D : arj F S)
    (G : aX3 e) (c : a82 G.metric) : Prop where
  cH7 : ∀ t : T.Point,
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (aFR e S t)
  gxh : ∀ (t : T.Point) (x : C) (u : Qa (𝓡 n) x),
    (S t.val).aoE (aFR e S t x)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u) =
        G.abS t x u
  dnl : ∀ (t : T.Point) (x : C) (u v : Qa (𝓡 n) x),
    (S t.val).abN.inner (aFR e S t x)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x v) =
        (G.metric t.val).inner x u v
  lky : Qs (gI n)
    ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
    (fun p : T.Point × C ↦ Bundle.TotalSpace.mk' (Qb ℝ (Fin n))
      (E := (Qa (𝓡 n) : C → Type _)) p.2 (aRh G p.1 p.2))
  lkz : ∀ (t : T.Point) (x : C),
    mfderiv (gI n) (gI n) e.tol9 (t, x)
      (T.apD t, aRh G t x) =
        F.ajt (e.tol9 (t, x))
  clW : ∀ (t : T.Point) (x : C) (a : ℝ) (u : Qa (𝓡 n) x),
    F.aou (e.tol9 (t, x))
      (mfderiv (gI n) (gI n) e.tol9 (t, x)
        (a • T.apD t, u)) =
      G.abS t x (u - a • aRh G t x)
  oNy : ∀ (t : T.Point) (x : C) (u v : Qa (𝓡 n) x),
    Qw (fun s ↦ (G.metric s).inner x u v)
      (byf F (e.tol9 (t, x))
        (G.abS t x u) (G.abS t x v) -
          esM (G.metric t.val) (c t.val)
            (aRh G t) x u v) K.domain t.val
  dNA : ∀ (t : T.Point) (x : C) (u v w z : Qa (𝓡 n) x),
    (c t.val).jW x u v w z =
      byg D (e.tol9 (t, x))
        (G.abS t x u) (G.abS t x v)
        (G.abS t x w) (G.abS t x z)
  b86 : ∀ (t : T.Point) (x : C) (u v : Qa (𝓡 n) x),
    (c t.val).e4 x u v = arB D (e.tol9 (t, x))
      (G.abS t x u) (G.abS t x v)
  scalar_eq : ∀ (t : T.Point) (x : C),
    (c t.val).aF x = afA D (e.tol9 (t, x))
  bEU : ∀ (t : T.Point) (x : C),
    (c t.val).iQ x = bfH D (e.tol9 (t, x))
  ic1 : ∀ (V : as6 F) (O : Set F.Point),
    IsOpen O → aBV F V O →
    ∀ (t : T.Point) (x : C), e.tol9 (t, x) ∈ O →
    ∀ u : Qa (𝓡 n) x,
      aUw D V (e.tol9 (t, x))
        (G.abS t x u) =
      G.abS t x ((c t.val).connection (aQw G V t) x u)
  fNm : ∀ (V : as6 F) (O : Set F.Point),
    IsOpen O → aBV F V O →
    ∀ (t : T.Point) (x : C), e.tol9 (t, x) ∈ O →
    ∀ (a : ℝ) (u : Qa (𝓡 n) x),
      aYW D V (e.tol9 (t, x))
        (mfderiv (gI n) (gI n) e.tol9 (t, x)
          (a • T.apD t, u)) =
      G.abS t x
        (a • eOM G V t x +
          (c t.val).connection (aQw G V t) x u -
            a • (c t.val).connection (aRh G t) x
              (aQw G V t x))
  equation_iff : esN D (Set.range e.tol9) ↔
    jAu G c
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qd (Qb ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
namespace aFv
theorem oNO (e : aFv F T C) (t : T.Point) :
    Topology.IsEmbedding (fun x : C ↦ e.tol9 (t, x)) :=
  e.embedding.comp (isEmbedding_prodMkRight t)
theorem u4E (e : aFv F T C) : T2Space C := by
  obtain ⟨t, ht⟩ := K.nontrivial.nonempty
  exact (e.oNO ⟨t, ht⟩).t2Space
theorem u4F (e : aFv F T C) :
    SecondCountableTopology C := by
  obtain ⟨t, ht⟩ := K.nontrivial.nonempty
  exact (e.oNO ⟨t, ht⟩).secondCountableTopology
end aFv
theorem ao8.jAz
    (h : ao8.{v} n) {e : aFv F T C}
    (G : aX3 e) : Nonempty (a82 G.metric) := by
  classical
  let : T2Space C := e.u4E
  let : SecondCountableTopology C := e.u4F
  exact ⟨fun t ↦ (h.jAA C (G.metric t)).some⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Set
universe u v
namespace PoincareMT.aFv
noncomputable section
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qd (Qb ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
def aOU (e : aFv F T C) (t : ℝ) : RiemannianMetric n C :=
  e.lkH (T.aD4 t)
theorem u4W (e : aFv F T C) :
    RiemannianMetric.ahF e.aOU K.domain := by
  have hp : Qf (𝓘(ℝ).prod (𝓡 n)) (gI n) ∞
      (fun p : ℝ × C => (T.aD4 p.1, p.2)) (K.domain ×ˢ univ) :=
    (T.dBt.comp contMDiffOn_fst (fun _ hp => hp.1)).prodMk
      contMDiffOn_snd
  exact e.u4X.comp_contMDiffOn hp
def geometry (e : aFv F T C) : aX3 e where
  metric := e.aOU
  smooth := e.u4W
  abS := e.abS
  abS_eq := e.u4Y
  ahN := by
    intro t x v w
    change (e.lkH (T.aD4 t)).inner x v w = _
    rw [T.eOO]
    exact e.u4V t x v w
end
end PoincareMT.aFv
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qu M] [Jc M] [T3Space M]
theorem auP (g : RiemannianMetric n M) :
    m7 g = g.e6 :=
  gxw g
theorem idi (g : RiemannianMetric n M)
    {s : Set M} (hs : Qx s) : m7 g s < ⊤ := by
  rw [auP]
  exact g.cy3 hs
theorem jAV (g : RiemannianMetric n M)
    (x : M) (r : ℝ) (hcompact : Qx (closure (g.ball x r))) :
    m7 g (g.ball x r) < ⊤ :=
  (measure_mono subset_closure).trans_lt
    (idi g hcompact)
theorem oOM (g : RiemannianMetric n M)
    (x : M) {r : ℝ} (hr : 0 < r) : 0 < m7 g (g.ball x r) := by
  rw [auP]
  exact g.d4J x hr
theorem u6T
    {N : Type v} [Qc N]
    [Qd (Qb ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    [Qu N] [Jc N] [T3Space N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {f : M → N} {U s : Set M} (hU : IsOpen U) (hs : Qx s) (hsU : s ⊆ U)
    (hf : Qf (𝓡 n) (𝓡 n) 1 f U) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ w : Qa (𝓡 n) x,
      h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x w) ≤ C * g.cV x w) :
    m7 h (f '' s) ≤
      ENNReal.ofReal C ^ n * m7 g s := by
  simpa only [auP] using
    g.g6Y h hU hs hsU hf hC hbound
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vFr (j : G.jN.index)
    (t : (G.oZ.interval (G.jN.interval j)).Point)
    (q : G.jN.wA j) :
    Qr ℝ ∞
      (fun y => Proofs.M11.bTp (G.jN.metric j).metric q (t.val, y))
      q.val := by
  have hm := Proofs.M11.dCs (G.jN.metric j).metric
    (G.jN.interval j).domain (G.jN.metric j).smooth q
  have h : Qo ℝ ∞
      (fun y => Proofs.M11.bTp (G.jN.metric j).metric q (t.val, y))
      (G.jN.wA j : Set _) := by
    apply hm.comp (contDiffOn_const.prodMk contDiffOn_id)
    intro y hy
    refine ⟨t.property, ?_⟩
    change y ∈ (chartAt (Qb ℝ (Fin n)) q).target
    rw [(G.jN.wA j).dov]
    exact hy
  exact (h q.val q.property).contDiffAt ((G.jN.wA j).isOpen.mem_nhds q.property)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {P : Type v} [Qg P] [Qi ℝ P]
  (f : ℝ × P → G.Point) (j : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j) (χ : ℝ → ℝ) (d : P → Qb ℝ (Fin n))
noncomputable def fQz (z : ℝ × P) : G.Point :=
  (G.jN.cylinder j).tol9 ((lift (f z)).1,
    (G.jN.wA j).bCZ (lift (f z)).2 (χ z.1 • d z.2))
noncomputable def dbO (z : ℝ × P) : G.Point := by
  classical
  exact if z.1 ∈ tsupport χ then fQz f j lift χ d z else f z
omit [Qg P] [Qi ℝ P] in
theorem gAm {z : ℝ × P}
    (hz : (G.jN.cylinder j).tol9 (lift (f z)) = f z) :
    dbO f j lift χ d z = fQz f j lift χ d z := by
  by_cases hs : z.1 ∈ tsupport χ
  · simp only [dbO, if_pos hs]
  · simp only [dbO, if_neg hs, fQz,
      image_eq_zero_of_notMem_tsupport hs, zero_smul,
      TopologicalSpace.Opens.cIL, Prod.mk.eta, hz]
theorem oZx {C : Set ℝ} {U : Set P} {V : Set G.Point}
    (hf : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) (gI n) ∞ f (C ×ˢ U))
    (hV : IsOpen V) (hlift : Qf (gI n) (gI n) ∞ lift V)
    (hright : ∀ q ∈ V, (G.jN.cylinder j).tol9 (lift q) = q)
    (hχ : ContDiff ℝ ∞ χ) (hd : Qo ℝ ∞ d U)
    (hsrc : ∀ z ∈ C ×ˢ U, z.1 ∈ tsupport χ → f z ∈ V)
    (hshift : ∀ z ∈ C ×ˢ U, z.1 ∈ tsupport χ →
      (lift (f z)).2.val + χ z.1 • d z.2 ∈ G.jN.wA j) :
    Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) (gI n) ∞
      (dbO f j lift χ d) (C ×ˢ U) := by
  intro z hz
  by_cases hs : z.1 ∈ tsupport χ
  · have hzV := hsrc z hz hs
    have hL := ((hlift _ hzV).contMDiffAt (hV.mem_nhds hzV)).comp_contMDiffWithinAt z (hf z hz)
    have hd' : Qt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P)))
        (𝓘(ℝ, Qb ℝ (Fin n))) ∞ (fun w : ℝ × P => χ w.1 • d w.2) (C ×ˢ U) z :=
      (hχ.contMDiff.contMDiffAt.comp_contMDiffWithinAt z contMDiffWithinAt_fst).smul
        ((hd.contMDiffOn z.2 hz.2).comp z contMDiffWithinAt_snd (fun _ hw => hw.2))
    have hS := (((G.jN.wA j).dCp _ (hshift z hz hs)).contMDiffAt
      ((G.jN.wA j).d84.mem_nhds
        (hshift z hz hs))).comp_contMDiffWithinAt z (hL.snd.prodMk hd')
    have hG := (G.jN.cylinder j).smooth.contMDiffAt.comp_contMDiffWithinAt z
      (hL.fst.prodMk hS)
    have heq : dbO f j lift χ d
        =ᶠ[𝓝[C ×ˢ U] z] fQz f j lift χ d := by
      filter_upwards [(hf z hz).continuousWithinAt.preimage_mem_nhdsWithin
        (hV.mem_nhds hzV)] with w hw
      exact gAm f j lift χ d (hright _ hw)
    exact hG.congr_of_eventuallyEq heq
      (gAm f j lift χ d (hright _ hzV))
  · have heq : dbO f j lift χ d =ᶠ[𝓝 z] f := by
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds hs]
        with w hw
      simp only [dbO, if_neg hw]
    exact (hf z hz).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
variable {G : wN n X time I}
def nU (τ₁ τ₂ : ℝ) : Set ℝ :=
  Set.Icc (Real.sqrt τ₁) (Real.sqrt τ₂)
structure ahK
    (G : wN n X time I)
    (γ : ℝ → G.Point) (J : Set ℝ)
    (Y : ∀ s, G.Horizontal (γ s)) where
  extension : ℝ → as6 G.e9
  domain : Set G.Point
  aHN : IsOpen domain
  arY : ∀ s ∈ J, γ s ∈ domain
  wA_smooth : ∀ r, aBV G.e9 (extension r) domain
  aoa : ∃ U : Set (ℝ × G.Point), IsOpen U ∧
    (∀ s ∈ J, (s, γ s) ∈ U) ∧
    Qf ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun z : ℝ × G.Point =>
        Bundle.TotalSpace.mk' (Qb ℝ (Fin n))
          (E := G.e9.Horizontal) z.2 (extension z.1 z.2)) U
  agrees : ∀ s ∈ J, extension s (γ s) = Y s
  b5X : ∀ s ∈ J, ∃ d : G.Horizontal (γ s),
    Qj (fun r : ℝ => extension r (γ s)) d s
noncomputable def as7
    (G : wN n X time I)
    (γ : ℝ → G.Point) (J : Set ℝ)
    (Y : ∀ s, G.Horizontal (γ s))
    (E : ahK G γ J Y) (s : ℝ) : G.Horizontal (γ s) :=
  deriv (fun r : ℝ => E.extension r (γ s)) s +
    aYW G.wC (E.extension s) (γ s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ))
noncomputable def aKR
    (G : wN n X time I)
    (p : G.Point) : Qa (gI n) p →L[ℝ] ℝ :=
  mvfderiv (gI n) (fun q : G.Point =>
    afA G.wC q) p
noncomputable def cRR
    (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y)
    (E : ahK G p.curve (Set.Ioo τ₁ τ₂) p.zP)
    (τ : ℝ) (W : G.Horizontal (p.curve τ)) : ℝ :=
  G.e9.q8.inner (p.curve τ)
      (as7 G p.curve (Set.Ioo τ₁ τ₂)
        p.zP E τ) W -
    (1 / 2 : ℝ) * aKR G (p.curve τ) W.val +
    (1 / (2 * τ) : ℝ) * G.e9.q8.inner (p.curve τ)
      (p.zP τ) W +
    2 * arB G.wC (p.curve τ) (p.zP τ) W
def b6c
    (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y)
    (E : ahK G p.curve (Set.Ioo τ₁ τ₂) p.zP) : Prop :=
  ∀ τ ∈ Set.Ioo τ₁ τ₂, ∀ W : G.Horizontal (p.curve τ), cRR G p E τ W = 0
structure agU
    (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y) where
  curve : ℝ → G.Point
  domain : Set ℝ
  adn : nU τ₁ τ₂ ⊆ domain
  smooth : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ curve domain
  agrees : ∀ s ∈ nU τ₁ τ₂, curve s = p.curve (s ^ 2)
  ay6 : ∀ s ∈ nU τ₁ τ₂,
    G.e9.rW (curve s) = T - s ^ 2
  zP : ∀ s, G.Horizontal (curve s)
  doh : ∀ s (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)),
    zP s =
      (agrees s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).symm ▸
        ((2 * s) • p.zP (s ^ 2))
  a5B : ∀ s ∈ nU τ₁ τ₂,
    mfderivWithin (𝓘(ℝ, ℝ)) (gI n) curve
      (nU τ₁ τ₂) s (1 : ℝ) =
      -(2 * s) • G.e9.ajt (curve s) + (zP s).val
noncomputable def cAy
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    (R : agU G p) (s : ℝ) : G.Horizontal (R.curve s) :=
  R.zP s
noncomputable def aCy
    (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    (R : agU G p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP)
    (s : ℝ) (W : G.Horizontal (R.curve s)) : ℝ :=
  G.e9.q8.inner (R.curve s)
      (as7 G R.curve
        (nU τ₁ τ₂) R.zP E s) W -
    2 * s ^ 2 * aKR G (R.curve s) W.val +
    4 * s * arB G.wC (R.curve s)
      (cAy R s) W
noncomputable def cA0
    (G : wN n X time I)
    (p : G.Point) (U V W : G.Horizontal p) : ℝ :=
  let t := G.e9.rW p
  let x := aOx G.slices p
  let j := (G.slices t).aoE x
  (G.wC.at1 t).j7
    (G.wC.at1 t).v9 x ![
      j.symm U, j.symm V, j.symm W]
noncomputable def dRX
    (G : wN n X time I)
    (p : G.Point) (U V W : G.Horizontal p) : ℝ :=
  cA0 G p U V W +
    cA0 G p V U W -
    cA0 G p W U V
noncomputable def dRY
    (G : wN n X time I)
    (p : G.Point) (U V : G.Horizontal p) : ℝ :=
  let t := G.e9.rW p
  let x := aOx G.slices p
  let j := (G.slices t).aoE x
  aO.k8 (G.wC.at1 t)
    (G.wC.at1 t).aF x (j.symm U) (j.symm V)
structure cbg
    (G : wN n X time I)
    (γ : ℝ → G.Point) (J : Set ℝ) where
  field : ∀ s, G.Horizontal (γ s)
  extension : ahK G γ J field
  bCX : ahK G γ J
    (fun s => as7 G γ J field extension s)
noncomputable def bjg
    {γ : ℝ → G.Point} {J : Set ℝ}
    (Q : cbg G γ J) (s : ℝ) : G.Horizontal (γ s) :=
  as7 G γ J Q.field Q.extension s
noncomputable def gzy
    {γ : ℝ → G.Point} {J : Set ℝ}
    (Q : cbg G γ J) (s : ℝ) : G.Horizontal (γ s) :=
  as7 G γ J
    (fun r => bjg Q r) Q.bCX s
noncomputable def bAC
    (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    (R : agU G p)
    (Q : cbg G R.curve (nU τ₁ τ₂))
    (s : ℝ) (W : G.Horizontal (R.curve s)) : ℝ :=
  let q := R.curve s
  let A := cAy R s
  let Y := Q.field s
  let DY := bjg Q s
  G.e9.q8.inner q (gzy Q s) W +
    byg G.wC q Y A W A -
    2 * s * dRX G q A Y W -
    2 * s ^ 2 * dRY G q Y W +
    4 * s * cA0 G q Y A W +
    4 * s * arB G.wC q DY W
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
theorem jEX (p : zH G T τ₁ τ₂ x y) :
    ag5 G p ∈ c0P G T τ₁ τ₂ x y :=
  ⟨p, rfl⟩
theorem o1D (p : zH G T τ₁ τ₂ x y)
    (hp : ajV p) :
    IsLeast (c0P G T τ₁ τ₂ x y) (ag5 G p) := by
  refine ⟨jEX p, ?_⟩
  rintro a ⟨q, rfl⟩
  exact hp q
theorem gzB (p : zH G T τ₁ τ₂ x y)
    (hp : ajV p) : btD G T τ₁ τ₂ x y := by
  have asM := o1D p hp
  exact ⟨⟨_, asM.1⟩, ⟨_, asM.2⟩⟩
theorem dol (p : zH G T τ₁ τ₂ x y)
    (hp : ajV p) :
    ag5 G p = aMx G T τ₁ τ₂ x y :=
  (o1D p hp).csInf_eq.symm
theorem fP0 (h : btD G T τ₁ τ₂ x y)
    (p : zH G T τ₁ τ₂ x y) :
    aMx G T τ₁ τ₂ x y ≤ ag5 G p :=
  csInf_le h.2 (jEX p)
theorem o1E
    (h : btD G T τ₁ τ₂ x y)
    (p : zH G T τ₁ τ₂ x y) :
    ajV p ↔
      ag5 G p = aMx G T τ₁ τ₂ x y := by
  refine ⟨dol p, ?_⟩
  intro hp q
  rw [hp]
  exact fP0 h q
theorem gzH (p : zH G T τ₁ τ₂ x y)
    (hp : ajV p) :
    aQx G T τ₁ τ₂ x y =
      ag5 G p / (2 * Real.sqrt τ₂) := by
  rw [aQx, ← dol p hp]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
noncomputable def dCj (F : ald n X time I)
    (q : F.Point) : Qa (gI n) q →L[ℝ]
      Qa (gI n) q →L[ℝ] ℝ := by
  let : Bundle.RiemannianBundle F.Horizontal := ⟨F.q8.toRiemannianMetric⟩
  let : Qg (Qa (gI n) q) :=
    inferInstanceAs (Qg (ahC n))
  let : Qi ℝ (Qa (gI n) q) :=
    inferInstanceAs (Qi ℝ (ahC n))
  let dt : Qa (gI n) q →L[ℝ] ℝ :=
    mfderiv (gI n) 𝓘(ℝ) F.rW q
  let B : F.Horizontal q →L[ℝ] F.Horizontal q →L[ℝ] ℝ := F.q8.inner q
  let L : Qa (gI n) q →L[ℝ] F.Horizontal q := F.aou q
  exact B.bilinearComp L L + dt.smulRight dt
theorem lt7 (F : ald n X time I)
    (q : F.Point) (v w : Qa (gI n) q) :
    dCj F q v w =
      F.q8.inner q (F.aou q v) (F.aou q w) +
        (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW q v) *
          (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW q w) := rfl
theorem oXW (F : ald n X time I)
    (q : F.Point) (v : Qa (gI n) q) (hv : v ≠ 0) :
    0 < dCj F q v v := by
  let dt : Qa (gI n) q →L[ℝ] ℝ :=
    mfderiv (gI n) 𝓘(ℝ) F.rW q
  change 0 < F.q8.inner q (F.aou q v)
      (F.aou q v) + dt v * dt v
  by_cases hV : F.aou q v = 0
  · have ht : dt v ≠ 0 := by
      intro ht
      apply hv
      have h := F.eON q v
      change v = dt v • F.ajt q + (F.aou q v).val at h
      simpa only [ht, zero_smul, hV, Submodule.coe_zero, zero_add] using h
    simp only [hV, map_zero, zero_add]
    exact mul_self_pos.mpr ht
  · exact add_pos_of_pos_of_nonneg (F.q8.pos q _ hV) (mul_self_nonneg _)
theorem vxX (F : ald n X time I) :
    Qs (gI n)
      ((gI n).prod
        𝓘(ℝ, ahC n →L[ℝ] ahC n →L[ℝ] ℝ)) ∞
      (fun q : F.Point => TotalSpace.mk'
        (ahC n →L[ℝ] ahC n →L[ℝ] ℝ)
        (E := fun q : F.Point => Qa (gI n) q →L[ℝ]
          Qa (gI n) q →L[ℝ] ℝ) q (dCj F q)) := by
  let : Qi ℝ ℝ := NormedField.toNormedSpace
  have ht : Qs (gI n) 𝓘(ℝ) ∞ F.rW := F.bdJ
  have hp : Qs ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun v : Jf (gI n) F.Point =>
        TotalSpace.mk' (Qb ℝ (Fin n)) (E := F.Horizontal) v.proj
          (F.aou v.proj v.2)) := F.b5W
  have hdt : Qs ((gI n).prod 𝓘(ℝ, ahC n))
      𝓘(ℝ) ∞ (fun v : Jf (gI n) F.Point =>
        mfderiv (gI n) 𝓘(ℝ) F.rW v.proj v.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp
      (ht.contMDiff_tangentMap (m := ∞) (by simp))
  intro q
  rw [← contMDiffWithinAt_univ]
  apply Proofs.M11.jEV
    (IB := gI n) (J := gI n)
    (F := ahC n)
    (E := (Qa (gI n) : F.Point → Type _))
    (b := id) (g := dCj F) contMDiffWithinAt_id
  intro v w
  have hv := Proofs.M11.fPV (IB := gI n)
    (E := (Qa (gI n) : F.Point → Type _)) q v
  have hw := Proofs.M11.fPV (IB := gI n)
    (E := (Qa (gI n) : F.Point → Type _)) q w
  have hV := hp.contMDiffAt.comp q hv
  have hW := hp.contMDiffAt.comp q hw
  have hpair : Qq (gI n) ((gI n).prod 𝓘(ℝ)) ∞
      (fun z : F.Point => TotalSpace.mk' ℝ (E := Bundle.Trivial F.Point ℝ) z
        (F.q8.inner z
          (F.aou z
            ((trivializationAt (ahC n)
              (Qa (gI n)) q).symmL ℝ z v))
          (F.aou z
            ((trivializationAt (ahC n)
              (Qa (gI n)) q).symmL ℝ z w)))) q :=
    F.q8.contMDiff.contMDiffAt.clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial F.Point ℝ) hV hW
  have d7 := (Bundle.contMDiffAt_totalSpace.mp hpair).2
  have htime := (hdt.contMDiffAt.comp q hv).mul (hdt.contMDiffAt.comp q hw)
  apply (d7.add htime).contMDiffWithinAt.congr_of_eventuallyEq
  · exact Filter.Eventually.of_forall (fun _ => rfl)
  · rfl
noncomputable def bCY (F : ald n X time I) :
    Bundle.ContMDiffRiemannianMetric (B := F.Point) (gI n) ∞
      (ahC n) (Qa (gI n) : F.Point → Type _) where
  inner := dCj F
  symm q v w := by
    simp only [lt7]
    rw [F.q8.symm q (F.aou q v), mul_comm]
  pos := oXW F
  isVonNBounded q := by
    let : Qg (Qa (gI n) q) :=
      inferInstanceAs (Qg (ahC n))
    let : Qi ℝ (Qa (gI n) q) :=
      inferInstanceAs (Qi ℝ (ahC n))
    let : FiniteDimensional ℝ (Qa (gI n) q) :=
      inferInstanceAs (FiniteDimensional ℝ (ahC n))
    exact Proofs.M11.iie
      (dCj F q) (oXW F q)
  contMDiff := vxX F
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} (G : wN n X time I)
theorem cbj (p : G.Point) :
    ∃ (b : G.jN.index) (U : Set G.Point)
      (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b),
      IsOpen U ∧ p ∈ U ∧
      Qf (gI n) (gI n) ∞ lift U ∧
      (∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q) ∧
      (∀ q ∈ U, (lift q).1.val = G.e9.rW q) := by
  obtain ⟨b, z, hz⟩ := G.jN.covers p
  let h := G.jN.aHq b z
  refine ⟨b, h.localInverse.source, h.localInverse, h.localInverse_open_source,
    hz ▸ h.localInverse_mem_source, h.localInverse_contMDiffOn,
    (fun _ hq => h.localInverse_right_inv hq), ?_⟩
  intro q hq
  exact ((G.jN.cylinder b).asE (h.localInverse q)).symm.trans
    (congrArg G.e9.rW (h.localInverse_right_inv hq))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem lvx (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) (aeH : ∃ a ∈ I.domain, a < t₀.val) :
    ∃ a ∈ (G.jN.interval b).domain, a < t₀.val := by
  by_contra hnone
  have asM : IsLeast (G.jN.interval b).domain t₀.val := by
    refine ⟨t₀.property, ?_⟩
    intro a ha
    exact le_of_not_gt (fun hat => hnone ⟨a, ha, hat⟩)
  have lvu : (𝓡∂ 1).IsBoundaryPoint t₀ := by
    change t₀ ∈ (𝓡∂ 1).boundary (G.oZ.interval (G.jN.interval b)).Point
    rw [(G.oZ.interval (G.jN.interval b)).aBy]
    exact (Proofs.M11.iiV (G.jN.interval b) t₀.property).mpr
      (Or.inl asM)
  have lvv : (gI n).IsBoundaryPoint (t₀, x₀) := by
    change (t₀, x₀) ∈ ((𝓡∂ 1).prod (𝓡 n)).boundary _
    rw [ModelWithCorners.boundary_prod]
    exact Or.inr ⟨lvu, mem_univ _⟩
  let p := (G.jN.cylinder b).tol9 (t₀, x₀)
  have bMe : (gI n).IsBoundaryPoint p :=
    ((G.jN.aHq b (t₀, x₀)).isBoundaryPoint_iff (by simp)).mp lvv
  have lB : G.e9.rW p = t₀.val := (G.jN.cylinder b).asE _
  have lvw : t₀.val ∈ I.domain :=
    (G.jN.cylinder b).adn t₀.property
  have dbF : t₀.val ∈ frontier I.domain := by
    change p ∈ (gI n).boundary G.Point at bMe
    rw [G.e9.aBy] at bMe
    exact lB ▸ bMe
  have dmL : IsGreatest I.domain t₀.val := by
    rcases (Proofs.M11.iiV I lvw).mp dbF with hmin | hmax
    · obtain ⟨a, ha, hat⟩ := aeH
      exact False.elim (not_lt_of_ge (hmin.2 ha) hat)
    · exact hmax
  have hopen := (G.jN.aHq b).isOpen_range
  have iJ : range (G.jN.cylinder b).tol9 ∈ 𝓝 p :=
    hopen.mem_nhds ⟨(t₀, x₀), rfl⟩
  have hconstant : G.e9.rW =ᶠ[𝓝 p] fun _ => t₀.val := by
    filter_upwards [iJ] with q hq
    obtain ⟨z, rfl⟩ := hq
    rw [(G.jN.cylinder b).asE]
    exact le_antisymm (dmL.2 ((G.jN.cylinder b).adn z.1.property))
      (asM.2 z.1.property)
  have hzero : mfderiv (gI n) (𝓘(ℝ, ℝ)) G.e9.rW p = 0 := by
    rw [hconstant.mfderiv_eq, mfderiv_const]
    rfl
  have hnorm := G.e9.ajt_normalized p
  change mfderiv (gI n) (𝓘(ℝ, ℝ)) G.e9.rW p
    (G.e9.ajt p) = 1 at hnorm
  rw [hzero] at hnorm
  exact (zero_ne_one : (0 : ℝ) ≠ 1) hnorm
end PoincareMT.k6
end
section
universe u
open Set Filter
open MeasureTheory
open scoped intervalIntegral Manifold ContDiff Bundle
namespace Poincare
namespace bY.ad8
end bY.ad8
end Poincare
namespace Poincare.Geometry.bY.ad8
open PoincareMT
theorem phn
    (jo : kD.{u})
    (hfinite :
      ∀ (n : ℕ) (M : Type u) [Qc M]
        [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        [T2Space M] [T3Space M] [SecondCountableTopology M],
        ∀ T₀ T₁ : ℝ, T₀ < T₁ →
        ∀ F : bY n M (Ioo T₀ T₁),
        (∀ t ∈ Ioo T₀ T₁, mC (F.metric t)) →
        (∀ t ∈ Ioo T₀ T₁, ∀ x : M,
          aO.aaO (F.connection t) x) →
        (∀ t ∈ Ioo T₀ T₁, ∃ K : ℝ, 0 ≤ K ∧
          ∀ x : M, aO.bEA (F.connection t) K x) →
        ∀ t ∈ Ioo T₀ T₁, ∀ x : M, ∀ v : Qa (𝓡 n) x,
          ∃ dR : ℝ,
            Qw (fun s ↦ (F.connection s).aF x) dR
              (Ioo T₀ T₁) t ∧
            dR + (F.connection t).aF x / (t - T₀) +
                2 * (mvfderiv (𝓡 n)
                  (fun y ↦ (F.connection t).aF y) x) v +
                2 * (F.connection t).e4 x v v ≥ 0)
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T2Space M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (kq : ∀ t ≤ 0, ∀ x : M,
      aO.aaO (F.connection t) x)
    (hbound : ∀ t ≤ 0, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x : M, aO.bEA (F.connection t) K x) :
    ∀ t ≤ 0, ∀ x : M, ∀ v : Qa (𝓡 n) x,
      ∃ dR : ℝ,
        Qw (fun s ↦ (F.connection s).aF x) dR (Iic 0) t ∧
        dR + 2 * (mvfderiv (𝓡 n)
          (fun y ↦ (F.connection t).aF y) x) v +
          2 * (F.connection t).e4 x v v ≥ 0 := by
  intro t ht x v
  let d : ℝ → ℝ := fun s ↦
    (F.connection s).laplacian (F.connection s).aF x +
      2 * (F.connection s).z6 x
  let q : ℝ → ℝ := fun s ↦ d s +
    2 * mvfderiv (𝓡 n) (fun y ↦ (F.connection s).aF y) x v +
    2 * (F.connection s).e4 x v v
  refine ⟨d t, jo.ay4 n M (Iic 0) F t ht x, ?_⟩
  have abH : ∀ s < 0, 0 ≤ q s := by
    intro s hs
    apply Poincare.Asymptotics.pho
      (R := (F.connection s).aF x) (t := s)
    filter_upwards [eventually_lt_atBot s] with T hT
    have hT0 : T < 0 := hT.trans hs
    have hsub : Ioo T 0 ⊆ Iic (0 : ℝ) := fun _ h ↦ h.2.le
    have hne : (Ioo T (0 : ℝ)).Nontrivial := by
      refine ⟨T / 2, ⟨by linarith, by linarith⟩, T / 3,
        ⟨by linarith, by linarith⟩, ?_⟩
      linarith
    let G := asr F hsub inferInstance hne
    obtain ⟨dR, hdR, hineq⟩ := hfinite n M T 0 hT0 G
      (fun r hr ↦ hcomplete r hr.2.le)
      (fun r hr ↦ kq r hr.2.le)
      (fun r hr ↦ hbound r hr.2.le) s ⟨hT, hs⟩ x v
    have hid : dR = d s :=
      (hdR.hasDerivAt (Ioo_mem_nhds hT hs)).unique
        ((jo.ay4 n M (Iic 0) F s hs.le x).hasDerivAt
          (Iic_mem_nhds hs))
    change 0 ≤ dR + (F.connection s).aF x / (s - T) +
      2 * mvfderiv (𝓡 n) (fun y ↦ (F.connection s).aF y) x v +
      2 * (F.connection s).e4 x v v at hineq
    dsimp only [q]
    linarith
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact abH t hlt
  · have hq : Qn q (Iic 0) :=
      ((phl jo F x).add
        ((lGQ jo (Iic 0) F x v).const_mul 2)).add
        ((lGR F x v v).const_mul 2)
    exact Poincare.Asymptotics.phq (hq 0 self_mem_Iic) abH
end Poincare.Geometry.bY.ad8
end
section
open scoped BigOperators
open Matrix
open scoped Manifold ContDiff Bundle
namespace Poincare.bY.ad8
open PoincareMT
variable {I : Type*} [Fintype I] [DecidableEq I]
lemma wzu
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hQ : ∀ (U : I → I → ℝ) (W : I → ℝ),
      (∀ a b, U a b = -U b a) →
      0 ≤ (∑ a, ∑ b, M a b * W a * W b) +
        2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
        (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d))
    (V : I → ℝ) :
    ∀ a, 0 ≤ M a a + 2 * (∑ i, P i a a * V i) +
      ∑ i, ∑ k, R i a k a * V i * V k := by
  intro a
  let e : I → ℝ := fun i => if i = a then 1 else 0
  let U : I → I → ℝ := fun i j => (V i * e j - e i * V j) / 2
  have hU : ∀ i j, U i j = -U j i := by
    intro i j
    dsimp [U]
    ring
  have h := hQ U e hU
  have hR' :
      (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * U i j * U k l) =
        ∑ i, ∑ k, R i a k a * V i * V k := by
    have hR₀ := jfu R fO hlast V e
    simpa [U, e, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
      using hR₀
  have hP' :
      (∑ i, ∑ j, P i j a * U i j) = ∑ i, P i a a * V i := by
    have hP₀ := iow (fun i j => P i j a)
      (fun i j => hP i j a) V e
    simpa [U, e, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ]
      using hP₀
  rw [hR'] at h
  have aPp :
      (∑ a_1, ∑ b, ∑ c, P a_1 b c * U a_1 b * e c) =
        ∑ i, P i a a * V i := by
    simpa [e, mul_ite, Finset.sum_ite_eq', Finset.mem_univ] using hP'
  rw [aPp] at h
  dsimp [e] at h
  simp only [mul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_one, mul_zero] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h
lemma wzv
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hM : ∀ a b, M a b = M b a)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef)
    (V : I → ℝ) :
    ∀ a, 0 ≤ M a a + 2 * (∑ i, P i a a * V i) +
      ∑ i, ∑ k, R i a k a * V i * V k := by
  apply wzu R P M fO hlast hP
  intro U W hU
  exact wyD R P M hR hM hQ U W
universe u
theorem wmp
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qb ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M] {J : Set ℝ}
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (τ : ℝ)
    (x : M) (v : Qa (𝓡 n) x)
    (hQ : let eb := (F.metric t).orthonormalBasis x
      (Matrix.fromBlocks
        (fun ac bd : (Fin (Module.finrank ℝ (Qa (𝓡 n) x)) ×
            Fin (Module.finrank ℝ (Qa (𝓡 n) x))) =>
          (F.connection t).jW x (eb ac.1) (eb ac.2)
            (eb bd.1) (eb bd.2))
        (fun (ac : Fin (Module.finrank ℝ (Qa (𝓡 n) x)) ×
            Fin (Module.finrank ℝ (Qa (𝓡 n) x))) d =>
          akR (F.connection t) x (eb ac.1) (eb ac.2) (eb d))
        (fun c (bd : Fin (Module.finrank ℝ (Qa (𝓡 n) x)) ×
            Fin (Module.finrank ℝ (Qa (𝓡 n) x))) =>
          akR (F.connection t) x (eb bd.1) (eb bd.2) (eb c))
        (fun a b => aLs (F.connection t) τ x (eb a) (eb b))).PosSemidef) :
    ∀ a, 0 ≤ aLs (F.connection t) τ x
        ((F.metric t).orthonormalBasis x a)
        ((F.metric t).orthonormalBasis x a) +
      2 * (∑ i, akR (F.connection t) x
        ((F.metric t).orthonormalBasis x i)
        ((F.metric t).orthonormalBasis x a)
        ((F.metric t).orthonormalBasis x a) *
        (F.metric t).inner x v ((F.metric t).orthonormalBasis x i)) +
      (∑ i, ∑ k, (F.connection t).jW x
        ((F.metric t).orthonormalBasis x i)
        ((F.metric t).orthonormalBasis x a)
        ((F.metric t).orthonormalBasis x k)
        ((F.metric t).orthonormalBasis x a) *
        (F.metric t).inner x v ((F.metric t).orthonormalBasis x i) *
        (F.metric t).inner x v ((F.metric t).orthonormalBasis x k)) := by
  let g := F.metric t
  let D := F.connection t
  let eb := g.orthonormalBasis x
  let I := Fin (Module.finrank ℝ (Qa (𝓡 n) x))
  let R : I → I → I → I → ℝ := fun i j k l =>
    D.jW x (eb i) (eb j) (eb k) (eb l)
  let P : I → I → I → ℝ := fun i j k => akR D x (eb i) (eb j) (eb k)
  let M' : I → I → ℝ := fun i j => aLs D τ x (eb i) (eb j)
  have aJ9 := hC.acO n M g D
  have hR : ∀ a b c d, R a b c d = R c d a b := by
    intro a b c d
    exact (aJ9.2.2.2.1 x (eb a) (eb b) (eb c) (eb d)).2.1
  have fO : ∀ a b c d, R a b c d = -R b a c d := by
    intro a b c d
    change D.jW x (eb a) (eb b) (eb c) (eb d) =
      -D.jW x (eb b) (eb a) (eb c) (eb d)
    have h₁ := (aJ9.2.2.2.1 x (eb a) (eb b) (eb c) (eb d)).2.1
    have h₂ := (aJ9.2.2.2.1 x (eb c) (eb d) (eb b) (eb a)).1
    have h₃ := (aJ9.2.2.2.1 x (eb b) (eb a) (eb c) (eb d)).2.1
    linarith
  have hlast : ∀ a b c d, R a b c d = -R a b d c := by
    intro a b c d
    have hs := aJ9.2.2.2.1 x (eb a) (eb b) (eb c) (eb d)
    change D.jW x (eb a) (eb b) (eb c) (eb d) =
      -D.jW x (eb a) (eb b) (eb d) (eb c)
    exact hs.1
  have hP : ∀ a b c, P a b c = -P b a c := by
    intro a b c
    exact fkO D x (eb a) (eb b) (eb c)
  have hM : ∀ a b, M' a b = M' b a := by
    intro a b
    exact lJh hC J F t (interior_subset ht) τ x
      (eb a) (eb b)
  have hQ' : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M').PosSemidef := by
    simpa only [R, P, M', I, eb, g, D] using hQ
  simpa only [R, P, M', I, eb, g, D] using
    (wzv R P M' hR fO hlast hP hM hQ'
      (fun i => g.inner x v (eb i)))
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def fkT (D : aO g) : r6 n M 3 :=
  fun x z =>
    let e := g.orthonormalBasis x
    2 * (∑ i, ∑ j, D.jW x (z 0) (e i) (z 1) (e j) *
      akR D x (e i) (e j) (z 2)) +
    2 * (∑ i, ∑ j, D.jW x (z 0) (e i) (z 2) (e j) *
      akR D x (e i) (z 1) (e j)) +
    2 * (∑ i, ∑ j, D.jW x (z 1) (e i) (z 2) (e j) *
      akR D x (z 0) (e i) (e j)) -
    2 * (∑ i, ∑ j, D.e4 x (e i) (e j) *
      D.j7 D.wX x ![e i, z 0, z 1, z 2, e j])
end Poincare.bY.ad8
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace Poincare.Geometry.bY.ad8
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
set_option backward.isDefEq.respectTransparency false in
theorem wmA
    {f : ℝ × M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hf : Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) f (t, γ t))
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ t) :
    Qj (fun s ↦ f (s, γ s))
      (deriv (fun s ↦ f (s, γ t)) t +
        mvfderiv (𝓡 n) (fun x ↦ f (t, x)) (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)) t := by
  have abf := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk hγ.hasMFDerivAt
  have h := (hf.hasMFDerivAt.comp t abf).hasFDerivAt.hasDerivAt
  change Qj (fun s ↦ f (s, γ s))
    (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) f (t, γ t)
      (1, mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)) t at h
  rw [mfderiv_prod_eq_add_apply hf] at h
  simpa only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv, mvfderiv,
    ContinuousLinearMap.comp_apply] using! h
theorem phw
    {J : Set ℝ} (jo : PoincareMT.ai0.{u})
    (F : PoincareMT.bY n M J) {a b : ℝ}
    (hJ : Icc a b ⊆ J) (γ : ℝ → M)
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    Qj (fun s ↦ (F.connection s).aF (γ s))
      (deriv (fun s ↦ (F.connection s).aF (γ t)) t +
        mvfderiv (𝓡 n) (F.connection t).aF (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)) t := by
  have wmB : J ∈ nhds t := Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hJ
  apply wmA
    (f := fun p : ℝ × M ↦ (F.connection p.1).aF p.2) (γ := γ)
  · exact ((jo.azp n M J F).mdifferentiableOn (by simp)
      (t, γ t) ⟨hJ (Ioo_subset_Icc_self ht), mem_univ _⟩).mdifferentiableAt
      (prod_mem_nhds wmB Filter.univ_mem)
  · exact (hγ.mdifferentiableOn (by simp) t (Ioo_subset_Icc_self ht)).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
end Poincare.Geometry.bY.ad8
end
section
set_option maxHeartbeats 2400000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem o4j
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    (D : (t : ℝ) → aO (g t))
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qa (𝓡 n) x)
    (hX : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Z) U) :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qb ℝ (Fin n)) p.2
        ((D p.1).curvature p.2 (X p.2) (Y p.2) (Z p.2))) (J ×ˢ U) := by
  apply ikM hg hU
  intro S hS hSU W hW
  have hs := vQu hg D hS X Y Z W
    (hX.mono hSU) (hY.mono hSU) (hZ.mono hSU) hW
  apply hs.congr
  intro p hp
  rw [bSd (D p.1) hS X Y Z
    (hX.mono hSU) (hY.mono hSU) (hZ.mono hSU) hp.2]
noncomputable def arL
    {g : RiemannianMetric n M} (D : aO g) :
    (k : ℕ) → (Fin (k + 3) → (x : M) → Qa (𝓡 n) x) →
      (x : M) → Qa (𝓡 n) x
  | 0, X => fun x => D.abO (X 0) (X 1) (X 2) x
  | k + 1, X => fun x =>
      D.connection (arL D k (Fin.tail X)) x
        (X 0 x) -
      ∑ j : Fin (k + 3), arL D k
        (Function.update (Fin.tail X) j
          (fun y => D.connection (X j.succ) y (X 0 y))) x
theorem cBg
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (X : Fin (k + 3) → (x : M) → Qa (𝓡 n) x)
    (hX : ∀ j, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (X j)) U) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (T% (arL D k X)) U := by
  classical
  let : Qe (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qe (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let S := fun A : (x : M) → Qa (𝓡 n) x =>
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U
  let N := fun (A B : (x : M) → Qa (𝓡 n) x) x =>
    D.connection B x (A x)
  have hN (A B : (x : M) → Qa (𝓡 n) x)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  induction k with
  | zero =>
      have hL : S (VectorField.mlieBracket (𝓡 n) (X 0) (X 1)) := by
        intro x hx
        exact (((hX 0).contMDiffAt (hU.mem_nhds hx)).mlieBracket_vectorField
          ((hX 1).contMDiffAt (hU.mem_nhds hx)) (m := ⊤) (n := ⊤)
          (by simp)).contMDiffWithinAt
      exact ((hN _ _ (hX 0) (hN _ _ (hX 1) (hX 2))).sub_section
        (hN _ _ (hX 1) (hN _ _ (hX 0) (hX 2)))).sub_section
          (hN _ _ hL (hX 2))
  | succ k ih =>
      have htail : S (arL D k (Fin.tail X)) :=
        ih (Fin.tail X) (fun j => hX j.succ)
      have bn1 (j : Fin (k + 3)) : S (arL D k
          (Function.update (Fin.tail X) j (N (X 0) (X j.succ)))) := by
        apply ih
        intro i
        by_cases hij : i = j
        · subst i
          simpa only [Function.update_self] using hN _ _ (hX 0) (hX j.succ)
        · simpa only [Function.update_of_ne hij, Fin.tail] using hX i.succ
      exact (hN _ _ (hX 0) htail).sub_section (ContMDiffOn.sum_section (fun j _ => bn1 j))
theorem lzc
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (X Y : Fin (k + 3) → (x : M) → Qa (𝓡 n) x)
    (hX : ∀ j, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (X j)) U)
    (hY : ∀ j, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (Y j)) U)
    (hXY : ∀ j, EqOn (X j) (Y j) U) :
    EqOn (arL D k X)
      (arL D k Y) U := by
  classical
  let S := fun A : (x : M) → Qa (𝓡 n) x =>
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U
  let N := fun (A B : (x : M) → Qa (𝓡 n) x) x =>
    D.connection B x (A x)
  let K := arL D
  have hN (A B : (x : M) → Qa (𝓡 n) x)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  have hK (r : ℕ) (Z : Fin (r + 3) → (x : M) → Qa (𝓡 n) x)
      (hZ : ∀ j, S (Z j)) : S (K r Z) :=
    cBg D hU r Z hZ
  have hloc (A B C E : (x : M) → Qa (𝓡 n) x)
      (hB : S B) (hE : S E) (hAC : EqOn A C U) (hBE : EqOn B E U) :
      EqOn (N A B) (N C E) U := by
    intro x hx
    have hb := ((hB.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    have he := ((hE.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    have hh := D.connection.isCovariantDerivativeOn.congr_of_eventuallyEq
      (s := univ) hb he Filter.univ_mem
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hBE)
    dsimp only [N]
    rw [hAC hx]
    exact congrArg (fun L => L (C x)) hh
  have hup (r : ℕ) (Z : Fin (r + 3 + 1) → (x : M) → Qa (𝓡 n) x)
      (hZ : ∀ j, S (Z j)) (j : Fin (r + 3)) :
      ∀ i, S ((Function.update (Fin.tail Z) j (N (Z 0) (Z j.succ))) i) := by
    intro i
    by_cases hij : i = j
    · subst i
      simpa only [Function.update_self] using hN _ _ (hZ 0) (hZ j.succ)
    · simpa only [Function.update_of_ne hij, Fin.tail] using hZ i.succ
  induction k with
  | zero =>
      intro x hx
      obtain ⟨T, hT⟩ := cmH D x
      have hv (Z : Fin 3 → (x : M) → Qa (𝓡 n) x)
          (hZ : ∀ j, S (Z j)) : K 0 Z x = T (Z 0 x) (Z 1 x) (Z 2 x) :=
        ((hT (Z 0 x) (Z 1 x) (Z 2 x)).trans
          (bSd D hU _ _ _ (hZ 0) (hZ 1) (hZ 2) hx)).symm
      change K 0 X x = K 0 Y x
      rw [hv X hX, hv Y hY, hXY 0 hx, hXY 1 hx, hXY 2 hx]
  | succ k ih =>
      have htail := ih (Fin.tail X) (Fin.tail Y)
        (fun j => hX j.succ) (fun j => hY j.succ) (fun j => hXY j.succ)
      have hhead := hloc _ _ _ _ (hK k _ (fun j => hX j.succ))
        (hK k _ (fun j => hY j.succ)) (hXY 0) htail
      intro x hx
      change N (X 0) (K k (Fin.tail X)) x -
          ∑ j, K k (Function.update (Fin.tail X) j (N (X 0) (X j.succ))) x =
        N (Y 0) (K k (Fin.tail Y)) x -
          ∑ j, K k (Function.update (Fin.tail Y) j (N (Y 0) (Y j.succ))) x
      apply congrArg₂ (fun a b : Qa (𝓡 n) x => a - b)
      · exact hhead hx
      apply Finset.sum_congr rfl
      intro j _
      apply ih _ _ (hup k X hX j) (hup k Y hY j) _ hx
      intro i y hy
      by_cases hij : i = j
      · subst i
        simp only [Function.update_self]
        exact hloc _ _ _ _ (hX j.succ) (hY j.succ) (hXY 0) (hXY j.succ) hy
      · simpa only [Function.update_of_ne hij, Fin.tail] using hXY i.succ hy
theorem lzd
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (X : Fin (k + 3) → (x : M) → Qa (𝓡 n) x)
    (hX : ∀ j, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (X j)) U)
    (i : Fin (k + 3)) (A B : (x : M) → Qa (𝓡 n) x)
    (hA : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U)
    (hB : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% B) U) :
    EqOn (arL D k (Function.update X i (A + B)))
      (arL D k (Function.update X i A) +
        arL D k (Function.update X i B)) U := by
  classical
  let S := fun A : (x : M) → Qa (𝓡 n) x =>
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U
  let N := fun (A B : (x : M) → Qa (𝓡 n) x) x =>
    D.connection B x (A x)
  let K := arL D
  have hN (A B : (x : M) → Qa (𝓡 n) x)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  have hK (r : ℕ) (Z : Fin (r + 3) → (x : M) → Qa (𝓡 n) x)
      (hZ : ∀ j, S (Z j)) : S (K r Z) :=
    cBg D hU r Z hZ
  have hup {r : ℕ} (Z : Fin r → (x : M) → Qa (𝓡 n) x)
      (hZ : ∀ j, S (Z j)) (j : Fin r) (C : (x : M) → Qa (𝓡 n) x)
      (hC : S C) : ∀ i, S (Function.update Z j C i) := by
    intro i
    by_cases hij : i = j
    · subst i
      simpa only [Function.update_self] using hC
    · simpa only [Function.update_of_ne hij] using hZ i
  have hcongr (r : ℕ) (Z W : Fin (r + 3) → (x : M) → Qa (𝓡 n) x)
      (hZ : ∀ j, S (Z j)) (hW : ∀ j, S (W j)) (hZW : ∀ j, EqOn (Z j) (W j) U) :
      EqOn (K r Z) (K r W) U :=
    lzc D hU r Z W hZ hW hZW
  have hdir (P Q Z : (x : M) → Qa (𝓡 n) x) :
      N (P + Q) Z = N P Z + N Q Z := by
    funext x
    exact map_add (D.connection Z x) (P x) (Q x)
  have hadd (P Y Z : (x : M) → Qa (𝓡 n) x)
      (hY : S Y) (hZ : S Z) : EqOn (N P (Y + Z)) (N P Y + N P Z) U := by
    intro x hx
    exact congrArg (fun L => L (P x)) (D.connection.isCovariantDerivativeOn.add
      (s := univ)
      ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)))
  have hloc (P Y Z : (x : M) → Qa (𝓡 n) x)
      (hY : S Y) (hZ : S Z) (hYZ : EqOn Y Z U) : EqOn (N P Y) (N P Z) U := by
    intro x hx
    have hh := D.connection.isCovariantDerivativeOn.congr_of_eventuallyEq
      (s := univ)
      ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      Filter.univ_mem (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hYZ)
    exact congrArg (fun L => L (P x)) hh
  have hsucc (r : ℕ) (P : (x : M) → Qa (𝓡 n) x)
      (Z : Fin (r + 3) → (x : M) → Qa (𝓡 n) x) (x : M) :
      K (r + 1) (Fin.cons P Z) x = N P (K r Z) x -
        ∑ j, K r (Function.update Z j (N P (Z j))) x := by
    simp only [K, arL, Fin.tail_cons,
      Fin.cons_zero, Fin.cons_succ, N]
  induction k generalizing A B with
  | zero =>
      intro x hx
      obtain ⟨T, hT⟩ := cmH D x
      have hv (Z : Fin 3 → (x : M) → Qa (𝓡 n) x)
          (hZ : ∀ j, S (Z j)) : K 0 Z x = T (Z 0 x) (Z 1 x) (Z 2 x) :=
        ((hT (Z 0 x) (Z 1 x) (Z 2 x)).trans
          (bSd D hU _ _ _ (hZ 0) (hZ 1) (hZ 2) hx)).symm
      change K 0 (Function.update X i (A + B)) x =
        K 0 (Function.update X i A) x + K 0 (Function.update X i B) x
      rw [hv _ (hup X hX i _ (hA.add_section hB)), hv _ (hup X hX i A hA),
        hv _ (hup X hX i B hB)]
      fin_cases i <;> simp
  | succ k ih =>
      let Z := Fin.tail X
      let P := X 0
      have hZ : ∀ j, S (Z j) := fun j => hX j.succ
      have hP : S P := hX 0
      have bLc : X = Fin.cons P Z := (Fin.cons_self_tail X).symm
      change EqOn (K (k + 1) (Function.update X i (A + B)))
        (K (k + 1) (Function.update X i A) + K (k + 1) (Function.update X i B)) U
      rw [bLc]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.update_cons_zero]
        intro x hx
        change K (k + 1) (Fin.cons (A + B) Z) x =
          K (k + 1) (Fin.cons A Z) x + K (k + 1) (Fin.cons B Z) x
        rw [hsucc, hsucc, hsucc]
        have hc (j : Fin (k + 3)) :
            K k (Function.update Z j (N (A + B) (Z j))) x =
              K k (Function.update Z j (N A (Z j))) x +
                K k (Function.update Z j (N B (Z j))) x := by
          rw [hdir]
          exact ih Z hZ j _ _ (hN _ _ hA (hZ j)) (hN _ _ hB (hZ j)) hx
        simp only [hc, Finset.sum_add_distrib]
        rw [hdir]
        simp only [Pi.add_apply]
        abel
      · simp only [← Fin.cons_update]
        intro x hx
        change K (k + 1) (Fin.cons P (Function.update Z j (A + B))) x =
          K (k + 1) (Fin.cons P (Function.update Z j A)) x +
            K (k + 1) (Fin.cons P (Function.update Z j B)) x
        rw [hsucc, hsucc, hsucc]
        have lU := ih Z hZ j A B hA hB
        have hhead := hloc P _ _ (hK k _ (hup Z hZ j _ (hA.add_section hB)))
          ((hK k _ (hup Z hZ j A hA)).add_section (hK k _ (hup Z hZ j B hB))) lU
        have lze := hadd P _ _ (hK k _ (hup Z hZ j A hA))
          (hK k _ (hup Z hZ j B hB))
        have hc (l : Fin (k + 3)) :
            K k (Function.update (Function.update Z j (A + B)) l
              (N P (Function.update Z j (A + B) l))) x =
            K k (Function.update (Function.update Z j A) l
              (N P (Function.update Z j A l))) x +
            K k (Function.update (Function.update Z j B) l
              (N P (Function.update Z j B l))) x := by
          by_cases hlj : l = j
          · subst l
            simp only [Function.update_self, Function.update_idem]
            have heq : EqOn
                (K k (Function.update Z j (N P (A + B))))
                (K k (Function.update Z j (N P A + N P B))) U := by
              apply hcongr k _ _
                (hup Z hZ j _ (hN _ _ hP (hA.add_section hB)))
                (hup Z hZ j _ ((hN _ _ hP hA).add_section (hN _ _ hP hB)))
              intro l y hy
              by_cases hlj : l = j
              · subst l
                simpa only [Function.update_self] using hadd P A B hA hB hy
              · simp only [Function.update_of_ne hlj]
                rfl
            exact (heq hx).trans (ih Z hZ j _ _ (hN _ _ hP hA) (hN _ _ hP hB) hx)
          · simp only [Function.update_of_ne hlj]
            rw [Function.update_comm (Ne.symm hlj), Function.update_comm (Ne.symm hlj),
              Function.update_comm (Ne.symm hlj)]
            exact ih (Function.update Z l (N P (Z l)))
              (hup Z hZ l _ (hN _ _ hP (hZ l))) j A B hA hB hx
        have hh := (hhead hx).trans (lze hx)
        change N P (K k (Function.update Z j (A + B))) x =
          N P (K k (Function.update Z j A)) x + N P (K k (Function.update Z j B)) x at hh
        rw [hh]
        simp only [hc, Finset.sum_add_distrib]
        abel
theorem lzf
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (X : Fin (k + 3) → (x : M) → Qa (𝓡 n) x)
    (hX : ∀ j, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (X j)) U)
    (i : Fin (k + 3)) (f : M → ℝ) (A : (x : M) → Qa (𝓡 n) x)
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hA : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (T% A) U) :
    EqOn (arL D k (Function.update X i (f • A)))
      (f • arL D k (Function.update X i A)) U := by
  classical
  let S := fun A : (x : M) → Qa (𝓡 n) x =>
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) U
  let N := fun (A B : (x : M) → Qa (𝓡 n) x) x =>
    D.connection B x (A x)
  let K := arL D
  have hN (A B : (x : M) → Qa (𝓡 n) x)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  have hK (r : ℕ) (Z : Fin (r + 3) → (x : M) → Qa (𝓡 n) x)
      (hZ : ∀ j, S (Z j)) : S (K r Z) :=
    cBg D hU r Z hZ
  have hup {r : ℕ} (Z : Fin r → (x : M) → Qa (𝓡 n) x)
      (hZ : ∀ j, S (Z j)) (j : Fin r) (C : (x : M) → Qa (𝓡 n) x)
      (hC : S C) : ∀ i, S (Function.update Z j C i) := by
    intro i
    by_cases hij : i = j
    · subst i
      simpa only [Function.update_self] using hC
    · simpa only [Function.update_of_ne hij] using hZ i
  have hcongr (r : ℕ) (Z W : Fin (r + 3) → (x : M) → Qa (𝓡 n) x)
      (hZ : ∀ j, S (Z j)) (hW : ∀ j, S (W j)) (hZW : ∀ j, EqOn (Z j) (W j) U) :
      EqOn (K r Z) (K r W) U :=
    lzc D hU r Z W hZ hW hZW
  have hdir (f : M → ℝ) (P Z : (x : M) → Qa (𝓡 n) x) :
      N (f • P) Z = f • N P Z := by
    funext x
    exact map_smul (D.connection Z x) (f x) (P x)
  have glX (f : M → ℝ) (P Z : (x : M) → Qa (𝓡 n) x)
      (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) (hZ : S Z) :
      EqOn (N P (f • Z))
        (f • N P Z + (fun y => mvfderiv (𝓡 n) f y (P y)) • Z) U := by
    intro x hx
    change D.connection (f • Z) x (P x) =
      f x • D.connection Z x (P x) + mvfderiv (𝓡 n) f x (P x) • Z x
    exact congrArg (fun L => L (P x)) (D.connection.isCovariantDerivativeOn.leibniz
        (s := univ)
        ((hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)))
  have hloc (P Y Z : (x : M) → Qa (𝓡 n) x)
      (hY : S Y) (hZ : S Z) (hYZ : EqOn Y Z U) : EqOn (N P Y) (N P Z) U := by
    intro x hx
    have hh := D.connection.isCovariantDerivativeOn.congr_of_eventuallyEq
      (s := univ)
      ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      Filter.univ_mem (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hYZ)
    exact congrArg (fun L => L (P x)) hh
  have hsucc (r : ℕ) (P : (x : M) → Qa (𝓡 n) x)
      (Z : Fin (r + 3) → (x : M) → Qa (𝓡 n) x) (x : M) :
      K (r + 1) (Fin.cons P Z) x = N P (K r Z) x -
        ∑ j, K r (Function.update Z j (N P (Z j))) x := by
    simp only [K, arL, Fin.tail_cons,
      Fin.cons_zero, Fin.cons_succ, N]
  induction k generalizing f A with
  | zero =>
      intro x hx
      obtain ⟨T, hT⟩ := cmH D x
      have hv (Z : Fin 3 → (x : M) → Qa (𝓡 n) x)
          (hZ : ∀ j, S (Z j)) : K 0 Z x = T (Z 0 x) (Z 1 x) (Z 2 x) :=
        ((hT (Z 0 x) (Z 1 x) (Z 2 x)).trans
          (bSd D hU _ _ _ (hZ 0) (hZ 1) (hZ 2) hx)).symm
      change K 0 (Function.update X i (f • A)) x =
        f x • K 0 (Function.update X i A) x
      rw [hv _ (hup X hX i _ (hf.smul_section hA)), hv _ (hup X hX i A hA)]
      fin_cases i <;> simp
  | succ k ih =>
      let Z := Fin.tail X
      let P := X 0
      have hZ : ∀ j, S (Z j) := fun j => hX j.succ
      have hP : S P := hX 0
      have bLc : X = Fin.cons P Z := (Fin.cons_self_tail X).symm
      change EqOn (K (k + 1) (Function.update X i (f • A)))
        (f • K (k + 1) (Function.update X i A)) U
      rw [bLc]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.update_cons_zero]
        intro x hx
        change K (k + 1) (Fin.cons (f • A) Z) x =
          f x • K (k + 1) (Fin.cons A Z) x
        rw [hsucc, hsucc]
        have hc (j : Fin (k + 3)) :
            K k (Function.update Z j (N (f • A) (Z j))) x =
              f x • K k (Function.update Z j (N A (Z j))) x := by
          rw [hdir]
          exact ih Z hZ j f _ hf (hN _ _ hA (hZ j)) hx
        simp only [hc, ← Finset.smul_sum]
        rw [hdir]
        exact (smul_sub (f x) _ _).symm
      · simp only [← Fin.cons_update]
        let d : M → ℝ := fun y => mvfderiv (𝓡 n) f y (P y)
        have hd : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ d U := by
          have hh := eRh (f := fun _ : ℝ => f)
            hU (hf.comp contMDiffOn_snd (fun _ hp => hp.2)) P hP
              (J := univ)
          exact hh.comp
            (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
              (fun y : M => ((0 : ℝ), y)) U from
              contMDiffOn_const.prodMk contMDiffOn_id)
            (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
        intro x hx
        change K (k + 1) (Fin.cons P (Function.update Z j (f • A))) x =
          f x • K (k + 1) (Fin.cons P (Function.update Z j A)) x
        rw [hsucc, hsucc]
        have lU := ih Z hZ j f A hf hA
        have hhead := hloc P _ _ (hK k _ (hup Z hZ j _ (hf.smul_section hA)))
          (hf.smul_section (hK k _ (hup Z hZ j A hA))) lU
        have lze := glX f P _ hf (hK k _ (hup Z hZ j A hA))
        have hc (l : Fin (k + 3)) :
            K k (Function.update (Function.update Z j (f • A)) l
              (N P (Function.update Z j (f • A) l))) x =
            f x • K k (Function.update (Function.update Z j A) l
              (N P (Function.update Z j A l))) x +
                if l = j then d x • K k (Function.update Z j A) x else 0 := by
          by_cases hlj : l = j
          · subst l
            simp only [Function.update_self, Function.update_idem, ite_true]
            have heq : EqOn
                (K k (Function.update Z j (N P (f • A))))
                (K k (Function.update Z j (f • N P A + d • A))) U := by
              apply hcongr k _ _
                (hup Z hZ j _ (hN _ _ hP (hf.smul_section hA)))
                (hup Z hZ j _ ((hf.smul_section (hN _ _ hP hA)).add_section
                  (hd.smul_section hA)))
              intro l y hy
              by_cases hlj : l = j
              · subst l
                simpa only [Function.update_self] using glX f P A hf hA hy
              · simp only [Function.update_of_ne hlj]
                rfl
            rw [heq hx]
            have ha := lzd D hU k Z hZ j
              (f • N P A) (d • A) (hf.smul_section (hN _ _ hP hA)) (hd.smul_section hA) hx
            change K k (Function.update Z j (f • N P A + d • A)) x =
              K k (Function.update Z j (f • N P A)) x +
                K k (Function.update Z j (d • A)) x at ha
            rw [ha]
            exact congrArg₂ (· + ·) (ih Z hZ j f _ hf (hN _ _ hP hA) hx)
              (ih Z hZ j d A hd hA hx)
          · simp only [Function.update_of_ne hlj, if_neg hlj, add_zero]
            rw [Function.update_comm (Ne.symm hlj), Function.update_comm (Ne.symm hlj)]
            exact ih (Function.update Z l (N P (Z l)))
              (hup Z hZ l _ (hN _ _ hP (hZ l))) j f A hf hA hx
        have hh := (hhead hx).trans (lze hx)
        change N P (K k (Function.update Z j (f • A))) x =
          f x • N P (K k (Function.update Z j A)) x +
            d x • K k (Function.update Z j A) x at hh
        rw [hh]
        simp only [hc, Finset.sum_add_distrib, ← Finset.smul_sum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [smul_sub]
        abel
theorem vQv
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (X Y : Fin (k + 3) → (x : M) → Qa (𝓡 n) x)
    (hX : ∀ j, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (X j)) U)
    (hY : ∀ j, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (Y j)) U)
    {x : M} (hx : x ∈ U) (hXY : ∀ j, X j x = Y j x) :
    arL D k X x =
      arL D k Y x := by
  classical
  let : Qe (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let e := trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let V := U ∩ e.baseSet
  have hV : IsOpen V := hU.inter e.open_baseSet
  have hxV : x ∈ V := ⟨hx, he⟩
  let S := fun A : (x : M) → Qa (𝓡 n) x =>
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% A) V
  let K := arL D k
  have hE (j : Fin n) : S (E j) :=
    (e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b j).mono inter_subset_right
  have hXV (j : Fin (k + 3)) : S (X j) := (hX j).mono inter_subset_left
  have hYV (j : Fin (k + 3)) : S (Y j) := (hY j).mono inter_subset_left
  let q := fun (j : Fin n) (A : (y : M) → Qa (𝓡 n) y) y =>
    e.localFrameCoeff (𝓡 n) b j y (A y)
  have hq (j : Fin n) (A : (y : M) → Qa (𝓡 n) y) (hA : S A) :
      Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q j A) V :=
    contMDiffOn_localFrameCoeff b hV inter_subset_right hA j
  have hsum (Z : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) (i : Fin (k + 3))
      (A : Fin n → (y : M) → Qa (𝓡 n) y) (hA : ∀ j, S (A j))
      (s : Finset (Fin n)) :
      K (Function.update Z i (∑ j ∈ s, A j)) x =
        ∑ j ∈ s, K (Function.update Z i (A j)) x := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        have hh := lzf D hV k Z hZ i
          (fun _ => (0 : ℝ)) (Z i) contMDiffOn_const (hZ i) hxV
        change K (Function.update Z i ((0 : M → ℝ) • Z i)) x =
          ((0 : M → ℝ) • K (Function.update Z i (Z i))) x at hh
        simpa only [zero_smul, Pi.zero_apply] using hh
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        have hh := lzd D hV k Z hZ i
          (A j) (∑ l ∈ s, A l) (hA j)
          (by simpa only [Finset.sum_apply] using
            (ContMDiffOn.sum_section (s := s) (fun l _ => hA l))) hxV
        change K (Function.update Z i (A j + ∑ l ∈ s, A l)) x =
          K (Function.update Z i (A j)) x + K (Function.update Z i (∑ l ∈ s, A l)) x at hh
        exact hh.trans (congrArg (K (Function.update Z i (A j)) x + ·) ih)
  have hframe (Z : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) (i : Fin (k + 3))
      (A : (y : M) → Qa (𝓡 n) y) (hA : S A) :
      K (Function.update Z i A) x = ∑ j, q j A x • K (Function.update Z i (E j)) x := by
    let Q := fun j : Fin n => q j A • E j
    have hQ (j : Fin n) : S (Q j) := (hq j A hA).smul_section (hE j)
    have hup (B : (y : M) → Qa (𝓡 n) y) (hB : S B) :
        ∀ j, S (Function.update Z i B j) := by
      intro j
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self] using hB
      · simpa only [Function.update_of_ne hji] using hZ j
    have hh := lzc D hV k
      (Function.update Z i A) (Function.update Z i (∑ j, Q j))
      (hup A hA) (hup _ (by simpa only [S, Finset.sum_apply] using
        (ContMDiffOn.sum_section (s := Finset.univ) (fun j _ => hQ j))))
      (by
        intro j y hy
        by_cases hji : j = i
        · subst j
          rw [Function.update_self, Function.update_self]
          change A y = (∑ j, Q j) y
          rw [Finset.sum_apply]
          exact e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) (s := A) hy.2
        · simp only [Function.update_of_ne hji]
          rfl) hxV
    change K (Function.update Z i A) x = K (Function.update Z i (∑ j, Q j)) x at hh
    rw [hh, hsum Z hZ i Q hQ Finset.univ]
    apply Finset.sum_congr rfl
    intro j _
    exact lzf D hV k Z hZ i
      (q j A) (E j) (hq j A hA) (hE j) hxV
  have aFt (Z : Fin (k + 3) → (y : M) → Qa (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) (i : Fin (k + 3))
      (A B : (y : M) → Qa (𝓡 n) y) (hA : S A) (hB : S B)
      (hAB : A x = B x) : K (Function.update Z i A) x = K (Function.update Z i B) x := by
    rw [hframe Z hZ i A hA, hframe Z hZ i B hB]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [q]
    rw [hAB]
  have hp (s : Finset (Fin (k + 3))) : K (s.piecewise Y X) x = K X x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.piecewise_empty]
    | @insert i s hi ih =>
        let Z := s.piecewise Y X
        have hZ (j : Fin (k + 3)) : S (Z j) := by
          by_cases hj : j ∈ s
          · simpa only [Z, Finset.piecewise, if_pos hj] using hYV j
          · simpa only [Z, Finset.piecewise, if_neg hj] using hXV j
        rw [Finset.piecewise_insert]
        change K (Function.update Z i (Y i)) x = K X x
        have hh := aFt Z hZ i (Y i) (Z i) (hYV i) (hZ i)
          (by simpa only [Z, Finset.piecewise, if_neg hi] using (hXY i).symm)
        rw [Function.update_eq_self] at hh
        exact hh.trans ih
  simpa only [Finset.piecewise_univ] using (hp Finset.univ).symm
theorem cR1
    {g : RiemannianMetric n M} (D : aO g) (k : ℕ) (x : M) :
    ∃ L : Jh ℝ (fun _ : Fin (k + 3) => Qa (𝓡 n) x)
        (Qa (𝓡 n) x),
      ∀ {U : Set M}, IsOpen U →
      ∀ (X : Fin (k + 3) → (y : M) → Qa (𝓡 n) y),
        (∀ j, Qf (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (X j)) U) →
        x ∈ U → L (fun j => X j x) = arL D k X x := by
  classical
  let : Qe (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let e := trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b := e.basisAt b0 he
  let E := e.localFrame b0
  let lift : Qa (𝓡 n) x →ₗ[ℝ] ((y : M) → Qa (𝓡 n) y) := b.constr ℝ E
  have hlift (v : Qa (𝓡 n) x) :
      Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
        (T% (lift v)) e.baseSet := by
    rw [show lift v = ∑ j, b.equivFun v j • E j from b.constr_apply_fintype ℝ E v]
    simpa only [Finset.sum_apply] using
      (ContMDiffOn.sum_section (s := Finset.univ) (fun j _ =>
        (e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b0 j).const_smul_section
          (a := b.equivFun v j)))
  have vQw (v : Qa (𝓡 n) x) : lift v x = v := by
    rw [show lift v = ∑ j, b.equivFun v j • E j from b.constr_apply_fintype ℝ E v]
    simp only [Finset.sum_apply, Pi.smul_apply]
    have hh (j : Fin n) : E j x = b j := e.localFrame_apply_of_mem_baseSet b0 he
    simp only [hh, Module.Basis.equivFun_apply]
    exact b.sum_repr v
  let K := arL D k
  have hup (v : Fin (k + 3) → Qa (𝓡 n) x) (i : Fin (k + 3))
      (w : Qa (𝓡 n) x) :
      (fun j => lift (Function.update v i w j)) = Function.update (fun j => lift (v j)) i (lift w) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hji]
  let L : Jh ℝ (fun _ : Fin (k + 3) => Qa (𝓡 n) x)
      (Qa (𝓡 n) x) := MultilinearMap.mk'
    (fun v => K (fun j => lift (v j)) x)
    (by
      intro v i a b
      simp only [hup, map_add]
      exact lzd D e.open_baseSet k
        (fun j => lift (v j)) (fun j => hlift (v j)) i (lift a) (lift b) (hlift a) (hlift b) he)
    (by
      intro v i c a
      simp only [hup, map_smul]
      exact lzf D e.open_baseSet k
        (fun j => lift (v j)) (fun j => hlift (v j)) i (fun _ => c) (lift a)
        contMDiffOn_const (hlift a) he)
  refine ⟨L, ?_⟩
  intro U hU X hX hx
  change K (fun j => lift (X j x)) x = K X x
  exact vQv D (hU.inter e.open_baseSet) k
    (fun j => lift (X j x)) X
    (fun j => (hlift _).mono inter_subset_right)
    (fun j => (hX j).mono inter_subset_left) ⟨hx, he⟩ (fun j => vQw _)
theorem fQ1
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    (D : (t : ℝ) → aO (g t))
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (X : Fin (k + 3) → ℝ → (x : M) → Qa (𝓡 n) x)
    (hX : ∀ j, Qf (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qb ℝ (Fin n)) p.2
        (X j p.1 p.2)) (J ×ˢ U)) :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qb ℝ (Fin n)) p.2
        (arL (D p.1) k
          (fun j => X j p.1) p.2)) (J ×ˢ U) := by
  classical
  let S := fun (V : Set M) (A : ℝ → (x : M) → Qa (𝓡 n) x) =>
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qb ℝ (Fin n)) p.2 (A p.1 p.2))
      (J ×ˢ V)
  let N := fun (A B : ℝ → (x : M) → Qa (𝓡 n) x) t x =>
    (D t).connection (B t) x (A t x)
  have hpair {V : Set M} (A B : ℝ → (x : M) → Qa (𝓡 n) x)
      (hA : S V A) (hB : S V B) :
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (A p.1 p.2) (B p.1 p.2)) (J ×ˢ V) := by
    have hh := ContMDiffOn.clm_bundle_apply₂
      (F₁ := Qb ℝ (Fin n)) (F₂ := Qb ℝ (Fin n)) (F₃ := ℝ)
      (E₁ := fun y : M => Qa (𝓡 n) y)
      (E₂ := fun y : M => Qa (𝓡 n) y) (E₃ := fun _ : M => ℝ)
      (ψ := fun p : ℝ × M => (g p.1).inner p.2) (b := Prod.snd)
      (hg.mono (Set.prod_mono subset_rfl (subset_univ V))) hA hB
    intro p hp
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (hh p hp)).2
  have hscalar {V : Set M} (hV : IsOpen V) (f : ℝ → M → ℝ)
      (hf : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry f) (J ×ˢ V))
      (A : ℝ → (x : M) → Qa (𝓡 n) x) (hA : S V A) :
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => mvfderiv (𝓡 n) (f p.1) p.2 (A p.1 p.2)) (J ×ˢ V) := by
    intro p hp
    have hf' : Qt
        (((𝓘(ℝ, ℝ)).prod (𝓡 n)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun q : (ℝ × M) × M => f q.1.1 q.2) ((J ×ˢ V) ×ˢ V) (p, p.2) :=
      (hf (p.1, p.2) hp).comp (p, p.2)
        (contMDiffWithinAt_fst.fst.prodMk contMDiffWithinAt_snd)
        (fun (_q : (ℝ × M) × M) (hq : _q ∈ (J ×ˢ V) ×ˢ V) => ⟨hq.1.1, hq.2⟩)
    have hderiv := ContMDiffWithinAt.mfderivWithin
      (n := ∞) (m := ∞) (f := fun q : ℝ × M => f q.1) (g := Prod.snd) hf'
      contMDiffWithinAt_snd hp (fun q hq => hq.2) (by norm_num) hV.uniqueMDiffOn
    have happ := ContMDiffWithinAt.clm_apply_of_inCoordinates
      (b₁ := Prod.snd) (b₂ := fun q : ℝ × M => f q.1 q.2)
      hderiv (hA p hp) (hf p hp)
    have hs : Qt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => mfderivWithin (𝓡 n) 𝓘(ℝ, ℝ)
          (f q.1) V q.2 (A q.1 q.2)) (J ×ˢ V) p := by
      simpa only [trivializationAt_model_space_apply] using
        (Bundle.contMDiffWithinAt_totalSpace.mp happ).2
    apply hs.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [mfderivWithin_of_mem_nhds (hV.mem_nhds hq.2)]
    rfl
  have hN (A B : ℝ → (x : M) → Qa (𝓡 n) x)
      (hA : S U A) (hB : S U B) : S U (N A B) := by
    apply ikM hg hU
    intro V hV hVU W hW
    have hAV : S V A := hA.mono (Set.prod_mono subset_rfl hVU)
    have hBV : S V B := hB.mono (Set.prod_mono subset_rfl hVU)
    have hWV : S V (fun _ => W) :=
      hW.comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd (fun _ hp => hp.2)
    have hNW : S V (N A (fun _ => W)) :=
      ContMDiffOn.clm_bundle_apply (lzg hg D hV W hW) hAV
    have hd := hscalar hV (fun t y => (g t).inner y (B t y) (W y))
      (hpair B (fun _ => W) hBV hWV) A hAV
    apply (hd.sub (hpair B (N A (fun _ => W)) hBV hNW)).congr
    intro p hp
    have hBt : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (B p.1)) V :=
      hBV.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨hp.1, hy⟩)
    have vQx := (hBt.contMDiffAt (hV.mem_nhds hp.2)).mdifferentiableAt (by simp)
    have vQy := (hW.contMDiffAt (hV.mem_nhds hp.2)).mdifferentiableAt (by simp)
    dsimp only [Function.uncurry, N]
    rw [(D p.1).cbs (A p.1) (B p.1) W vQx vQy]
    ring
  have hsub (A B : ℝ → (x : M) → Qa (𝓡 n) x)
      (hA : S U A) (hB : S U B) : S U (fun t y => A t y - B t y) := by
    apply ikM hg hU
    intro V hV hVU W hW
    have hWV : S V (fun _ => W) :=
      hW.comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd (fun _ hp => hp.2)
    have hAV := hA.mono (Set.prod_mono subset_rfl hVU)
    have hBV := hB.mono (Set.prod_mono subset_rfl hVU)
    simpa only [map_sub, sub_apply] using
      (hpair A (fun _ => W) hAV hWV).sub (hpair B (fun _ => W) hBV hWV)
  have hsum {r : ℕ} (A : Fin r → ℝ → (x : M) → Qa (𝓡 n) x)
      (hA : ∀ j, S U (A j)) : S U (fun t y => ∑ j, A j t y) := by
    apply ikM hg hU
    intro V hV hVU W hW
    have hWV : S V (fun _ => W) :=
      hW.comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd (fun _ hp => hp.2)
    simpa only [map_sum, sum_apply] using
      (contMDiffOn_finsetSum (t := Finset.univ) (fun j _ =>
        hpair (A j) (fun _ => W) ((hA j).mono (Set.prod_mono subset_rfl hVU)) hWV))
  induction k with
  | zero =>
      let A := X 0
      let B := X 1
      let C := X 2
      have hh := hsub
        (fun t y => N A (N B C) t y - N B (N A C) t y)
        (N (fun t y => N A B t y - N B A t y) C)
        (hsub (N A (N B C)) (N B (N A C))
          (hN A (N B C) (hX 0) (hN B C (hX 1) (hX 2)))
          (hN B (N A C) (hX 1) (hN A C (hX 0) (hX 2))))
        (hN (fun t y => N A B t y - N B A t y) C
          (hsub (N A B) (N B A) (hN A B (hX 0) (hX 1)) (hN B A (hX 1) (hX 0)))
          (hX 2))
      apply hh.congr
      intro p hp
      have sO (j : Fin 3) : Qf (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (X j p.1)) U :=
        (hX j).comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨hp.1, hy⟩)
      have htors := ((D p.1).connection.torsion_eq_zero_iff.mp (D p.1).aTg)
        (((sO 0).contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp))
        (((sO 1).contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp))
      apply congrArg (TotalSpace.mk' (Qb ℝ (Fin n)) p.2)
      change (D p.1).abO (A p.1) (B p.1) (C p.1) p.2 =
        N A (N B C) p.1 p.2 - N B (N A C) p.1 p.2 -
          (D p.1).connection (C p.1) p.2 (N A B p.1 p.2 - N B A p.1 p.2)
      rw [htors]
      rfl
  | succ k ih =>
      have htail := ih (fun j => X j.succ) (fun j => hX j.succ)
      have hc (j : Fin (k + 3)) : S U
          (fun t y => arL (D t) k
            (Function.update (fun i => X i.succ t) j
              (fun z => (D t).connection (X j.succ t) z (X 0 t z))) y) := by
        have hh := ih (Function.update (fun i => X i.succ) j (N (X 0) (X j.succ)))
          (by
            intro i
            by_cases hij : i = j
            · subst i
              simpa only [Function.update_self] using hN _ _ (hX 0) (hX j.succ)
            · simpa only [Function.update_of_ne hij] using hX i.succ)
        apply hh.congr
        intro p hp
        apply congrArg (TotalSpace.mk' (Qb ℝ (Fin n)) p.2)
        apply congrArg (fun Z => arL (D p.1) k Z p.2)
        funext i
        by_cases hij : i = j
        · subst i
          simp only [Function.update_self]
          rfl
        · simp only [Function.update_of_ne hij]
      exact hsub
        (N (X 0) (fun t y => arL (D t) k
          (fun j => X j.succ t) y))
        (fun t y => ∑ j : Fin (k + 3), arL (D t) k
          (Function.update (fun i => X i.succ t) j
            (fun z => (D t).connection (X j.succ t) z (X 0 t z))) y)
        (hN (X 0) (fun t y => arL (D t) k
          (fun j => X j.succ t) y) (hX 0) htail)
        (hsum (fun j t y => arL (D t) k
          (Function.update (fun i => X i.succ t) j
            (fun z => (D t).connection (X j.succ t) z (X 0 t z))) y) hc)
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 5000000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set Filter
universe u
namespace PoincareMT.bY.Local
theorem fI5
    {X E : Type*} [Qc X]
    [Qg E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {B : X → E →L[ℝ] E →L[ℝ] ℝ} {K : Set X}
    (hK : Qx K) (hB : Qn B K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ B x v v ∧ B x v v ≤ C * ‖v‖ ^ 2 := by
  let S := K ×ˢ Metric.sphere (0 : E) 1
  let f : X × E → ℝ := fun p => B p.1 p.2 p.2
  have hS : Qx S := hK.prod (isCompact_sphere _ _)
  have hf : Qn f S :=
    ((hB.comp continuousOn_fst (fun _ hp => hp.1)).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  have d8c (p : X × E) (hp : p ∈ S) : 0 < f p := by
    apply hpos p.1 hp.1 p.2
    intro hz
    have hn := Metric.mem_sphere.mp hp.2
    simp [hz] at hn
  obtain ⟨c, hc, hcl⟩ := hS.exists_forall_le' hf d8c
  obtain ⟨C₀, hC₀⟩ := hS.bddAbove_image hf
  refine ⟨c, max C₀ 1, hc, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]
  have hvw : ‖v‖ • w = v := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have jg : B x v v = ‖v‖ ^ 2 * f (x, w) := by
    calc
      B x v v = B x (‖v‖ • w) (‖v‖ • w) := by rw [hvw]
      _ = ‖v‖ ^ 2 * f (x, w) := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        dsimp [f]
        ring
  constructor
  · calc
      c * ‖v‖ ^ 2 = ‖v‖ ^ 2 * c := mul_comm _ _
      _ ≤ ‖v‖ ^ 2 * f (x, w) :=
        mul_le_mul_of_nonneg_left (hcl (x, w) ⟨hx, hw⟩) (sq_nonneg _)
      _ = B x v v := jg.symm
  · calc
      B x v v = ‖v‖ ^ 2 * f (x, w) := jg
      _ ≤ ‖v‖ ^ 2 * C₀ := mul_le_mul_of_nonneg_left
        (hC₀ (Set.mem_image_of_mem f ⟨hx, hw⟩)) (sq_nonneg _)
      _ ≤ ‖v‖ ^ 2 * max C₀ 1 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
      _ = max C₀ 1 * ‖v‖ ^ 2 := mul_comm _ _
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem vSP
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (hJ : Qx J)
    (x₀ : M) {K : Set M} (hK : Qx K)
    (aHh : K ⊆ (trivializationAt
      (Qb ℝ (Fin n)) (Qa (𝓡 n)) x₀).baseSet) :
    let e := trivializationAt
      (Qb ℝ (Fin n)) (Qa (𝓡 n)) x₀
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ J, ∀ x ∈ K,
      ∀ v : Qb ℝ (Fin n),
        c * ‖v‖ ^ 2 ≤ (g t).inner x (e.symmL ℝ x v) (e.symmL ℝ x v) ∧
        (g t).inner x (e.symmL ℝ x v) (e.symmL ℝ x v) ≤ C * ‖v‖ ^ 2 := by
  let e := trivializationAt (Qb ℝ (Fin n)) (Qa (𝓡 n)) x₀
  let frame (a : Qb ℝ (Fin n)) (x : M) : Qa (𝓡 n) x :=
    e.symmL ℝ x a
  have hframe (a : Qb ℝ (Fin n)) : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (frame a)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := a)).congr ?_
    intro x hx
    simpa [frame, Trivialization.symmL_apply _ hx] using
      congrArg Prod.snd (e.apply_mk_symm hx a)
  let G (q : ℝ × M) : Qb ℝ (Fin n) →L[ℝ]
      Qb ℝ (Fin n) →L[ℝ] ℝ :=
    ContinuousLinearMap.inCoordinates (Qb ℝ (Fin n))
      (Qa (𝓡 n)) (Qb ℝ (Fin n) →L[ℝ] ℝ)
      (fun x => Qa (𝓡 n) x →L[ℝ] ℝ) x₀ q.2 x₀ q.2 ((g q.1).inner q.2)
  have heval (q : ℝ × M) (hq : q.2 ∈ e.baseSet)
      (a b : Qb ℝ (Fin n)) :
      G q a b = (g q.1).inner q.2 (frame a q.2) (frame b q.2) := by
    dsimp [G]
    rw [inCoordinates_apply_eq₂
      (F₁ := EuclideanSpace ℝ (Fin n)) (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hq hq (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hq a,
      ← Trivialization.symmL_apply (R := ℝ) e hq b]
    simp [frame]
  have hG : Qn G (J ×ˢ e.baseSet) := by
    apply continuousOn_clm_apply.mpr
    intro a
    apply continuousOn_clm_apply.mpr
    intro b
    apply (contMDiffOn_family_metric_pair hg (frame a) (frame b)
      (hframe a) (hframe b)).continuousOn.congr
    intro q hq
    exact heval q hq.2 a b
  have hG' : Qn G (J ×ˢ K) :=
    hG.mono (Set.prod_mono subset_rfl aHh)
  have d9C (q : ℝ × M) (hq : q ∈ J ×ˢ K)
      (a : Qb ℝ (Fin n)) (ha : a ≠ 0) : 0 < G q a a := by
    rw [heval q (aHh hq.2) a a]
    apply (g q.1).pos q.2
    intro hz
    have heq := congrArg (e.continuousLinearMapAt ℝ q.2) hz
    change e.continuousLinearMapAt ℝ q.2 (e.symmL ℝ q.2 a) =
      e.continuousLinearMapAt ℝ q.2 0 at heq
    rw [Trivialization.continuousLinearMapAt_symmL _ (aHh hq.2), map_zero] at heq
    exact ha heq
  obtain ⟨c, C, hc, hC, hbounds⟩ :=
    fI5 (hJ.prod hK) hG' d9C
  refine ⟨c, C, hc, hC, ?_⟩
  intro t ht x hx v
  change c * ‖v‖ ^ 2 ≤ (g t).inner x (frame v x) (frame v x) ∧
    (g t).inner x (frame v x) (frame v x) ≤ C * ‖v‖ ^ 2
  rw [← heval (t, x) (aHh hx) v v]
  exact hbounds (t, x) ⟨ht, hx⟩ v
theorem cz7 {g : RiemannianMetric n M}
    (D : aO g) (x : M) (u v : Qa (𝓡 n) x) :
    |D.e4 x u v| ≤ (n : ℝ) * D.iQ x *
      g.cV x u * g.cV x v := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let ι := Fin (Module.finrank ℝ (Qa (𝓡 n) x))
  let b := g.orthonormalBasis x
  obtain ⟨R, hR⟩ := cmH D x
  let r (p i q j : ι) := D.jW x (b p) (b i) (b q) (b j)
  let N := ∑ p : ι, ∑ i : ι, ∑ q : ι, ∑ j : ι, r p i q j ^ 2
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have fI6 : D.iQ x ^ 2 = N := Real.sq_sqrt hN
  have bz3 : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  have hpair (w : Qa (𝓡 n) x) : g.inner x w w = ‖w‖ ^ 2 :=
    real_inner_self_eq_norm_sq w
  have hnorm (w : Qa (𝓡 n) x) : g.cV x w = ‖w‖ := by
    rw [RiemannianMetric.cV, hpair, Real.sqrt_sq (norm_nonneg _)]
  have azW (w : Qa (𝓡 n) x) :
      ∑ p : ι, (b.repr w p) ^ 2 = ‖w‖ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_sq_inner_right w
  have hexpand (i : ι) : D.jW x u (b i) v (b i) =
      ∑ p : ι, ∑ q : ι, (b.repr u p * b.repr v q) * r p i q i := by
    change g.inner x (D.curvature x u (b i) (b i)) v = _
    rw [← hR]
    nth_rw 1 [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [r, aO.jW]
    rw [hR]
    ring
  have sO (i : ι) : (∑ pq : ι × ι, r pq.1 i pq.2 i ^ 2) ≤ N := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro p _
    have hi := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
        show 0 ≤ ∑ q : ι, ∑ k : ι, r p j q k ^ 2 by positivity)
      (Finset.mem_univ i)
    apply le_trans _ hi
    apply Finset.sum_le_sum
    intro q _
    exact Finset.single_le_sum (fun k _ => sq_nonneg (r p i q k)) (Finset.mem_univ i)
  have aiL : (∑ pq : ι × ι, (b.repr u pq.1 * b.repr v pq.2) ^ 2) =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [azW, azW]
  have hterm (i : ι) : |D.jW x u (b i) v (b i)| ≤
      D.iQ x * ‖u‖ * ‖v‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun pq => b.repr u pq.1 * b.repr v pq.2) (fun pq => r pq.1 i pq.2 i)
    rw [aiL] at hcs
    have hle := mul_le_mul_of_nonneg_left (sO i) (by positivity : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2)
    have aek : D.jW x u (b i) v (b i) ^ 2 ≤
        (D.iQ x * ‖u‖ * ‖v‖) ^ 2 := by
      rw [hexpand]
      rw [Fintype.sum_prod_type] at hcs
      calc
        _ ≤ (‖u‖ ^ 2 * ‖v‖ ^ 2) * N := hcs.trans hle
        _ = _ := by rw [mul_pow, mul_pow, fI6]; ring
    have hright : 0 ≤ D.iQ x * ‖u‖ * ‖v‖ := by positivity
    nlinarith only [aek, sq_abs (D.jW x u (b i) v (b i)),
      abs_nonneg (D.jW x u (b i) v (b i)), hright]
  have hdim : Fintype.card ι = n := by
    simp only [ι, Fintype.card_fin]
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n)) x, finrank_euclideanSpace_fin]
  calc
    |D.e4 x u v| = |∑ i : ι, D.jW x u (b i) v (b i)| := rfl
    _ ≤ ∑ i : ι, |D.jW x u (b i) v (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, D.iQ x * ‖u‖ * ‖v‖ :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, hdim, nsmul_eq_mul, hnorm]; ring
theorem o46
    {T C : ℝ} (hT : 0 < T) (F : bY n M (Set.Ico 0 T))
    (hRm : ∀ t ∈ Set.Ico 0 T, ∀ x : M,
      (F.connection t).iQ x ≤ C) :
    let a : ℝ := 2 * (n : ℝ) * max C 0
    (∀ t ∈ Set.Ico 0 T, ∀ x : M, ∀ v : Qa (𝓡 n) x,
      Real.exp (-(a * T)) * (F.metric 0).inner x v v ≤ (F.metric t).inner x v v ∧
      (F.metric t).inner x v v ≤ Real.exp (a * T) * (F.metric 0).inner x v v) ∧
    ∀ x : M, ∀ u v : Qa (𝓡 n) x,
      (∀ s ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico 0 T,
        |(F.metric t).inner x u v - (F.metric s).inner x u v| ≤
          a * Real.exp (a * T) * |t - s| *
            (F.metric 0).cV x u * (F.metric 0).cV x v) ∧
      ∃ L : ℝ,
        Filter.Tendsto (fun t => (F.metric t).inner x u v) (𝓝[Set.Iio T] T) (𝓝 L) ∧
        ∀ t ∈ Set.Ico 0 T,
          |(F.metric t).inner x u v - L| ≤
            a * Real.exp (a * T) * (T - t) *
              (F.metric 0).cV x u * (F.metric 0).cV x v := by
  let a : ℝ := 2 * (n : ℝ) * max C 0
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  have hnonneg (g : RiemannianMetric n M) (x : M)
      (w : Qa (𝓡 n) x) : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact le_of_lt (g.pos x w hw)
  have fiW (g : RiemannianMetric n M) (x : M)
      (w : Qa (𝓡 n) x) : 0 ≤ g.cV x w := Real.sqrt_nonneg _
  have apU (t : ℝ) (ht : t ∈ Set.Ico 0 T) (x : M)
      (u v : Qa (𝓡 n) x) :
      |-2 * (F.connection t).e4 x u v| ≤
        a * (F.metric t).cV x u * (F.metric t).cV x v := by
    have hu := fiW (F.metric t) x u
    have hv := fiW (F.metric t) x v
    calc
      _ = 2 * |(F.connection t).e4 x u v| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ((n : ℝ) * (F.connection t).iQ x *
          (F.metric t).cV x u * (F.metric t).cV x v) :=
        mul_le_mul_of_nonneg_left (cz7 _ x u v) (by norm_num)
      _ = (2 * (n : ℝ) * (F.connection t).iQ x) *
          (F.metric t).cV x u * (F.metric t).cV x v := by ring
      _ ≤ _ := by
        dsimp only [a]
        gcongr
        exact (hRm t ht x).trans (le_max_left _ _)
  have hdiag (t : ℝ) (ht : t ∈ Set.Ico 0 T) (x : M)
      (w : Qa (𝓡 n) x) :
      Real.exp (-(a * T)) * (F.metric 0).inner x w w ≤ (F.metric t).inner x w w ∧
      (F.metric t).inner x w w ≤ Real.exp (a * T) * (F.metric 0).inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    have hp (s : ℝ) : 0 < (F.metric s).inner x w w := (F.metric s).pos x w hw
    have vSQ (s : ℝ) (hs : s ∈ Set.Ico 0 T) :
        ‖(-2 * (F.connection s).e4 x w w) / (F.metric s).inner x w w‖ ≤ a := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp s)]
      apply (div_le_iff₀ (hp s)).2
      calc
        _ ≤ a * (F.metric s).cV x w * (F.metric s).cV x w := apU s hs x w w
        _ = a * ((F.metric s).cV x w) ^ 2 := by ring
        _ = _ := by rw [RiemannianMetric.cV, Real.sq_sqrt (hp s).le]
    have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (F.equation s hs x w w).log (ne_of_gt (hp s))) vSQ
      (convex_Ico 0 T) h0 ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hl
    have hlog := abs_le.mp hl
    have hat : a * t ≤ a * T := mul_le_mul_of_nonneg_left ht.2.le ha
    constructor
    · have hh : -(a * T) + Real.log ((F.metric 0).inner x w w) ≤
          Real.log ((F.metric t).inner x w w) := by linarith [hlog.1, hat]
      simpa only [Real.exp_add, Real.exp_log (hp 0), Real.exp_log (hp t)] using Real.exp_le_exp.mpr hh
    · have hh : Real.log ((F.metric t).inner x w w) ≤
          a * T + Real.log ((F.metric 0).inner x w w) := by linarith [hlog.2, hat]
      simpa only [Real.exp_add, Real.exp_log (hp 0), Real.exp_log (hp t)] using Real.exp_le_exp.mpr hh
  refine ⟨hdiag, ?_⟩
  intro x u v
  let A := Real.exp (a * T)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have o47 (t : ℝ) (ht : t ∈ Set.Ico 0 T) (w : Qa (𝓡 n) x) :
      (F.metric t).cV x w ≤ Real.sqrt A * (F.metric 0).cV x w := by
    dsimp only [RiemannianMetric.cV]
    have hs := Real.sqrt_le_sqrt (hdiag t ht x w).2
    rw [Real.sqrt_mul hA] at hs
    exact hs
  have hprod (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
      (F.metric t).cV x u * (F.metric t).cV x v ≤
        A * (F.metric 0).cV x u * (F.metric 0).cV x v := by
    calc
      _ ≤ (Real.sqrt A * (F.metric 0).cV x u) *
          (Real.sqrt A * (F.metric 0).cV x v) :=
        mul_le_mul (o47 t ht u) (o47 t ht v)
          (fiW _ _ _) (mul_nonneg (Real.sqrt_nonneg _) (fiW _ _ _))
      _ = (Real.sqrt A) ^ 2 * (F.metric 0).cV x u *
          (F.metric 0).cV x v := by ring
      _ = _ := by rw [Real.sq_sqrt hA]
  let K : ℝ := a * A * (F.metric 0).cV x u * (F.metric 0).cV x v
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg ha hA)
    (fiW _ _ _)) (fiW _ _ _)
  have hbound (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
      ‖-2 * (F.connection t).e4 x u v‖ ≤ K := by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ a * (F.metric t).cV x u * (F.metric t).cV x v := apU t ht x u v
      _ ≤ K := by
        dsimp only [K]
        nlinarith only [mul_le_mul_of_nonneg_left (hprod t ht) ha]
  have zO : Qy ⟨K, hK⟩ (fun t => (F.metric t).inner x u v) (Set.Ico 0 T) :=
    (convex_Ico 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => F.equation t ht x u v) (fun t ht => hbound t ht)
  constructor
  · intro s hs t ht
    have hh := zO.dist_le_mul s hs t ht
    change |(F.metric s).inner x u v - (F.metric t).inner x u v| ≤ K * dist s t at hh
    rw [Real.dist_eq, abs_sub_comm] at hh
    have htime : |s - t| = |t - s| := abs_sub_comm _ _
    rw [htime] at hh
    calc
      _ ≤ K * |t - s| := hh
      _ = a * A * |t - s| * (F.metric 0).cV x u *
          (F.metric 0).cV x v := by dsimp only [K]; ring
  · obtain ⟨f, hf, heq⟩ := zO.extend_real
    refine ⟨f T, ?_, ?_⟩
    · have ae3 : ∀ᶠ t in 𝓝[Set.Iio T] T, t ∈ Set.Ico 0 T := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds] with t ht hpos
        exact ⟨hpos.le, ht⟩
      apply (hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [ae3] with t ht
      exact (heq ht).symm
    · intro t ht
      have hh := hf.dist_le_mul t T
      rw [← heq ht] at hh
      change |(F.metric t).inner x u v - f T| ≤ K * dist t T at hh
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2.le), neg_sub] at hh
      calc
        _ ≤ K * (T - t) := hh
        _ = a * A * (T - t) * (F.metric 0).cV x u *
            (F.metric 0).cV x v := by dsimp only [K]; ring
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle BigOperators
universe u v
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem cR3 {g : RiemannianMetric n M}
    (D : aO g) (x : M) (u v : Qa (𝓡 n) x)
    {ι : Type v} [Fintype ι] (b : Module.Basis ι ℝ (Qa (𝓡 n) x)) :
    D.e4 x u v = ∑ k, b.repr (D.curvature x (b k) u v) k := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨R, hR⟩ := cmH D x
  let A : Qa (𝓡 n) x →ₗ[ℝ] Qa (𝓡 n) x := {
    toFun := fun w => R w u v
    map_add' := fun w z => by simp only [map_add, LinearMap.add_apply]
    map_smul' := fun c w => by
      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hA (w : Qa (𝓡 n) x) : A w = D.curvature x w u v := hR w u v
  let c := g.orthonormalBasis x
  have hdiag : (∑ j, c.toBasis.repr (A (c j)) j) =
      ∑ i, b.repr (A (b i)) i := by
    calc
      _ = ∑ j, ∑ i, b.repr (c j) i * c.toBasis.repr (A (b i)) j := by
        apply Finset.sum_congr rfl
        intro j _
        conv_lhs => rw [← b.sum_repr (c j)]
        simp only [map_sum, map_smul, Finset.sum_apply',
          Finsupp.smul_apply, smul_eq_mul]
      _ = ∑ i, ∑ j, b.repr (c j) i * c.toBasis.repr (A (b i)) j :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact b.sum_repr_mul_repr c.toBasis (A (b i)) i
  calc
    D.e4 x u v = ∑ j, c.toBasis.repr (A (c j)) j := by
      change (∑ j, g.inner x (D.curvature x u (c j) (c j)) v) = _
      apply Finset.sum_congr rfl
      intro j _
      have hswap : D.curvature x u (c j) v = -D.curvature x (c j) u v := by
        delta aO.curvature
        exact bLa D _ _ _ x
      rw [ikC, hswap, map_neg, neg_neg,
        c.coe_toBasis_repr_apply, c.repr_apply_apply, hA]
      rfl
    _ = ∑ i, b.repr (A (b i)) i := hdiag
    _ = _ := by simp only [hA]
theorem vSR
    {J J' : Set ℝ} (F : bY n M J) (F' : bY n M J')
    {t : ℝ} (ht : t ∈ J ∩ J') (x : M)
    {ι : Type v} [Fintype ι] (b : Module.Basis ι ℝ (Qa (𝓡 n) x))
    (u v : Qa (𝓡 n) x) :
    Qw
      (fun s => (F.metric s).inner x u v - (F'.metric s).inner x u v)
      (-2 * ∑ k, b.repr ((F.connection t).curvature x (b k) u v -
        (F'.connection t).curvature x (b k) u v) k) (J ∩ J') t := by
  have hd := ((F.equation t ht.1 x u v).mono Set.inter_subset_left).sub
    ((F'.equation t ht.2 x u v).mono Set.inter_subset_right)
  rw [cR3 (F.connection t) x u v b,
    cR3 (F'.connection t) x u v b] at hd
  apply hd.congr_deriv
  simp only [map_sub, Finsupp.sub_apply, Finset.sum_sub_distrib]
  ring
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
open Poincare.Geometry.avP.Operator Poincare.aPh
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem mhu (D : aO g)
    (hD : D.adt) (x : M) (u v w z : Qa (𝓡 3) x) :
    D.jW x u v w z = -D.jW x v u w z := by
  calc
    D.jW x u v w z = D.jW x w z u v :=
      (hD.2.2.2.1 x u v w z).2.1
    _ = -D.jW x w z v u := (hD.2.2.2.1 x w z u v).1
    _ = -D.jW x v u w z :=
      congrArg Neg.neg (hD.2.2.2.1 x w z v u).2.1
theorem jCI
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 3) ℝ (Qa (𝓡 3) x),
    D.a1j x =
      (eHy
        (fun i j k l => D.jW x (b i) (b j) (b k) (b l))
        (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1)).eigenvalues
          (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) 2 := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  obtain ⟨A, hA⟩ := hD.1.1 x
  have heq (u v w z : Qa (𝓡 3) x) :
      A ![u, v, w, z] = D.jW x u v w z := (hA ![u, v, w, z]).symm
  have fO : ∀ u v w z, A ![u, v, w, z] = -A ![v, u, w, z] := by
    simpa only [heq] using mhu D hD x
  have hlast : ∀ u v w z, A ![u, v, w, z] = -A ![u, v, z, w] := by
    intro u v w z
    simpa only [heq] using (hD.2.2.2.1 x u v w z).1
  have hpair : ∀ u v w z, A ![u, v, w, z] = A ![w, z, u, v] := by
    intro u v w z
    simpa only [heq] using (hD.2.2.2.1 x u v w z).2.1
  have hinner (u v : Qa (𝓡 3) x) : inner ℝ u v = g.inner x u v := rfl
  simpa only [heq, hinner, a1j, afl, and_assoc] using
    nO4 A b fO hlast hpair
theorem fW2 [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 3) ℝ (Qa (𝓡 3) x),
    D.aF x =
      2 * LinearMap.trace ℝ (Qb ℝ (Fin 3))
        (bBQ (fun i j k l => D.jW x (b i) (b j) (b k) (b l))) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  have hswap (u v : Qa (𝓡 3) x) :
      D.jW x u v u v = D.jW x v u v u := by
    rw [mhu D hD x, (hD.2.2.2.1 x v u u v).1, neg_neg]
  rw [← nO8 _
    (fun i j k l => mhu D hD x (b i) (b j) (b k) (b l))
    (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).1)]
  let c := g.orthonormalBasis x
  have htrace (v : Qa (𝓡 3) x) :
      (∑ i, D.jW x (b i) v (b i) v) =
        ∑ j, D.jW x (c j) v (c j) v :=
    bRM (D.a3N x v v) b c
  change (∑ i, ∑ j, D.jW x (c i) (c j) (c i) (c j)) = _
  symm
  rw [Finset.sum_comm]
  simp_rw [htrace]
  rw [Finset.sum_comm]
  simp_rw [hswap, htrace]
  exact Finset.sum_comm
theorem qaL [T2Space M]
    (D : aO g) (hD : D.adt) (x : M) (t : ℝ) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 3) ℝ (Qa (𝓡 3) x),
    bBQ (fun i j k l => D.jW x (b i) (b j) (b k) (b l)) ∈
        region (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) t ↔
      (D.aF x / 2, D.agn x) ∈ b2C t := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  let R := fun i j k l => D.jW x (b i) (b j) (b k) (b l)
  have hsymm := eHy R
    (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1)
  have htrace : LinearMap.trace ℝ (Qb ℝ (Fin 3)) (bBQ R) =
      D.aF x / 2 := by
    linarith [fW2 D hD x b]
  dsimp only [R] at htrace
  have asM := jCI D hD x b
  constructor
  · rintro ⟨h, hm⟩
    simpa only [htrace, ← asM, agn] using hm
  · intro hm
    refine ⟨hsymm, ?_⟩
    simpa only [htrace, ← asM, agn] using hm
theorem yUj [T2Space M]
    (D : aO g) (hD : D.adt) (x : M)
    {t : ℝ} (ht : 0 ≤ t) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 3) ℝ (Qa (𝓡 3) x),
      (1 + t) • bBQ
          (fun i j k l => D.jW x (b i) (b j) (b k) (b l)) ∈
        region (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) 0 →
      0 < D.agn x →
        2 * D.agn x *
          (Real.log (D.agn x) + Real.log (1 + t) - 3) ≤
            D.aF x := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b abK
  have hmem := (j1A _ ht _).mpr abK
  have hsymm := eHy
    (fun i j k l => D.jW x (b i) (b j) (b k) (b l))
    (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1)
  have h := yUI _ ht hsymm hmem
  have asM := jCI D hD x b
  have hscalar := fW2 D hD x b
  dsimp only at h
  simpa only [← asM, ← hscalar, agn] using h
end PoincareMT.aO
end
section
set_option autoImplicit true
namespace Poincare.aPh
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped _root_.Topology ContDiff
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : Qg (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qi ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance : Qc (E →L[ℝ] E) :=
  (inferInstance : MetricSpace (E →L[ℝ] E)).toUniformSpace.toTopologicalSpace
local instance : AddCommGroup (E →L[ℝ] E) :=
  (inferInstance : Qg (E →L[ℝ] E)).toAddCommGroup
local instance : Module ℝ (E →L[ℝ] E) :=
  (inferInstance : Qi ℝ (E →L[ℝ] E)).toModule
private theorem mco {A : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) : (bwo A).IsSymmetric := by
  unfold bwo
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact ((hA.mul_of_commute hA (Commute.refl A)).smul (by simp) |>.sub
    (hA.smul (by simp))).add (LinearMap.IsSymmetric.one.smul (by simp))
private theorem mcp
    {A : E →L[ℝ] E} (hA : A.toLinearMap.IsSymmetric) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → E →L[ℝ] E,
      γ 0 = A ∧
      (∀ t, (γ t).toLinearMap.IsSymmetric) ∧
      ∀ t ∈ Icc (-ε) ε, Qw γ
        (bwo (γ t).toLinearMap).toContinuousLinearMap (Icc (-ε) ε) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let S := ↥(selfAdjoint.submodule ℝ (E →L[ℝ] E))
  let ι : S →L[ℝ] (E →L[ℝ] E) := (selfAdjoint.submodule ℝ (E →L[ℝ] E)).subtypeL
  let π : (E →L[ℝ] E) →L[ℝ] S :=
    (show (E →L[ℝ] E) →ₗ[ℝ] S from selfAdjointPart ℝ).toContinuousLinearMap
  let f : S → S := fun B => π (bwo (ι B).toLinearMap).toContinuousLinearMap
  have hf : ContDiff ℝ 1 f :=
    (ContinuousLinearMap.contDiff π).comp ((mcq.of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)).comp ι.contDiff)
  have iCb (B : S) : ι (f B) =
      (bwo (ι B).toLinearMap).toContinuousLinearMap := by
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (mco
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp B.property))).coe_selfAdjointPart_apply ℝ
  let A₀ : S := ⟨A, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA⟩
  obtain ⟨r, ε, Z, L, hr, hε, hZ, _⟩ :=
    Poincare.ODE.Parameter.p3z
      (hf.contDiffAt (x := A₀)) (U := univ) (Filter.univ_mem)
  obtain ⟨hZ₀, hd, _⟩ := hZ A₀ (Metric.mem_closedBall_self hr.le)
  refine ⟨ε, hε, fun t => ι (Z A₀ t), ?_, ?_, ?_⟩
  · simp only [hZ₀]
    rfl
  · intro t
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (Z A₀ t).property
  · intro t ht
    convert! ι.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht) using 1
    exact (iCb _).symm
theorem yUu
    (hn : Module.finrank ℝ E = 3) {t : ℝ} (ht : 0 ≤ t)
    {A : E →L[ℝ] E} (hA : A ∈ cT2 hn 0)
    (l : (E →L[ℝ] E) →L[ℝ] ℝ)
    (hsupport : ∀ B ∈ cT2 hn 0, l (B - A) ≤ 0) :
    l ((1 + t)⁻¹ • (A + (bwo A.toLinearMap).toContinuousLinearMap)) ≤ 0 := by
  obtain ⟨ε, hε, γ, hγ₀, hsymm, hd⟩ := mcp hA.1
  have hsub : Icc 0 ε ⊆ Icc (-ε) ε := Icc_subset_Icc (by linarith) le_rfl
  have hc : Qn γ (Icc 0 ε) :=
    fun s hs => ((hd s (hsub hs)).mono hsub).continuousWithinAt
  have hinv : ∀ s ∈ Icc 0 ε, (γ s).toLinearMap ∈ region hn s := by
    apply yUn hn (A := fun s => (γ s).toLinearMap)
      (by norm_num) hε.le
      (fun v => (ContinuousLinearMap.apply ℝ E v).continuous.comp_continuousOn hc)
      (fun s _ => hsymm s)
    · intro s hs v
      have hds := (hd s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1]) hs.2)
      simpa using hds.clm_apply (hasDerivAt_const s v)
    · simpa only [hγ₀] using (qaV hn 0 A).mp hA
  have o7 : ∀ s ∈ Icc 0 ε, (1 + s) • γ s ∈ cT2 hn 0 := by
    intro s hs
    exact (j1A hn hs.1 (γ s).toLinearMap).mp (hinv s hs)
  have hd₀ : Qj γ
      (bwo A.toLinearMap).toContinuousLinearMap 0 := by
    simpa only [hγ₀] using
      (hd 0 ⟨by linarith, hε.le⟩).hasDerivAt (Icc_mem_nhds (by linarith) hε)
  have abK : Qj (fun s => (1 + s) • γ s)
      (A + (bwo A.toLinearMap).toContinuousLinearMap) 0 := by
    convert!
      ((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0)).smul hd₀
      using 1
    simp [hγ₀, add_comm]
  have hscalar : Qj (fun s => l ((1 + s) • γ s - A))
      (l (A + (bwo A.toLinearMap).toContinuousLinearMap)) 0 :=
    l.hasFDerivAt.comp_hasDerivAt 0 (abK.sub_const A)
  have hmax : IsMaxOn (fun s => l ((1 + s) • γ s - A)) (Icc 0 ε) 0 := by
    intro s hs
    change l ((1 + s) • γ s - A) ≤ l ((1 + 0) • γ 0 - A)
    simpa only [add_zero, one_smul, hγ₀, sub_self, map_zero] using
      hsupport _ (o7 s hs)
  have hcone : ε - 0 ∈ posTangentConeAt (Icc (0 : ℝ) ε) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc 0 ε).segment_subset ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩)
  have h := hmax.localize.hasFDerivWithinAt_nonpos
    hscalar.hasDerivWithinAt.hasFDerivWithinAt hcone
  change (ε - 0) * l (A + (bwo A.toLinearMap).toContinuousLinearMap) ≤ 0 at h
  have atw : l (A + (bwo A.toLinearMap).toContinuousLinearMap) ≤ 0 := by
    nlinarith
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) atw
end
end Poincare.aPh
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter Function Polynomial
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ljz (q : M → ℝ) (A b epsilon t : ℝ) (x : M) :
    Qj
      (fun s : ℝ ↦ epsilon * Real.exp (-A * s) *
        expNegInvGlue (q x + b * s))
      (epsilon * Real.exp (-A * t) *
        (-A * expNegInvGlue (q x + b * t) +
          b * deriv expNegInvGlue (q x + b * t))) t := by
  have harg : Qj (fun s : ℝ ↦ q x + b * s) b t := by
    have hlin : Qj (fun s : ℝ ↦ b * s) b t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul b
    simpa only [Pi.add_apply, zero_add] using! (hasDerivAt_const t (q x)).add hlin
  have hψ : Qj (fun s : ℝ ↦ expNegInvGlue (q x + b * s))
      (deriv expNegInvGlue (q x + b * t) * b) t := by
    have hbase : Qj expNegInvGlue
        (deriv expNegInvGlue (q x + b * t)) (q x + b * t) := by
      exact ((contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).1
        (q x + b * t)).hasDerivAt
    exact hbase.comp t harg
  have he : Qj (fun s : ℝ ↦ Real.exp (-A * s))
      (-A * Real.exp (-A * t)) t := by
    convert ((hasDerivAt_id t).const_mul (-A)).exp using 1 <;> simp only [id_eq] <;> ring
  have hc : Qj (fun s : ℝ ↦ epsilon * Real.exp (-A * s))
      (epsilon * (-A * Real.exp (-A * t))) t := by
    have hfun : (fun s : ℝ ↦ epsilon * Real.exp (-A * s)) =
        (fun x : ℝ ↦ epsilon) * (fun s : ℝ ↦ Real.exp (-A * s)) := by
      funext s
      rfl
    rw [hfun]
    simpa only [zero_mul, zero_add] using (hasDerivAt_const t epsilon).mul he
  have hfun : (fun s : ℝ ↦ epsilon * Real.exp (-A * s) *
      expNegInvGlue (q x + b * s)) =
      (fun s : ℝ ↦ epsilon * Real.exp (-A * s)) *
        (fun s : ℝ ↦ expNegInvGlue (q x + b * s)) := by
    funext s
    rfl
  rw [hfun]
  convert! hc.mul hψ using 1 <;>
    first | (funext s; rfl) | ring
theorem uZc
    {g : RiemannianMetric n M} (D : aO g) {U : Set M}
    {q : M → ℝ} (hU : IsOpen U)
    (hq : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U)
    (A b epsilon t : ℝ) {x : M} (hx : x ∈ U) :
    D.laplacian (fun y ↦ epsilon * Real.exp (-A * t) *
        expNegInvGlue (q y + b * t)) x =
      epsilon * Real.exp (-A * t) *
        (deriv expNegInvGlue (q x + b * t) * D.laplacian q x +
          deriv (deriv expNegInvGlue) (q x + b * t) * aOX g q x) := by
  let c : ℝ := epsilon * Real.exp (-A * t)
  let φ : ℝ → ℝ := fun s ↦ c * expNegInvGlue (s + b * t)
  have harg : ContDiff ℝ ∞ (fun s : ℝ ↦ s + b * t) :=
    contDiff_id.add contDiff_const
  have hφ : ContDiff ℝ ∞ φ := by
    exact contDiff_const.mul (expNegInvGlue.contDiff.comp harg)
  have h := c7B D hU hq hφ hx
  have hφ1 : deriv φ (q x) = c * deriv expNegInvGlue (q x + b * t) := by
    change deriv (fun s : ℝ ↦ c * expNegInvGlue (s + b * t)) (q x) = _
    have hbase : Qj expNegInvGlue
        (deriv expNegInvGlue (q x + b * t)) (q x + b * t) := by
      exact ((contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).1
        (q x + b * t)).hasDerivAt
    have hcomp : Qj (fun s : ℝ ↦ expNegInvGlue (s + b * t))
        (deriv expNegInvGlue (q x + b * t)) (q x) :=
      hbase.comp_add_const (q x) (b * t)
    have hfun : (fun s : ℝ ↦ c * expNegInvGlue (s + b * t)) =
        (fun x : ℝ ↦ c) * (fun s : ℝ ↦ expNegInvGlue (s + b * t)) := by
      funext s
      simp only [Pi.mul_apply]
    rw [hfun]
    simpa only [zero_mul, zero_add] using ((hasDerivAt_const (q x) c).mul hcomp).deriv
  have hφ2 : deriv (deriv φ) (q x) =
      c * deriv (deriv expNegInvGlue) (q x + b * t) := by
    have fO : deriv φ = fun s ↦ c * deriv expNegInvGlue (s + b * t) := by
      funext s
      change deriv (fun r : ℝ ↦ c * expNegInvGlue (r + b * t)) s = _
      have hbase : Qj expNegInvGlue
          (deriv expNegInvGlue (s + b * t)) (s + b * t) := by
        exact ((contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).1
          (s + b * t)).hasDerivAt
      have hcomp : Qj (fun r : ℝ ↦ expNegInvGlue (r + b * t))
          (deriv expNegInvGlue (s + b * t)) s :=
        hbase.comp_add_const s (b * t)
      have hfun : (fun r : ℝ ↦ c * expNegInvGlue (r + b * t)) =
          (fun x : ℝ ↦ c) * (fun r : ℝ ↦ expNegInvGlue (r + b * t)) := by
        funext r
        simp only [Pi.mul_apply]
      rw [hfun]
      simpa only [zero_mul, zero_add] using ((hasDerivAt_const s c).mul hcomp).deriv
    rw [fO]
    have hbase : Qj (deriv expNegInvGlue)
        (deriv (deriv expNegInvGlue) (q x + b * t)) (q x + b * t) := by
      have hderiv : Differentiable ℝ (deriv expNegInvGlue) :=
        (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2.differentiable
          (by norm_num)
      exact (hderiv (q x + b * t)).hasDerivAt
    have hcomp : Qj (fun r : ℝ ↦ deriv expNegInvGlue (r + b * t))
        (deriv (deriv expNegInvGlue) (q x + b * t)) (q x) :=
      hbase.comp_add_const (q x) (b * t)
    have hfun : (fun r : ℝ ↦ c * deriv expNegInvGlue (r + b * t)) =
        (fun x : ℝ ↦ c) * (fun r : ℝ ↦ deriv expNegInvGlue (r + b * t)) := by
      funext r
      simp only [Pi.mul_apply]
    rw [hfun]
    simpa only [zero_mul, zero_add] using ((hasDerivAt_const (q x) c).mul hcomp).deriv
  rw [hφ1, hφ2] at h
  convert h using 1 <;> simp [φ, c, mul_assoc, mul_left_comm, mul_comm] <;> ring
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uZn (D : aO g)
    {k : ℕ} {S : r6 n M k} (hS : vX S)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (W : Fin k → (y : M) → Qa (𝓡 n) y)
    (hW : ∀ i, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (W i)) U)
    (hDW : ∀ i, D.connection (W i) x = 0)
    (hker : ∀ i z, S x (Function.update (fun j ↦ W j x) i z) = 0)
    (hmin : IsLocalMin (fun y ↦ S y (fun i ↦ W i y)) x) :
    0 ≤ D.agS S x (fun i ↦ W i x) := by
  classical
  let e := trivializationAt (Qb ℝ (Fin n))
    (Qa (𝓡 n) : M → Type _) x
  let O := U ∩ e.baseSet
  have hO : IsOpen O := hU.inter e.open_baseSet
  have xQ : x ∈ O := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let Smooth (Z : (y : M) → Qa (𝓡 n) y) :=
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% Z) O
  have hWO (i : Fin k) : Smooth (W i) := (hW i).mono inter_subset_left
  have hE (a : Qa (𝓡 n) x) :
      Smooth (FiberBundle.extend (Qb ℝ (Fin n)) a) :=
    (avC a).mono inter_subset_right
  have c0z {r : ℕ} {Z : (y : M) → Qa (𝓡 n) y}
      {V : Fin r → (y : M) → Qa (𝓡 n) y}
      (hZ : Smooth Z) (hV : ∀ i, Smooth (V i)) :
      ∀ i, Smooth ((Fin.cons Z V : Fin (r + 1) →
        (y : M) → Qa (𝓡 n) y) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hZ
    | succ i => exact hV i
  have oLQ {r : ℕ} {V : Fin r → (y : M) → Qa (𝓡 n) y}
      {Z : (y : M) → Qa (𝓡 n) y}
      (hV : ∀ i, Smooth (V i)) (hZ : Smooth Z) (i : Fin r) :
      ∀ j, Smooth (Function.update V i Z j) := by
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hZ
    · simpa only [Function.update_of_ne h] using hV j
  have b0Y {r : ℕ} (Z : (y : M) → Qa (𝓡 n) y)
      (V : Fin r → (y : M) → Qa (𝓡 n) y) (y : M) :
      (fun i ↦ (Fin.cons Z V : Fin (r + 1) →
        (z : M) → Qa (𝓡 n) z) i y) =
        Fin.cons (Z y) (fun i ↦ V i y) := by
    funext i
    cases i using Fin.cases <;> rfl
  have ffL {r : ℕ} (V : Fin r → (y : M) → Qa (𝓡 n) y)
      (i : Fin r) (Z : (y : M) → Qa (𝓡 n) y) (y : M) :
      (fun j ↦ Function.update V i Z j y) =
        Function.update (fun j ↦ V j y) i (Z y) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  have car {r : ℕ} {T : r6 n M r}
      (hT : vX T)
      {Z : (y : M) → Qa (𝓡 n) y}
      {V : Fin r → (y : M) → Qa (𝓡 n) y}
      (hZ : Smooth Z) (hV : ∀ i, Smooth (V i)) {y : M} (hy : y ∈ O) :
      mvfderiv (𝓡 n) (fun z ↦ T z (fun i ↦ V i z)) y (Z y) =
        D.j7 T y (Fin.cons (Z y) (fun i ↦ V i y)) +
          ∑ i, T y (Function.update (fun j ↦ V j y) i
            (D.connection (V i) y (Z y))) := by
    have he := bWh D hT hO (c0z hZ hV) hy
    rw [b0Y] at he
    simp only [aHm, Fin.cons_zero, Fin.cons_succ] at he
    exact sub_eq_iff_eq_add.mp he
  have hzero {r : ℕ} {T : r6 n M r}
      (hT : vX T) (v : Fin r → Qa (𝓡 n) x)
      (i : Fin r) (hi : v i = 0) : T x v = 0 := by
    obtain ⟨A, hA⟩ := hT.1 x
    rw [hA]
    exact A.map_coord_zero i hi
  let K := D.j7 S
  have hK : vX K := aBA D hS
  have a0F (a : Qa (𝓡 n) x) (i : Fin k) :
      K x (Fin.cons a (Function.update (fun j ↦ W j x) i 0)) = 0 := by
    apply hzero hK _ i.succ
    simp only [Fin.cons_succ, Function.update_self]
  let f := fun y ↦ S y (fun i ↦ W i y)
  have hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f O := hS.2 O hO W hWO
  have g6d (a : Qa (𝓡 n) x) :
      mvfderiv (𝓡 n) f x a = K x (Fin.cons a (fun i ↦ W i x)) := by
    have he := car hS (hE a) hWO xQ
    simp only [FiberBundle.extend_apply_self] at he
    have hs : (∑ i, S x (Function.update (fun j ↦ W j x) i
        (D.connection (W i) x a))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hker i _
    rw [hs] at he
    simpa only [add_zero, K, f] using! he
  have kJ (a : Qa (𝓡 n) x) :
      0 ≤ D.aaC S 2 x
        (Fin.cons a (Fin.cons a (fun i ↦ W i x))) := by
    let Y := FiberBundle.extend (Qb ℝ (Fin n)) a
    have hY : Smooth Y := hE a
    let C (i : Fin k) := fun y ↦ D.connection (W i) y (Y y)
    have hC (i : Fin k) : Smooth (C i) := by
      intro y hy
      apply ContMDiffAt.contMDiffWithinAt
      apply cAo g (C i)
      intro b
      let q := trivializationAt (Qb ℝ (Fin n))
        (Qa (𝓡 n) : M → Type _) y
      have hyq : y ∈ O ∩ q.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
      exact (b5J D (hO.inter q.open_baseSet)
        (hY.mono inter_subset_left) ((hWO i).mono inter_subset_left)
        ((avC b).mono inter_subset_right)).contMDiffAt
          ((hO.inter q.open_baseSet).mem_nhds hyq)
    have hCx (i : Fin k) : C i x = 0 := by simp only [C, hDW, zero_apply]
    let p := fun y ↦ K y (Fin.cons (Y y) (fun i ↦ W i y))
    let q (i : Fin k) := fun y ↦ S y (Function.update (fun j ↦ W j y) i (C i y))
    have hp : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ p O := by
      simpa only [b0Y] using hK.2 O hO (Fin.cons Y W) (c0z hY hWO)
    have hq (i : Fin k) : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q i) O := by
      simpa only [ffL] using
        hS.2 O hO (Function.update W i (C i)) (oLQ hWO (hC i) i)
    have fO : (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) =ᶠ[𝓝 x] (p + ∑ i, q i) := by
      filter_upwards [hO.mem_nhds xQ] with y hy
      have he := car hS hY hWO hy
      simpa only [Pi.add_apply, Finset.sum_apply, f, K, C, p, q] using! he
    have hdp : mvfderiv (𝓡 n) p x (Y x) =
        D.j7 K x
          (Fin.cons (Y x) (Fin.cons (Y x) (fun i ↦ W i x))) +
        K x (Fin.cons (D.connection Y x (Y x)) (fun i ↦ W i x)) := by
      have he := car hK hY (c0z hY hWO) xQ
      simp only [b0Y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.update_cons_zero, ← Fin.cons_update] at he
      have hs : (∑ i, K x (Fin.cons (Y x) (Function.update (fun j ↦ W j x) i
          (D.connection (W i) x (Y x))))) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simpa only [hDW, zero_apply] using a0F (Y x) i
      simpa only [hs, add_zero, p] using! he
    have hdq (i : Fin k) : mvfderiv (𝓡 n) (q i) x (Y x) = 0 := by
      have he := car hS hY (oLQ hWO (hC i) i) xQ
      simp only [ffL, hCx] at he
      have hs (j : Fin k) (z : Qa (𝓡 n) x) :
          S x (Function.update (Function.update (fun r ↦ W r x) i 0) j z) = 0 := by
        by_cases h : j = i
        · subst j
          simpa only [Function.update_idem] using hker i z
        · apply hzero hS _ i
          simp only [Function.update_of_ne (Ne.symm h), Function.update_self]
      have hsum : (∑ j, S x
          (Function.update (Function.update (fun r ↦ W r x) i 0) j
            (D.connection (Function.update W i (C i) j) x (Y x)))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hs j _
      simpa only [K, a0F, hsum, add_zero, q] using! he
    have hpD := (hp.contMDiffAt (hO.mem_nhds xQ)).mdifferentiableAt (by simp)
    have hqD (i : Fin k) := ((hq i).contMDiffAt (hO.mem_nhds xQ)).mdifferentiableAt
      (by simp)
    have uZo : Qh (𝓡 n) 𝓘(ℝ, ℝ) (∑ i, q i) x :=
      MDifferentiableAt.sum (fun i _ ↦ hqD i)
    have uZp (w : Qa (𝓡 n) x) :
        mvfderiv (𝓡 n) (∑ i, q i) x w = ∑ i, mvfderiv (𝓡 n) (q i) x w := by
      have he := (HasMFDerivAt.sum (t := (Finset.univ : Finset (Fin k)))
        (fun i _ ↦ (hqD i).hasMFDerivAt)).mfderiv
      change ((mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (∑ i, q i) x :
        Qa (𝓡 n) x →L[ℝ] ℝ) w) =
        ∑ i, ((mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (q i) x :
          Qa (𝓡 n) x →L[ℝ] ℝ) w)
      simpa only [sum_apply] using!
        congrArg (fun L : Qa (𝓡 n) x →L[ℝ] ℝ ↦ L w) he
    have hdd : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x (Y x) =
        D.j7 K x
          (Fin.cons (Y x) (Fin.cons (Y x) (fun i ↦ W i x))) +
        K x (Fin.cons (D.connection Y x (Y x)) (fun i ↦ W i x)) := by
      have he : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x =
          mvfderiv (𝓡 n) (p + ∑ i, q i) x := fO.mfderiv_eq
      rw [he, mvfderiv_add hpD uZo]
      simp only [add_apply, hdp, uZp, hdq, Finset.sum_const_zero, add_zero]
    have hh : D.k8 f x a a = D.aaC S 2 x
        (Fin.cons a (Fin.cons a (fun i ↦ W i x))) := by
      change mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x (Y x) -
        mvfderiv (𝓡 n) f x (D.connection Y x (Y x)) = _
      rw [hdd, g6d, add_sub_cancel_right]
      simp only [Y, FiberBundle.extend_apply_self,
        aO.aaC, K]
    rw [← hh]
    exact D.k63 (hf.contMDiffAt (hO.mem_nhds xQ)) hmin a
  exact Finset.sum_nonneg fun i _ ↦ kJ (g.orthonormalBasis x i)
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uZq
    {S : r6 n M 4} (hS : vX S)
    {x : M} (hpair : ∀ a b c d : Qa (𝓡 n) x,
      S x ![a, b, c, d] = S x ![c, d, a, b])
    (hpos : ∀ a b : Qa (𝓡 n) x, 0 ≤ S x ![a, b, a, b])
    (u v : Qa (𝓡 n) x) (aag : S x ![u, v, u, v] = 0) :
    ∀ i z, S x (Function.update ![u, v, u, v] i z) = 0 := by
  classical
  obtain ⟨A, hA⟩ := hS.1 x
  have hu0 (a b c d z : Qa (𝓡 n) x) :
      Function.update ![a, b, c, d] 0 z = ![z, b, c, d] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hu1 (a b c d z : Qa (𝓡 n) x) :
      Function.update ![a, b, c, d] 1 z = ![a, z, c, d] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hu2 (a b c d z : Qa (𝓡 n) x) :
      Function.update ![a, b, c, d] 2 z = ![a, b, z, d] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hu3 (a b c d z : Qa (𝓡 n) x) :
      Function.update ![a, b, c, d] 3 z = ![a, b, c, z] := by
    funext i
    fin_cases i <;> simp [Function.update]
  let B : LinearMap.BilinForm ℝ (Qa (𝓡 n) x) :=
    { toFun := fun a ↦ A.toLinearMap ![a, v, 0, v] 2
      map_add' := by
        intro a b
        ext c
        simpa only [LinearMap.add_apply, MultilinearMap.toLinearMap_apply, hu2, hu0] using
          A.map_update_add ![0, v, c, v] 0 a b
      map_smul' := by
        intro s a
        ext b
        simpa only [LinearMap.smul_apply, RingHom.id_apply,
          MultilinearMap.toLinearMap_apply, hu2, hu0] using
          A.map_update_smul ![0, v, b, v] 0 s a }
  have hB (a b : Qa (𝓡 n) x) : B a b = S x ![a, v, b, v] := by
    change A (Function.update ![a, v, 0, v] 2 b) = _
    rw [hu2]
    exact (hA _).symm
  have a8J : B.IsSymm := ⟨fun a b ↦ by simpa only [hB] using hpair a v b v⟩
  have hBu : B u = 0 := LinearMap.mem_ker.mp
    ((B.apply_apply_same_eq_zero_iff (fun a ↦ by simpa only [hB] using hpos a v)
      (LinearMap.BilinForm.isSymm_iff.mp a8J)).mp (by simpa only [hB] using aag))
  have hBL (z : Qa (𝓡 n) x) : S x ![u, v, z, v] = 0 := by
    rw [← hB, hBu]
    rfl
  have hBR (z : Qa (𝓡 n) x) : S x ![z, v, u, v] = 0 :=
    (hpair z v u v).trans (hBL z)
  let C : LinearMap.BilinForm ℝ (Qa (𝓡 n) x) :=
    { toFun := fun a ↦ A.toLinearMap ![u, a, u, 0] 3
      map_add' := by
        intro a b
        ext c
        simpa only [LinearMap.add_apply, MultilinearMap.toLinearMap_apply, hu3, hu1] using
          A.map_update_add ![u, 0, u, c] 1 a b
      map_smul' := by
        intro s a
        ext b
        simpa only [LinearMap.smul_apply, RingHom.id_apply,
          MultilinearMap.toLinearMap_apply, hu3, hu1] using
          A.map_update_smul ![u, 0, u, b] 1 s a }
  have hC (a b : Qa (𝓡 n) x) : C a b = S x ![u, a, u, b] := by
    change A (Function.update ![u, a, u, 0] 3 b) = _
    rw [hu3]
    exact (hA _).symm
  have bB9 : C.IsSymm := ⟨fun a b ↦ by simpa only [hC] using hpair u a u b⟩
  have hCv : C v = 0 := LinearMap.mem_ker.mp
    ((C.apply_apply_same_eq_zero_iff (fun a ↦ by simpa only [hC] using hpos u a)
      (LinearMap.BilinForm.isSymm_iff.mp bB9)).mp (by simpa only [hC] using aag))
  have hCL (z : Qa (𝓡 n) x) : S x ![u, v, u, z] = 0 := by
    rw [← hC, hCv]
    rfl
  have hCR (z : Qa (𝓡 n) x) : S x ![u, z, u, v] = 0 :=
    (hpair u z u v).trans (hCL z)
  intro i z
  fin_cases i
  · change S x (Function.update ![u, v, u, v] 0 z) = 0
    simpa only [hu0] using hBR z
  · change S x (Function.update ![u, v, u, v] 1 z) = 0
    simpa only [hu1] using hCR z
  · change S x (Function.update ![u, v, u, v] 2 z) = 0
    simpa only [hu2] using hBL z
  · change S x (Function.update ![u, v, u, v] 3 z) = 0
    simpa only [hu3] using hCL z
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ica (D : aO g)
    {S : r6 n M 4} (hS : vX S)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hpair : ∀ a b c d : Qa (𝓡 n) x,
      S x ![a, b, c, d] = S x ![c, d, a, b])
    (hpos : ∀ y ∈ U, ∀ a b : Qa (𝓡 n) y,
      0 ≤ S y ![a, b, a, b])
    (u v : Qa (𝓡 n) x) (aag : S x ![u, v, u, v] = 0) :
    0 ≤ D.agS S x ![u, v, u, v] := by
  classical
  have hker := uZq hS hpair (hpos x hx) u v aag
  obtain ⟨V, X, hV, hxV, hX, hXu, hDX⟩ := gww D x u
  obtain ⟨L, Y, hL, hxL, hY, hYv, hDY⟩ := gww D x v
  let O := (U ∩ V) ∩ L
  have hO : IsOpen O := (hU.inter hV).inter hL
  have xQ : x ∈ O := ⟨⟨hx, hxV⟩, hxL⟩
  let W : Fin 4 → (y : M) → Qa (𝓡 n) y := ![X, Y, X, Y]
  have b0Y (y : M) : (fun i ↦ W i y) = ![X y, Y y, X y, Y y] := by
    funext i
    fin_cases i <;> rfl
  have hW : ∀ i, Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n))) ∞ (T% (W i)) O := by
    intro i
    fin_cases i
    · exact hX.mono (fun _ hy ↦ hy.1.2)
    · exact hY.mono inter_subset_right
    · exact hX.mono (fun _ hy ↦ hy.1.2)
    · exact hY.mono inter_subset_right
  have hDW (i : Fin 4) : D.connection (W i) x = 0 := by
    fin_cases i
    · exact hDX
    · exact hDY
    · exact hDX
    · exact hDY
  have uZr (i : Fin 4) (z : Qa (𝓡 n) x) :
      S x (Function.update (fun j ↦ W j x) i z) = 0 := by
    simpa only [b0Y, hXu, hYv] using hker i z
  have hmin : IsLocalMin (fun y ↦ S y (fun i ↦ W i y)) x := by
    filter_upwards [hO.mem_nhds xQ] with y hy
    change S x (fun i ↦ W i x) ≤ S y (fun i ↦ W i y)
    rw [b0Y, b0Y, hXu, hYv, aag]
    exact hpos y hy.1.1 (X y) (Y y)
  simpa only [b0Y, hXu, hYv] using
    uZn D hS hO xQ W hW hDW uZr hmin
end PoincareMT.aaH
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yK7 {circumference : ℝ}
    (C : a37 circumference) :
    Nonempty (bqh C n M) := by
  classical
  let : Qg
      (Qz (Qb ℝ (Fin n)) (Qb ℝ (Fin 1))) :=
    inferInstanceAs (Qg (Qb ℝ (Fin n) × Qb ℝ (Fin 1)))
  let : Qi ℝ
      (Qz (Qb ℝ (Fin n)) (Qb ℝ (Fin 1))) :=
    inferInstanceAs (Qi ℝ (Qb ℝ (Fin n) × Qb ℝ (Fin 1)))
  let : FiniteDimensional ℝ
      (Qz (Qb ℝ (Fin n)) (Qb ℝ (Fin 1))) :=
    inferInstanceAs (FiniteDimensional ℝ (Qb ℝ (Fin n) × Qb ℝ (Fin 1)))
  let yLb : Qd
      (Qz (Qb ℝ (Fin n)) (Qb ℝ (Fin 1))) (M × C.Point) :=
    inferInstance
  have hprod : Qe
      𝓘(ℝ, Qz (Qb ℝ (Fin n)) (Qb ℝ (Fin 1))) ∞ (M × C.Point) := by
    simpa [ModelProd, modelWithCornersSelf_prod] using
      (inferInstance : Qe ((𝓡 n).prod (𝓡 1)) ∞ (M × C.Point))
  let e : Qz (Qb ℝ (Fin n)) (Qb ℝ (Fin 1)) ≃L[ℝ]
      Qb ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      change Module.finrank ℝ (Qb ℝ (Fin n) × Qb ℝ (Fin 1)) = _
      simp [Module.finrank_prod])
  obtain ⟨C', hC, c3y, hto⟩ :=
    ContinuousLinearEquiv.nL9 (r := ∞) e (M × C.Point)
  let Φ : Jj (𝓡 (n + 1)) ((𝓡 n).prod (𝓡 1)) (M × C.Point) (M × C.Point) ∞ :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := by simpa [ModelProd, modelWithCornersSelf_prod] using hto
      contMDiff_invFun := by simpa [ModelProd, modelWithCornersSelf_prod] using c3y }
  let mfb : ∀ q : M × C.Point, Qa (𝓡 (n + 1)) q ≃L[ℝ]
      Qa (𝓡 n) q.1 × Qa (𝓡 1) q.2 :=
    fun q => Φ.mfderivToContinuousLinearEquiv (by simp) q
  refine ⟨{
    chartedSpace := C'
    isManifold := hC
    bvg := by simpa [ModelProd, modelWithCornersSelf_prod] using c3y
    aI7 := by simpa [ModelProd, modelWithCornersSelf_prod] using hto
    split := mfb
    bmo := ?_
    cG2 := ?_ }⟩
  · intro q V
    have hcomp := mfderiv_comp_apply (f := Φ) (g := (Prod.fst : M × C.Point → M))
      q mdifferentiableAt_fst (Φ.contMDiff.mdifferentiableAt (x := q) (by simp)) V
    change ((mfderiv (𝓡 (n + 1)) ((𝓡 n).prod (𝓡 1)) Φ q) V).1 = _
    rw [mfderiv_fst] at hcomp
    exact hcomp.symm
  · intro q V
    have hcomp := mfderiv_comp_apply (f := Φ) (g := (Prod.snd : M × C.Point → C.Point))
      q mdifferentiableAt_snd (Φ.contMDiff.mdifferentiableAt (x := q) (by simp)) V
    change ((mfderiv (𝓡 (n + 1)) ((𝓡 n).prod (𝓡 1)) Φ q) V).2 = _
    rw [mfderiv_snd] at hcomp
    exact hcomp.symm
end PoincareMT.oY
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
set_option maxHeartbeats 800000 in
theorem yLd {p : ℝ}
    [Qd (Qb ℝ (Fin 1)) (Qp p)]
    [Qe (𝓡 1) ∞ (Qp p)]
    (e : ℝ ≃L[ℝ] Qb ℝ (Fin 1))
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (fun s : ℝ => (s : Qp p)))
    (hd : ∀ s : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1)
      (fun r : ℝ => (r : Qp p)) s e.toContinuousLinearMap) :
    ∃ g : RiemannianMetric 1 (Qp p),
      ∀ (q : Qp p) (V W : Qa (𝓡 1) q),
        g.inner q V W = e.symm V * e.symm W := by
  let E := Qb ℝ (Fin 1)
  let Q : (q : Qp p) → Qa (𝓡 1) q →L[ℝ]
      Qa (𝓡 1) q →L[ℝ] ℝ := fun _ =>
    (e.symm.toContinuousLinearMap.precomp ℝ).comp
      ((ContinuousLinearMap.mul ℝ ℝ).comp e.symm.toContinuousLinearMap)
  have hQ (q : Qp p) (V W : Qa (𝓡 1) q) :
      Q q V W = e.symm V * e.symm W := rfl
  have hpos (q : Qp p) (V : Qa (𝓡 1) q) (hV : V ≠ 0) :
      0 < Q q V V := by
    rw [hQ]
    apply mul_self_pos.mpr
    exact fun h => hV (e.symm.injective (h.trans (map_zero e.symm).symm))
  refine ⟨{
    inner := Q
    symm := fun q V W => by rw [hQ, hQ, mul_comm]
    pos := hpos
    isVonNBounded := fun q => g78 (F := E) (Q q) (hpos q)
    contMDiff := ?_
  }, hQ⟩
  intro q
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective q
  let σ := (hq s).localInverse
  have hs : (s : Qp p) ∈ σ.source := (hq s).localInverse_mem_source
  have hσ (y : Qp p) (hy : y ∈ σ.source) :
      Qq (𝓡 1) 𝓘(ℝ, ℝ) ∞ σ y :=
    ((hq s).contmdiffOn_localInverse y hy).contMDiffAt (σ.open_source.mem_nhds hy)
  have hσd (y : Qp p) (hy : y ∈ σ.source) :
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) σ y = e.symm.toContinuousLinearMap := by
    have heq : (fun z => ((σ z : ℝ) : Qp p)) =ᶠ[𝓝 y] id := by
      filter_upwards [σ.open_source.mem_nhds hy] with z hz
      exact (hq s).localInverse_right_inv hz
    have hid := heq.mfderiv_eq (I := 𝓡 1) (I' := 𝓡 1)
    rw [mfderiv_id] at hid
    have hc := mfderiv_comp (f := σ) (g := fun r : ℝ => (r : Qp p)) y
      (hd (σ y)).mdifferentiableAt ((hσ y hy).mdifferentiableAt (by simp))
    rw [(hd (σ y)).mfderiv] at hc
    ext v
    apply e.injective
    have hv := congrArg (fun L : E →L[ℝ] E => L v) (hc.symm.trans hid)
    change e (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) σ y v) = v at hv
    change e (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) σ y v) = e (e.symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  let τ := trivializationAt E (Qa (𝓡 1) : Qp p → Type _) (s : Qp p)
  have hτ : (s : Qp p) ∈ τ.baseSet := mem_baseSet_trivializationAt E _ _
  let S : E → (y : Qp p) → Qa (𝓡 1) y := fun v y => τ.symmL ℝ y v
  have hS (v : E) : Qq (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, E)) ∞
      (fun y : Qp p => TotalSpace.mk' E y (S v y)) (s : Qp p) := by
    rw [τ.contMDiffAt_section_iff hτ]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [τ.open_baseSet.mem_nhds hτ] with y hy
    simpa only [S, Trivialization.symmL_apply _ hy] using
      congrArg Prod.snd (τ.apply_mk_symm hy v)
  have hscalar (v : E) : Qq (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun y : Qp p => e.symm (S v y)) (s : Qp p) := by
    have h := ((hσ (s : Qp p) hs).mfderiv_const (m := ∞)
      (by simp)).clm_apply_of_inCoordinates (hS v) (hσ (s : AddCircle p) hs)
    have h' := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ, ℝ) _).comp
      (s : Qp p) h
    apply h'.congr_of_eventuallyEq
    filter_upwards [σ.open_source.mem_nhds hs] with y hy
    exact (congrArg (fun L => L (S v y)) (hσd y hy)).symm
  rw [contMDiffAt_section]
  apply aaH.bkb
  intro v
  apply aaH.bkb
  intro w
  apply ((hscalar v).mul (hscalar w)).congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hτ] with y hy
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hy hy (mem_univ y)]
  simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  change e.symm (τ.symm y v) * e.symm (τ.symm y w) =
    e.symm (τ.symmL ℝ y v) * e.symm (τ.symmL ℝ y w)
  rw [Trivialization.symmL_apply τ hy, Trivialization.symmL_apply τ hy]
theorem yK6 {p : ℝ} (hp : 0 < p) :
    Nonempty (a37 p) := by
  let e := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm
  obtain ⟨C, hC, hq, hd⟩ := AddCircle.nLN e hp
  let : Qd (Qb ℝ (Fin 1)) (Qp p) := C
  let : Qe (𝓡 1) ∞ (Qp p) := hC
  obtain ⟨g, hg⟩ := yLd e hq hd
  obtain ⟨D⟩ := c7v g
  refine ⟨{
    positive := hp
    chartedSpace := C
    isManifold := hC
    cr3 := hq.contMDiff
    eLM := hq
    metric := g
    connection := D
    epV := ?_
    frame := fun _ => e 1
    fcD := ?_ }⟩
  · intro s v w
    rw [hg, (hd s).mfderiv]
    change e.symm (e v) * e.symm (e w) = v * w
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  · intro s
    rw [(hd s).mfderiv]
    rfl
end PoincareMT.oY
end
end
section
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
def cvE {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (p₁ p₂ : M) : Set ℝ :=
  {L | ∃ p : adA F T τ₁ τ₂,
    p.curve τ₁ = p₁ ∧ p.curve τ₂ = p₂ ∧
      ag4 F T τ₁ τ₂ p.curve = L}
theorem miR {J : Set ℝ} {F : bY n M J}
    [T3Space M] {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (acn : azg F (Set.Icc (T - iE) T))
    (hτ₂ : τ₂ ≤ iE) (p₁ p₂ : M) :
    BddBelow (cvE F T τ₁ τ₂ p₁ p₂) := by
  obtain ⟨K, _, hK⟩ := acn.2
  refine ⟨-(Real.sqrt τ₂ * (n : ℝ) ^ 2 * K) * (τ₂ - τ₁), ?_⟩
  rintro L ⟨p, _, _, rfl⟩
  exact (qbe jo p hτ₂ hK).1
theorem yX3 {J : Set ℝ} {F : bY n M J}
    [Ja M] [T3Space M] {T iE τ₁ τ₂ : ℝ}
    (jo : kD.{u}) (hT : T ∈ J)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE)
    (p₁ p₂ : M) :
    ∃ p : ℕ → adA F T τ₁ τ₂,
      (∀ k, (p k).curve τ₁ = p₁ ∧ (p k).curve τ₂ = p₂) ∧
      Antitone (fun k ↦ ag4 F T τ₁ τ₂ (p k).curve) ∧
      Filter.Tendsto (fun k ↦ ag4 F T τ₁ τ₂ (p k).curve)
        Filter.atTop (𝓝 (sInf (cvE F T τ₁ τ₂ p₁ p₂))) := by
  have hne : (cvE F T τ₁ τ₂ p₁ p₂).Nonempty := by
    obtain ⟨p, hp₁, hp₂⟩ := yVM (F := F) jo hT hτ₁ aj4
      (fun τ hτ ↦ ko (gL7 hτ₁ hτ₂ hτ)) p₁ p₂
    exact ⟨ag4 F T τ₁ τ₂ p.curve, p, hp₁, hp₂, rfl⟩
  obtain ⟨c, f1A, csA, hc⟩ := exists_seq_tendsto_sInf hne
    (miR jo acn hτ₂ p₁ p₂)
  choose p hp₁ hp₂ anH using hc
  refine ⟨p, fun k ↦ ⟨hp₁ k, hp₂ k⟩, ?_, ?_⟩
  · simpa only [anH] using f1A
  · simpa only [anH] using csA
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle intervalIntegral Topology
open MeasureTheory
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem lli {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ I) :
    Qn (fun s ↦ Bundle.TotalSpace.mk'
      (Qb ℝ (Fin n)) (γ s) (jV (n := n) γ s)) I := by
  let ι : ℝ → Jf (𝓘(ℝ, ℝ)) ℝ :=
    (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, ℝ))).symm ∘
      (fun s : ℝ ↦ (s, (1 : ℝ)))
  have hι : Continuous ι :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, ℝ)) (n := ∞)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have ht := hγ.continuousOn_tangentMapWithin (by norm_num) hI.uniqueMDiffOn
  have hcomp := ht.comp hι.continuousOn (fun s hs ↦ hs)
  apply hcomp.congr
  intro s hs
  change Bundle.TotalSpace.mk' (Qb ℝ (Fin n)) (γ s)
      (jV (n := n) γ s) =
    Bundle.TotalSpace.mk' (Qb ℝ (Fin n)) (γ s)
      ((mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) γ I s) 1)
  rw [mfderivWithin_of_mem_nhds (hI.mem_nhds hs)]
  rfl
noncomputable def apu (g : RiemannianMetric n M)
    (γ : ℝ → M) (s : ℝ) : ℝ :=
  g.inner (γ s) (jV (n := n) γ s) (jV (n := n) γ s)
theorem bX3 (g : RiemannianMetric n M)
    (γ : ℝ → M) (s : ℝ) : 0 ≤ apu g γ s := by
  by_cases hv : jV (n := n) γ s = 0
  · simp [apu, hv]
  · exact (g.pos (γ s) _ hv).le
theorem drd {γ : ℝ → M} {I : Set ℝ}
    (g : RiemannianMetric n M) (hI : IsOpen I)
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ I) :
    Qn (apu g γ) I := by
  letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qm (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  have hv := lli hI hγ
  exact hv.inner_bundle hv
theorem yVO {J : Set ℝ} {F : bY n M J}
    {T iE K τ : ℝ} (jo : kD.{u})
    (ko : Set.Icc (T - iE) T ⊆ J) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Set.Icc (T - iE) T, ∀ x : M,
      |(F.connection t).iQ x| ≤ K)
    (hτ : τ ∈ Set.Icc 0 iE) (γ : ℝ → M) :
    apu (F.metric T) γ τ ≤
      Real.exp (2 * (n : ℝ) * K * iE) * apu (F.metric (T - τ)) γ τ := by
  have h := (qbc jo ko le_rfl hτ.1 hτ.2 hK hbound
    (γ τ) (jV (n := n) γ τ)).2
  simp only [sub_zero] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (bX3 _ _ _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg (by positivity) hK)
theorem mhI {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ K : ℝ} (jo : kD.{u})
    (ko : Set.Icc (T - iE) T ⊆ J) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Set.Icc (T - iE) T, ∀ x : M,
      |(F.connection t).iQ x| ≤ K)
    (p : adA F T τ₁ τ₂) (hτ₂ : τ₂ ≤ iE) :
    Qv (fun τ ↦ Real.sqrt τ * apu (F.metric T) p.curve τ)
      volume τ₁ τ₂ ∧
    (∫ τ in τ₁..τ₂, Real.sqrt τ * apu (F.metric T) p.curve τ) ≤
      Real.exp (2 * (n : ℝ) * K * iE) *
        (ag4 F T τ₁ τ₂ p.curve +
          (Real.sqrt τ₂ * (n : ℝ) ^ 2 * K) * (τ₂ - τ₁)) := by
  let Q := Real.exp (2 * (n : ℝ) * K * iE)
  let W := fun τ ↦ Real.sqrt τ * apu (F.metric T) p.curve τ
  have fJk (τ : ℝ) : 0 ≤ W τ :=
    mul_nonneg (Real.sqrt_nonneg _) (bX3 _ _ _)
  have c9I (τ : ℝ) (hτ : τ ∈ Set.Icc τ₁ τ₂) :
      W τ ≤ Q * eyY F T p.curve τ := by
    have h := mul_le_mul_of_nonneg_left
      (yVO jo ko hK hbound
        ⟨p.nonnegative.trans hτ.1, hτ.2.trans hτ₂⟩ p.curve) (Real.sqrt_nonneg τ)
    simpa only [W, eyY, apu, Q, mul_left_comm] using h
  have hmeas : AEStronglyMeasurable W (volume.restrict (Set.uIoc τ₁ τ₂)) := by
    rw [Set.uIoc_of_le p.ordered.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact (Real.continuous_sqrt.continuousOn.mul
      (drd (F.metric T) isOpen_Ioo p.regular)).aestronglyMeasurable
        measurableSet_Ioo
  have hk := (qbd jo p).const_mul Q
  have hW : Qv W volume τ₁ τ₂ := by
    apply hk.mono_fun' hmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (fJk τ)]
    apply c9I
    simpa only [Set.uIcc_of_le p.ordered.le] using Set.uIoc_subset_uIcc hτ
  refine ⟨hW, ?_⟩
  calc
    (∫ τ in τ₁..τ₂, W τ) ≤ ∫ τ in τ₁..τ₂, Q * eyY F T p.curve τ :=
      intervalIntegral.integral_mono_on p.ordered.le hW hk c9I
    _ = Q * ∫ τ in τ₁..τ₂, eyY F T p.curve τ :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (qbe jo p hτ₂ hbound).2 (Real.exp_pos _).le
end PoincareMT.acL
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (deE qb0 qb1 gMf)
end PoincareMT.acL
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem qfe {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (Z : Qa (𝓡 n) p) (τ : ℝ) (hτ : 0 < τ) (hmax : τ < iE) :
    Qj (fun s ↦ A.action Z s) (aBX F T (A.gamma Z) τ) τ := by
  letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qa (𝓡 n) p
  let U : Set (E × ℝ) := Set.univ ×ˢ Set.Ioo 0 iE
  have hγ : Qf (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.gamma z.1 z.2) U := by
    convert! A.bwt using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hdensity := y9h F jo T
    (fun z : E × ℝ ↦ A.gamma z.1 z.2) U (isOpen_univ.prod isOpen_Ioo) hγ
    (fun z hz ↦ hz.2.1)
    (fun z hz ↦ ko ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩)
  have afe : Qn (aBX F T (A.gamma Z)) (Set.Ioo 0 iE) :=
    hdensity.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs ↦ ⟨Set.mem_univ _, hs⟩)
  have cN8 : Qv (aBX F T (A.gamma Z))
      MeasureTheory.volume 0 τ := by
    have h := (A.path Z τ hτ hmax).a1G
    rw [A.aFA] at h
    exact h
  exact intervalIntegral.integral_hasDerivAt_right cN8
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo afe τ ⟨hτ, hmax⟩)
    (afe.continuousAt (isOpen_Ioo.mem_nhds ⟨hτ, hmax⟩))
end PoincareMT.xT
end
section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def aqy {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (z : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - z.1 ^ 2)).toRiemannianMetric⟩
  let c := (chartAt E p).symm
  let L : E →L[ℝ] Qa (𝓡 n) (c z.2) := mfderiv (𝓡 n) (𝓡 n) c z.2
  exact ((F.metric (T - z.1 ^ 2)).inner (c z.2)).bilinearComp L L
noncomputable def a3n {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (z : ℝ × E) : ℝ :=
  (F.connection (T - z.1 ^ 2)).aF ((chartAt E p).symm z.2)
theorem f1Z {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (z : ℝ × E) (u v : E) :
    aqy F T p z u v = aqy F T p z v u :=
  (F.metric (T - z.1 ^ 2)).symm _ _ _
theorem bUs {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (z : ℝ × E) (hz : z.2 ∈ (chartAt E p).target)
    (v : E) (hv : v ≠ 0) : 0 < aqy F T p z v v := by
  apply (F.metric (T - z.1 ^ 2)).pos
  intro h
  apply hv
  apply (epy p z.2 hz).1
  exact h.trans (map_zero (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm z.2)).symm
theorem bGy {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J) (p : M) :
    Qo ℝ ∞ (aqy F T p)
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target) := by
  let S := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target
  have hc : Qf (𝓡 n) (𝓡 n) ∞ (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm
  have hsnd : Qs (𝓘(ℝ, ℝ × E)) (𝓡 n) ∞ (Prod.snd : ℝ × E → E) :=
    contDiff_snd.contMDiff
  have hbase : Qf (𝓘(ℝ, ℝ × E)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : ℝ × E ↦ (z.1, (chartAt E p).symm z.2)) S :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hc.comp hsnd.contMDiffOn (fun z hz ↦ hz.2))
  have hg := (j2P F T b hb ko).comp hbase
    (fun z hz ↦ ⟨hz.1, Set.mem_univ _⟩)
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  have hu := (qfy p u).comp hsnd.contMDiffOn
    (fun z (hz : z ∈ S) ↦ hz.2)
  have hv := (qfy p v).comp hsnd.contMDiffOn
    (fun z (hz : z ∈ S) ↦ hz.2)
  have heval : Qf (𝓘(ℝ, ℝ × E)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × E ↦ (⟨(chartAt E p).symm z.2, aqy F T p z u v⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ))) S :=
    hg.clm_bundle_apply₂ hu hv
  have hscalar : Qf (𝓘(ℝ, ℝ × E)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × E ↦ aqy F T p z u v) S := by
    intro z hz
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (heval z hz)).2
  exact hscalar.contDiffOn
theorem dGm {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (p : M) :
    Qo ℝ ∞ (a3n F T p)
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target) := by
  have hc : Qf (𝓡 n) (𝓡 n) ∞ (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm
  have hbase : Qf (𝓘(ℝ, ℝ × E)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : ℝ × E ↦ (z.1, (chartAt E p).symm z.2))
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hc.comp contDiff_snd.contMDiff.contMDiffOn (fun z hz ↦ hz.2))
  exact ((eXA F jo T b hb ko).comp hbase
    (fun z hz ↦ ⟨hz.1, Set.mem_univ _⟩)).contDiffOn
set_option backward.isDefEq.respectTransparency false in
theorem y60 {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (y u v : E) :
    Qj (fun r ↦ aqy F T p (r, y) u v)
      (4 * s * (F.connection (T - s ^ 2)).e4 ((chartAt E p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y u)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v)) s := by
  exact y7c F T b hb ko s hs
    ((chartAt E p).symm y)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y u)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe uV vV
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type uV} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem gMe {I U : Set ℝ} (hU : IsOpen U)
    (hsub : I ⊆ U) (hI : UniqueDiffOn ℝ I) (α : ℝ → M)
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U) :
    Nonempty (agB I α (acy (n := n) α I)) := by
  have hY : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qb ℝ (Fin n)) (α s)
        (jV (n := n) α s)) U :=
    drB hU α hα 1
  obtain ⟨E⟩ := gMf hU α hα (jV (n := n) α) hY
  refine ⟨{
    extension := E.extension
    domain := E.domain
    acq := E.acq
    arY := fun s hs ↦ E.arY s (hsub hs)
    smooth := E.smooth
    agrees := ?_ }⟩
  intro s hs
  rw [E.agrees s (hsub hs)]
  unfold acy jV
  rw [mfderivWithin_eq_mfderiv (hI.uniqueMDiffOn s hs)
    (((hα s (hsub hs)).contMDiffAt (hU.mem_nhds (hsub hs))).mdifferentiableAt (by simp))]
theorem cgG {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) : Nonempty (aHY V) := by
  classical
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  have hU : IsOpen U := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hsub : abF τ₁ τ₂ ⊆ U := by
    intro s hs
    exact V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
  have hC : UniqueDiffOn ℝ (abF τ₁ τ₂) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  obtain ⟨mic⟩ := gMe hU hsub hC V.ac1 hα
  obtain ⟨mie⟩ := gMf hU V.ac1 hα
    (atq V) (iEe V)
  have ao4 (s : ℝ) (hs : s ∈ abF τ₁ τ₂) :
      Nonempty (agB V.afZ (V.wJ s)
        (acy (n := n) (V.wJ s) V.afZ)) := by
    apply gMe isOpen_Ioo Subset.rfl isOpen_Ioo.uniqueDiffOn
      (V.wJ s)
    exact V.azM.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun t ht ↦ V.aA2 ⟨hs, ht⟩)
  exact ⟨{
    aNZ := mic
    aD9 := deE hsub mie
    c1o := fun s hs ↦ Classical.choice (ao4 s hs) }⟩
end PoincareMT.aaE.Variation.Geometry
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem y4N {J : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) (α : ℝ → M)
    (Y Z : ∀ t, Qa (𝓡 n) (α t)) (I : Set ℝ)
    (HY : agB (n := n) I α Y)
    (HZ : agB (n := n) I α Z)
    (hYZ : ∀ t ∈ I, Y t = Z t) (s : ℝ) (hs : s ∈ I)
    (hI : UniqueDiffWithinAt ℝ I s)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y I HY s =
      ajM F time α Z I HZ s := by
  let H : agB (n := n) I α Y := {
    extension := HZ.extension
    domain := HZ.domain
    acq := HZ.acq
    arY := HZ.arY
    smooth := HZ.smooth
    agrees := fun t ht ↦ (HZ.agrees t ht).trans (hYZ t ht).symm
  }
  exact dp5 F time α Y I HY H s hs hI hα
theorem y4O {J : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) (α β : ℝ → M)
    (Y : ∀ t, Qa (𝓡 n) (α t))
    (Z : ∀ t, Qa (𝓡 n) (β t)) (I : Set ℝ)
    (HY : agB (n := n) I α Y)
    (HZ : agB (n := n) I β Z)
    (hαβ : α = β) (hYZ : ∀ t ∈ I, (Y t : E) = Z t)
    (s : ℝ) (hs : s ∈ I) (hI : UniqueDiffWithinAt ℝ I s)
    (hβ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) β s) :
    (ajM F time α Y I HY s : E) =
      ajM F time β Z I HZ s := by
  subst β
  exact y4N F time α Y Z I HY HZ hYZ s hs hI hβ
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5w (A : apa F T iE p)
    (Z W : Qa (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    dex (bGx A Z W b hb hmax).toaqx =
      2 * Real.sqrt b * (F.metric (T - b)).inner (A.gamma Z b)
        (jV (n := n) (A.gamma Z) b) (A.aGm Z b W) := by
  let V := (bGx A Z W b hb hmax).toaqx
  let K := abF 0 b
  have hbase : V.ac1 = A.wJ Z :=
    j2O A Z W b hb hmax
  have hroot : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have iFi : Real.sqrt b < Real.sqrt iE := Real.sqrt_lt_sqrt hb.le hmax
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp [K, abF]
  have chz : UniqueDiffOn ℝ K := hK ▸ uniqueDiffOn_Icc hroot
  have j6 : Real.sqrt b ∈ K := by rw [hK]; exact ⟨hroot.le, le_rfl⟩
  have hdiff : Qh (𝓘(ℝ, ℝ)) (𝓡 n) V.ac1 (Real.sqrt b) := by
    rw [hbase]
    exact (dCA A Z (Real.sqrt b)
      ⟨hroot.le, iFi⟩).mdifferentiableAt (by simp)
  have ars := cnv V.ac1 K (Real.sqrt b)
    (chz _ j6) hdiff
  have d3h := congrArg (fun α : ℝ → M ↦ (jV (n := n) α (Real.sqrt b) : Q)) hbase
  have y5x := gMH A Z (Real.sqrt b) ⟨hroot, iFi⟩
  have dyC := congrArg (fun t : ℝ ↦ (jV (n := n) (A.gamma Z) t : Q))
    (Real.sq_sqrt hb.le)
  have hv : (acy (n := n) V.ac1 K (Real.sqrt b) : Q) =
      (2 * Real.sqrt b) • jV (n := n) (A.gamma Z) b :=
    ars.trans (d3h.trans (y5x.trans
      (congrArg (fun v : Q ↦ (2 * Real.sqrt b) • v) dyC)))
  have hx : V.ac1 (Real.sqrt b) = A.gamma Z b := by
    apply (congrFun hbase (Real.sqrt b)).trans
    simpa only [Real.sq_sqrt hb.le] using
      A.azL Z (Real.sqrt b) ⟨hroot.le, iFi⟩
  have hy : (atq V (Real.sqrt b) : Q) = A.aGm Z b W :=
    y4S A Z W b hb hmax
  have a4A :
      (V.ac1 (Real.sqrt b),
        ((acy (n := n) V.ac1 K (Real.sqrt b) : Q),
          (atq V (Real.sqrt b) : Q))) =
      (A.gamma Z b, ((2 * Real.sqrt b) • jV (n := n) (A.gamma Z) b,
        A.aGm Z b W)) := Prod.ext hx (Prod.ext hv hy)
  have hvalue := congrArg (fun q : M × (Q × Q) ↦
    (F.metric (T - b)).inner q.1 q.2.1 q.2.2) a4A
  have aj7 : (F.metric (T - b)).inner (A.gamma Z b)
      ((2 * Real.sqrt b) • jV (n := n) (A.gamma Z) b) (A.aGm Z b W) =
      2 * Real.sqrt b * (F.metric (T - b)).inner (A.gamma Z b)
        (jV (n := n) (A.gamma Z) b) (A.aGm Z b W) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
  have yP : (F.metric (T - (Real.sqrt b) ^ 2)).inner (V.ac1 (Real.sqrt b))
      (acy (n := n) V.ac1 K (Real.sqrt b))
      (atq V (Real.sqrt b)) =
      2 * Real.sqrt b * (F.metric (T - b)).inner (A.gamma Z b)
        (jV (n := n) (A.gamma Z) b) (A.aGm Z b W) := by
    rw [Real.sq_sqrt hb.le]
    exact hvalue.trans aj7
  have hzero : (atq V 0 : Q) = 0 :=
    y4R A Z W b hb hmax
  have z5 : (F.metric (T - (0 : ℝ) ^ 2)).inner (V.ac1 0)
      (acy (n := n) V.ac1 K 0) (atq V 0) = 0 := by
    rw [hzero]
    exact map_zero _
  change dex V = _
  unfold dex
  dsimp only
  rw [Real.sqrt_zero, yP, z5, sub_zero]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem jF6 (A : apa F T iE p)
    (Z W : Qa (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    aTj (bGx A Z W b hb hmax).toaqx 0 = 0 := by
  have hcast (x y : M) (h : x = y) (v : Qa (𝓡 n) x) :
      (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
    cases h
    rfl
  unfold aTj
  rw [hcast]
  have heq : (fun u : ℝ ↦ A.gamma (Z + u • W) 0) = fun _ : ℝ ↦ p :=
    funext fun u ↦ A.bfQ (Z + u • W)
  have aev := congrArg (fun α : ℝ → M ↦ (jV (n := n) α 0 : Q)) heq
  exact aev.trans (by simp [jV])
set_option backward.isDefEq.respectTransparency false in
theorem y5n (A : apa F T iE p)
    (Z W : Qa (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (τ : ℝ) (hτ : 0 < τ) (aaJ : τ < iE) :
    (aTj (bGx A Z W b hb hmax).toaqx τ : Q) =
      A.aGm Z τ W := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hcast (x y : M) (h : x = y) (v : Qa (𝓡 n) x) :
      (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
    cases h
    rfl
  unfold aTj
  rw [hcast]
  have hdiff := (ijv A Z τ hτ aaJ).mdifferentiableAt
    (by simp)
  exact d6j (fun Y ↦ A.gamma Y τ) Z W hdiff
set_option backward.isDefEq.respectTransparency false in
theorem y5o (A : apa F T iE p)
    (Z W : Qa (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    ∀ τ ∈ Set.Icc 0 b,
      ((congrFun (A.aFA Z b hb hmax) τ) ▸
          aTj (bGx A Z W b hb hmax).toaqx τ :
        Qa (𝓡 n) (A.gamma Z τ)) = A.aGm Z τ W := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  intro τ hτ
  have hcast (x y : M) (h : x = y) (v : Qa (𝓡 n) x) :
      (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
    cases h
    rfl
  rw [hcast]
  rcases eq_or_lt_of_le hτ.1 with hzero | hpos
  · subst τ
    rw [jF6]
    have heq : (fun Y : Qa (𝓡 n) p ↦ A.gamma Y 0) = fun _ ↦ p :=
      funext fun Y ↦ A.bfQ Y
    unfold apa.aGm
    rw [heq]
    simp
  · exact y5n A Z W b hb hmax τ hpos
      (hτ.2.trans_lt hmax)
end PoincareMT.xT
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem qdG (g : RiemannianMetric n M) {γ : ℝ → M} {U : Set ℝ}
    (hU : IsOpen U) (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ U) :
    Qn (fun s ↦ g.inner (γ s) (jV γ s) (jV γ s)) U := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  have adi : Continuous
      (fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : Jf (𝓘(ℝ, ℝ)) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, ℝ))).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hD := hγ.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn
  have hv : Qn (fun t : ℝ ↦ (⟨γ t,
      mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) γ U t 1⟩ : Jf (𝓡 n) M)) U :=
    hD.comp adi.continuousOn (fun _ ht ↦ ht)
  apply (hv.inner_bundle hv).congr
  intro s hs
  change g.inner (γ s) (jV γ s) (jV γ s) = _
  simp only [jV, mfderivWithin_of_mem_nhds (hU.mem_nhds hs)]
  rfl
theorem y2n (g : RiemannianMetric n M)
    {γ η : ℝ → M} {s : ℝ} (h : γ =ᶠ[𝓝 s] η) :
    g.inner (γ s) (jV γ s) (jV γ s) =
      g.inner (η s) (jV η s) (jV η s) := by
  unfold jV
  rw [h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n), h.eq_of_nhds]
set_option backward.isDefEq.respectTransparency false in
theorem y2o (g : RiemannianMetric n M) {γ : ℝ → M} {s : ℝ}
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ (s ^ 2)) :
    g.inner (γ (s ^ 2)) (jV (fun r : ℝ ↦ γ (r ^ 2)) s)
        (jV (fun r : ℝ ↦ γ (r ^ 2)) s) =
      (2 * s) ^ 2 * g.inner (γ (s ^ 2))
        (jV γ (s ^ 2)) (jV γ (s ^ 2)) := by
  have hsq : Qj (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hc := mfderiv_comp (f := fun r : ℝ ↦ r ^ 2) s hγ
    hsq.differentiableAt.mdifferentiableAt
  simp only [Function.comp_def] at hc
  unfold jV
  rw [hc, mfderiv_eq_fderiv, hsq.hasFDerivAt.fderiv]
  have hv : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ (s ^ 2) (2 * s) =
      (2 * s) • mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ (s ^ 2) 1 := by
    simpa only [smul_eq_mul, mul_one] using
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ (s ^ 2)).map_smul (2 * s) (1 : ℝ)
  simp only [ContinuousLinearMap.comp_apply]
  change g.inner (γ (s ^ 2))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ (s ^ 2) (1 * (2 * s)))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ (s ^ 2) (1 * (2 * s))) = _
  rw [one_mul, hv]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {E : Type*} [Qg E] [Qi ℝ E]
set_option backward.isDefEq.respectTransparency false in
theorem edist_le_mul_riemannianEDist_of_vector_differential
    (g : RiemannianMetric n M) {f : M → E} {U : Set M}
    (hf : Qn f U) (hfd : ∀ q ∈ U,
      Qh (𝓡 n) 𝓘(ℝ, E) f q) {C : ℝ≥0}
    (hbound : ∀ q ∈ U, ∀ v : Qa (𝓡 n) q,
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
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p q : M} {τ : ℝ}
theorem qej (hτ : 0 < τ) :
    0 < cbp F T p τ q := by
  delta cbp
  rw [if_pos hτ]
  exact mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _)
theorem gMA : 0 ≤ cbp F T p τ q := by
  by_cases hτ : 0 < τ
  · exact (qej hτ).le
  · delta cbp
    simp only [if_neg hτ, le_refl]
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem ey4 (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (x v : Qb ℝ (Fin n)) :
    mfderiv (𝓡 n) (𝓡 n) (aym G τ) x v =
      G.toapa.aGm (apY (F.metric T) p x) τ
        (apY (F.metric T) p v) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := (apY (F.metric T) p).toContinuousLinearEquiv
  have htime : (β x, τ) ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hγ := G.bwt.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds htime)
  have hs : Qh 𝓘(ℝ, Qa (𝓡 n) p) (𝓡 n)
      (fun Z ↦ G.gamma Z τ) (β x) :=
    (hγ.comp (β x) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have heq : (aym G τ : Qb ℝ (Fin n) → M) =
      (fun Z ↦ G.gamma Z τ) ∘ β := by
    funext y
    exact drE G τ y
  rw [heq]
  have hc := mfderiv_comp_apply x hs β.differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv, β.fderiv] at hc
  exact hc
set_option backward.isDefEq.respectTransparency false in
theorem mjP (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) (x : Qb ℝ (Fin n))
    (q₀ : M)
    (hq : G.gamma (apY (F.metric T) p x) τ ∈
      (chartAt (Qb ℝ (Fin n)) q₀).source)
    (u v : Qb ℝ (Fin n)) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    let z := (apY (F.metric T) p x, τ)
    axQ (F.metric (T - τ)) (aym G τ) x u v =
      bGw F T q₀ (aY9 G q₀ z, τ)
        (fderiv ℝ (aY9 G q₀) z (apY (F.metric T) p u, 0))
        (fderiv ℝ (aY9 G q₀) z (apY (F.metric T) p v, 0)) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let z := (apY (F.metric T) p x, τ)
  have hz : z ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  change (F.metric (T - τ)).inner (aym G τ x)
      (mfderiv (𝓡 n) (𝓡 n) (aym G τ) x u)
      (mfderiv (𝓡 n) (𝓡 n) (aym G τ) x v) = _
  rw [ey4 G hτ hmax x u,
    ey4 G hτ hmax x v, drE,
    f1R G q₀ z hz hq,
    f1R G q₀ z hz hq]
  have hq' : G.gamma z.1 z.2 ∈ (extChartAt (𝓡 n) q₀).source := by
    simpa only [extChartAt_source] using hq
  dsimp only [bGw, aY9]
  rw [(extChartAt (𝓡 n) q₀).left_inv hq']
  exact (eei q₀ (G.gamma z.1 z.2, τ) hq
    (G.toapa.aGm z.1 τ (apY (F.metric T) p u))
    (G.toapa.aGm z.1 τ (apY (F.metric T) p v))).symm
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem qdb
    (ko : Icc (T - iE) T ⊆ J) (G : alj F T iE p)
    (q₀ : M) (z : Qa (𝓡 n) p × ℝ)
    (hz : z ∈ univ ×ˢ Ioo 0 iE) (j6 : G.gamma z.1 z.2 = q₀)
    (aqb : Function.Bijective (G.toapa.aGm z.1 z.2)) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    ∀ᶠ t in 𝓝 z.2,
      Qj
        (drF (aY9 G q₀) (bGw F T q₀) z.1)
        (fpX (bGw F T q₀) (iE4 F T q₀)
          (drF (aY9 G q₀)
            (bGw F T q₀) z.1 t)) t := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qa (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Qb ℝ (Fin n)))
  subst q₀
  let q := G.gamma z.1 z.2
  have hq : G.gamma z.1 z.2 ∈ (chartAt (Qb ℝ (Fin n)) q).source :=
    mem_chart_source _ _
  have htarget : extChartAt (𝓡 n) q q ∈ (extChartAt (𝓡 n) q).target :=
    (extChartAt (𝓡 n) q).map_source (mem_extChartAt_source q)
  have hB := f1M (F := F) ko q hz.2.1 hz.2.2
  have hR := qc9 ko G z hz aqb
  have hγ := (G.bwt.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).continuousAt
  have iJ : ∀ᶠ w in 𝓝 z, w ∈ univ ×ˢ Ioo 0 iE ∧
      G.gamma w.1 w.2 ∈ (chartAt (Qb ℝ (Fin n)) q).source := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz,
      hγ ((chartAt (Qb ℝ (Fin n)) q).open_source.mem_nhds hq)]
      with w hw hwq
    exact ⟨hw, hwq⟩
  apply y3c
    (A := fun w ↦ G.toapa.action w.1 w.2)
    (eXz G q z hz hq)
    (G.cSo.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz))
    hB hR hz.2.1 (qda q _ htarget)
  · filter_upwards [continuous_fst.continuousAt
      (extChartAt_target_mem_nhds (I := 𝓡 n) q)] with w hw
    exact y1i q w hw
  · filter_upwards [iJ] with w hw
    exact y2U G q w hw.1 hw.2
  · filter_upwards [iJ] with w hw
    exact qdX G q w hw.1 hw.2
  · exact qdH G q z hz hq aqb
end PoincareMT.abG
end
section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
theorem meK {n : ℕ}
    {A : Set (Qb ℝ (Fin n))} (hA : volume A = 0) :
    Measure.hausdorffMeasure (n : ℝ) A = 0 := by
  have h := congrArg (fun μ : Measure (Qb ℝ (Fin n)) ↦ μ A)
    (euclideanVolumeCalibration_smul_hausdorff n)
  simp only [Measure.smul_apply, smul_eq_mul, hA] at h
  exact (mul_eq_zero.mp h).resolve_left (edN n).ne'
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qu M] [Jc M] [T3Space M]
set_option backward.isDefEq.respectTransparency false in
theorem f0e
    (g : RiemannianMetric n M) {f : Qb ℝ (Fin n) → M}
    {S A : Set (Qb ℝ (Fin n))} {C : ℝ≥0}
    (hAS : A ⊆ S) (hA : volume A = 0)
    (hf :
      letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : Qm (Qb ℝ (Fin n))
          (Qa (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      Qy C f S) :
    m7 g (f '' A) = 0 := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change Qy C f S at hf
  have hH := (hf.mono hAS).hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
  rw [meK hA, mul_zero] at hH
  have aag : Measure.hausdorffMeasure (n : ℝ) (f '' A) = 0 := bot_unique hH
  delta m7
  simp only [Measure.smul_apply, aag, smul_zero]
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [Qu M] [Jc M]
  {Y : Type*} [Qg Y] [InnerProductSpace ℝ Y]
  [Qu Y] [Jc Y]
set_option backward.isDefEq.respectTransparency false in
theorem me3
    (g : RiemannianMetric n M) (L : Qb ℝ (Fin n) ≃L[ℝ] Y)
    {f : Qb ℝ (Fin n) → M} {S A : Set (Qb ℝ (Fin n))}
    {C : ℝ≥0} (hAS : A ⊆ S)
    (hf :
      letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : Qm (Qb ℝ (Fin n))
          (Qa (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      Qy C (f ∘ L.symm) (L '' S)) :
    m7 g (f '' A) ≤
      (C : ℝ≥0∞) ^ n * ENNReal.ofReal L.toLinearMap.normDet * volume A := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change Qy C (f ∘ L.symm) (L '' S) at hf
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
      congrArg (fun μ : Measure (Qb ℝ (Fin n)) ↦ μ A)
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
    (g : RiemannianMetric n M) (L : Qb ℝ (Fin n) ≃L[ℝ] Y)
    {f : Qb ℝ (Fin n) → M} {k : M → Y}
    {S A : Set (Qb ℝ (Fin n))} {C : ℝ≥0} (hAS : A ⊆ S)
    (hleft : ∀ x ∈ S, k (f x) = L x)
    (hk :
      letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : Qm (Qb ℝ (Fin n))
          (Qa (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      Qy C k (f '' S)) :
    ENNReal.ofReal L.toLinearMap.normDet * volume A ≤
      (C : ℝ≥0∞) ^ n * m7 g (f '' A) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change Qy C k (f '' S) at hk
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
      congrArg (fun μ : Measure (Qb ℝ (Fin n)) ↦ μ A)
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
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def asc (g : RiemannianMetric n M)
    (f : Qb ℝ (Fin n) → M) (x : Qb ℝ (Fin n)) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin n ↦ axQ g f x
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)))
set_option backward.isDefEq.respectTransparency false in
theorem fpB (g : RiemannianMetric n M)
    (f : Qb ℝ (Fin n) → M) (x : Qb ℝ (Fin n)) :
    letI : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    asc g f x = LinearMap.normDet
      (U := Qb ℝ (Fin n)) (V := Qa (𝓡 n) (f x))
      (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D : Qb ℝ (Fin n) →ₗ[ℝ] Qa (𝓡 n) (f x) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  have hsq := D.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [RCLike.ofReal_real_eq_id, id_eq] at hsq
  change Real.sqrt (Matrix.gram ℝ (fun i ↦ D (EuclideanSpace.basisFun (Fin n) ℝ i))).det =
    D.normDet
  rw [← hsq, Real.sqrt_sq D.normDet_nonneg]
theorem d9h (g : RiemannianMetric n M)
    (f : Qb ℝ (Fin n) → M) (x : Qb ℝ (Fin n)) :
    0 ≤ asc g f x := Real.sqrt_nonneg _
set_option backward.isDefEq.respectTransparency false in
theorem evZ (g : RiemannianMetric n M)
    {f : Qb ℝ (Fin n) → M} {x : Qb ℝ (Fin n)}
    (hD : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    0 < asc g f x := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [fpB]
  let D : Qb ℝ (Fin n) →ₗ[ℝ] Qa (𝓡 n) (f x) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  change 0 < D.normDet
  refine lt_of_le_of_ne D.normDet_nonneg ?_
  exact Ne.symm (fun h ↦ LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h
    (LinearMap.ker_eq_bot.mpr hD))
theorem dbU (g : RiemannianMetric n M)
    {f : Qb ℝ (Fin n) → M} {x : Qb ℝ (Fin n)}
    (hf : Qq (𝓡 n) (𝓡 n) 1 f x) :
    ContinuousAt (asc g f) x := by
  have hB := fVK g hf
  have a7E : ContinuousAt (fun y ↦ (fun i j : Fin n ↦ axQ g f y
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))) x :=
    continuousAt_pi.mpr fun _ ↦ continuousAt_pi.mpr fun _ ↦
      (hB.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact Real.continuous_sqrt.continuousAt.comp
    (continuous_id.matrix_det.continuousAt.comp a7E)
theorem meQ (g : RiemannianMetric n M)
    {f : Qb ℝ (Fin n) → M} {x : Qb ℝ (Fin n)}
    (hf : Qq (𝓡 n) (𝓡 n) 1 f x)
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
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
theorem y1B
    (hmax : 0 < iE) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T)) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ s ∈ Icc 0 iE, ∀ q : M,
      ∀ v : Qa (𝓡 n) q,
        (F.metric T).inner q v v ≤ Q * (F.metric (T - s)).inner q v v := by
  obtain ⟨K, hK, hbound⟩ := acn.2
  let A : ℝ := 2 * (n : ℝ) ^ 3 * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨Real.exp (A * iE), Real.exp_pos _, ?_⟩
  intro s hs q v
  let m := fun r : ℝ ↦ (F.metric (T - r)).inner q v v
  let H := fun r : ℝ ↦ Real.exp (A * r) * m r
  have hc : Qn H (Icc 0 iE) :=
    (by fun_prop : Continuous (fun r : ℝ ↦ Real.exp (A * r))).continuousOn.mul
      (qdy ko q v v)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 iE) :
      Qj H (Real.exp (A * r) *
        (A * m r + 2 * (F.connection (T - r)).e4 q v v)) r := by
    have he := ((hasDerivAt_id r).const_mul A).exp
    have hm := qdz (F := F) ko hr.1 hr.2 q v v
    apply (he.mul hm).congr_deriv
    simp only [id_eq, mul_one]
    dsimp only [m]
    ring
  have hn (r : ℝ) (hr : r ∈ Ioo 0 iE) :
      0 ≤ Real.exp (A * r) * (A * m r + 2 * (F.connection (T - r)).e4 q v v) := by
    apply mul_nonneg (Real.exp_pos _).le
    have ht : T - r ∈ Icc (T - iE) T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hb := y1C ko hr.1 hr.2 q
      ((le_abs_self _).trans (hbound (T - r) ht q)) v
    have nW := (abs_le.mp hb).1
    dsimp only [A, m]
    linarith only [nW]
  have hmono : MonotoneOn H (Icc 0 iE) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc
      (fun r hr ↦ (hd r (by simpa only [interior_Icc] using hr)).hasDerivWithinAt)
      (fun r hr ↦ hn r (by simpa only [interior_Icc] using hr))
  have hcomp := hmono ⟨le_rfl, hmax.le⟩ hs hs.1
  have hzero : H 0 = (F.metric T).inner q v v := by
    simp only [H, m, mul_zero, Real.exp_zero, sub_zero, one_mul]
  rw [hzero] at hcomp
  apply hcomp.trans
  apply mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hA))
  by_cases hv : v = 0
  · simp only [m, hv, map_zero, le_refl]
  · exact ((F.metric (T - s)).pos q v hv).le
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y1p (g : RiemannianMetric n M) (D : aO g)
    (q : M) (v w : Qa (𝓡 n) q) :
    2 * g.inner q (D.connection (FiberBundle.extend (Qb ℝ (Fin n)) v) q v) w =
      2 * mvfderiv (𝓡 n) (fun x ↦ g.inner x
        (FiberBundle.extend (Qb ℝ (Fin n)) v x)
        (FiberBundle.extend (Qb ℝ (Fin n)) w x)) q v -
      mvfderiv (𝓡 n) (fun x ↦ g.inner x
        (FiberBundle.extend (Qb ℝ (Fin n)) v x)
        (FiberBundle.extend (Qb ℝ (Fin n)) v x)) q w := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hv := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qb ℝ (Fin n)) v
  have hw := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qb ℝ (Fin n)) w
  have h₁ := D.a7t.mvfderiv_inner_eq
    (FiberBundle.extend (Qb ℝ (Fin n)) v) hv hw
  have h₂ := D.a7t.mvfderiv_inner_eq
    (FiberBundle.extend (Qb ℝ (Fin n)) w) hv hv
  have ht := (D.connection.torsion_eq_zero_iff.mp D.aTg) hv hw
  rw [y1f] at ht
  simp only [FiberBundle.extend_apply_self] at h₁ h₂ ht
  have hconn := sub_eq_zero.mp ht
  change mvfderiv (𝓡 n) (fun x ↦ g.inner x
    (FiberBundle.extend (Qb ℝ (Fin n)) v x)
    (FiberBundle.extend (Qb ℝ (Fin n)) w x)) q v =
    g.inner q (D.connection (FiberBundle.extend (Qb ℝ (Fin n)) v) q v) w +
      g.inner q v (D.connection (FiberBundle.extend (Qb ℝ (Fin n)) w) q v) at h₁
  change mvfderiv (𝓡 n) (fun x ↦ g.inner x
    (FiberBundle.extend (Qb ℝ (Fin n)) v x)
    (FiberBundle.extend (Qb ℝ (Fin n)) v x)) q w =
    g.inner q (D.connection (FiberBundle.extend (Qb ℝ (Fin n)) v) q w) v +
      g.inner q v (D.connection (FiberBundle.extend (Qb ℝ (Fin n)) v) q w) at h₂
  rw [g.symm q _ v] at h₂
  rw [hconn] at h₁
  linarith
set_option backward.isDefEq.respectTransparency false in
theorem qdq {f : M → ℝ} (q : M)
    (hf : Qq (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q) (v : Qa (𝓡 n) q) :
    mvfderiv (𝓡 n) (fun x ↦ mvfderiv (𝓡 n) f x
      (FiberBundle.extend (Qb ℝ (Fin n)) v x)) q v =
        fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 n) q).symm))
          (extChartAt (𝓡 n) q q) v v := by
  let e := extChartAt (𝓡 n) q
  let l := f ∘ e.symm
  let v' : Qb ℝ (Fin n) := v
  have hi : Qq (𝓡 n) (𝓡 n) 2 e.symm (e q) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      (extChartAt_target_mem_nhds (I := 𝓡 n) q)
  have hfl : Qr ℝ 2 l (e q) := by
    have hf' : Qq (𝓡 n) (𝓘(ℝ, ℝ)) 2 f (e.symm (e q)) := by
      simpa only [e, extChartAt_to_inv] using hf
    exact (hf'.comp (e q) hi).contDiffAt
  have hDl := (hfl.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let K := fun y ↦ fderiv ℝ l y v'
  have hK : Qk ℝ K (e q) :=
    hDl.clm_apply (differentiableAt_const v')
  have heq : (fun x ↦ mvfderiv (𝓡 n) f x
      (FiberBundle.extend (Qb ℝ (Fin n)) v x)) =ᶠ[𝓝 q] K ∘ e := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf,
      (chartAt (EuclideanSpace ℝ (Fin n)) q).open_source.mem_nhds (mem_chart_source _ _)]
      with x hx lC
    exact (gMs q v lC (hx.mdifferentiableAt two_ne_zero)).symm
  rw [aMc heq]
  have hchain := mfderiv_comp_apply q hK.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_chart_source _ _)) v
  rw [mfderiv_extChartAt_self, mfderiv_eq_fderiv] at hchain
  change mvfderiv (𝓡 n) (K ∘ e) q v = fderiv ℝ K (e q) v at hchain
  change mvfderiv (𝓡 n) (K ∘ e) q v = _
  rw [show mvfderiv (𝓡 n) (K ∘ e) q v = fderiv ℝ K (e q) v from hchain]
  have aZA := hDl.hasFDerivAt.clm_apply (hasFDerivAt_const v' (e q))
  have hEq := congrArg (fun D : Qb ℝ (Fin n) →L[ℝ] ℝ ↦ D v') aZA.fderiv
  simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    K, l] using hEq
theorem y1q (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} (q : M) (hf : Qq (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q)
    (v w : Qa (𝓡 n) q)
    (ays : ∀ a, mvfderiv (𝓡 n) f q a = g.inner q w a) :
    D.k8 f q v v =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 n) q).symm))
          (extChartAt (𝓡 n) q q) v v -
        mvfderiv (𝓡 n) (fun x ↦ g.inner x
          (FiberBundle.extend (Qb ℝ (Fin n)) v x)
          (FiberBundle.extend (Qb ℝ (Fin n)) w x)) q v +
        mvfderiv (𝓡 n) (fun x ↦ g.inner x
          (FiberBundle.extend (Qb ℝ (Fin n)) v x)
          (FiberBundle.extend (Qb ℝ (Fin n)) v x)) q w / 2 := by
  have hk := y1p g D q v w
  unfold aO.k8 aO.axg
  rw [FiberBundle.extend_apply_self, qdq q hf v,
    ays, g.symm q w _]
  linarith
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem qef (G : alj F T iE p)
    (Z : Qa (𝓡 n) p) (C : ℝ) {s : ℝ} (hs : 0 < s) (hmax : s ^ 2 < iE) :
    Qj (fun r : ℝ ↦ G.toapa.action Z (r ^ 2) + (2 * C / 3) * r ^ 3)
      (2 * s ^ 2 * ((F.connection (T - s ^ 2)).aF (G.gamma Z (s ^ 2)) +
        (F.metric (T - s ^ 2)).inner (G.gamma Z (s ^ 2))
          (jV (G.gamma Z) (s ^ 2)) (jV (G.gamma Z) (s ^ 2)) + C)) s := by
  have ha := (G.d8X Z (s ^ 2) (sq_pos_of_pos hs) hmax).comp s
    (h := fun r : ℝ ↦ r ^ 2)
    (hasDerivAt_pow 2 s)
  have hc := (hasDerivAt_pow 3 s).const_mul (2 * C / 3)
  apply (ha.add hc).congr_deriv
  simp only [aBX, Real.sqrt_sq hs.le]
  ring
theorem y3Q (G : alj F T iE p)
    (Z : Qa (𝓡 n) p) {τ C : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hR : ∀ s ∈ Icc 0 τ, ∀ q : M, -C ≤ (F.connection (T - s)).aF q) :
    -C * τ / 3 ≤ G.toapa.action Z τ / (2 * Real.sqrt τ) := by
  let H := fun s : ℝ ↦ G.toapa.action Z (s ^ 2) + (2 * C / 3) * s ^ 3
  let D := fun s : ℝ ↦ 2 * s ^ 2 *
    ((F.connection (T - s ^ 2)).aF (G.gamma Z (s ^ 2)) +
      (F.metric (T - s ^ 2)).inner (G.gamma Z (s ^ 2))
        (jV (G.gamma Z) (s ^ 2)) (jV (G.gamma Z) (s ^ 2)) + C)
  have hc : Qn H (Icc 0 (Real.sqrt τ)) := by
    apply ContinuousOn.add _ (by fun_prop)
    apply (mjS G Z hτ hmax).comp (by fun_prop)
    intro s hs
    exact ⟨sq_nonneg s, by nlinarith [Real.sq_sqrt hτ.le, hs.1, hs.2]⟩
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (Real.sqrt τ)) : Qj H (D s) s := by
    apply qef G Z C hs.1
    have hsτ : s ^ 2 ≤ τ := by nlinarith [Real.sq_sqrt hτ.le, hs.1, hs.2]
    exact hsτ.trans_lt hmax
  have hnonneg (s : ℝ) (hs : s ∈ Ioo 0 (Real.sqrt τ)) : 0 ≤ D s := by
    have hsτ : s ^ 2 ∈ Icc 0 τ :=
      ⟨sq_nonneg s, by nlinarith [Real.sq_sqrt hτ.le, hs.1, hs.2]⟩
    have hscalar := hR (s ^ 2) hsτ (G.gamma Z (s ^ 2))
    have dCI : 0 ≤ (F.metric (T - s ^ 2)).inner (G.gamma Z (s ^ 2))
        (jV (G.gamma Z) (s ^ 2)) (jV (G.gamma Z) (s ^ 2)) := by
      by_cases hv : jV (n := n) (G.gamma Z) (s ^ 2) = 0
      · rw [hv, map_zero]
      · exact ((F.metric (T - s ^ 2)).pos _ _ hv).le
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (by linarith)
  have hm : MonotoneOn H (Icc 0 (Real.sqrt τ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc
      (fun s hs ↦ (hd s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt)
      (fun s hs ↦ hnonneg s (by simpa only [interior_Icc] using hs))
  have hzero : H 0 = 0 := by
    simp only [H, zero_pow (by omega : (2 : ℕ) ≠ 0), zero_pow (by omega : (3 : ℕ) ≠ 0),
      apa.action, ag4, intervalIntegral.integral_same,
      mul_zero, add_zero]
  have j6 : H (Real.sqrt τ) =
      G.toapa.action Z τ + (2 * C / 3) * τ * Real.sqrt τ := by
    dsimp only [H]
    rw [Real.sq_sqrt hτ.le]
    rw [show (Real.sqrt τ) ^ 3 = τ * Real.sqrt τ by
      rw [pow_succ, Real.sq_sqrt hτ.le]]
    ring
  have hbound := hm (left_mem_Icc.mpr (Real.sqrt_nonneg τ))
    (right_mem_Icc.mpr (Real.sqrt_nonneg τ)) (Real.sqrt_nonneg τ)
  rw [hzero, j6] at hbound
  apply (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 hτ))).mpr
  nlinarith only [hbound]
variable [Ja M] [T3Space M]
theorem qd9
    (hL : an6 F T iE) (G : alj F T iE p)
    (acn : azg F (Icc (T - iE) T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → τ < iE → ∀ q : M,
      -C * τ / 3 ≤ aat F T p q τ := by
  obtain ⟨C, hC, hbound⟩ := iq9 F acn
  refine ⟨C, hC, ?_⟩
  intro τ hτ hmax q
  obtain ⟨Z, _, _, afT⟩ := f1K hL G q τ hτ hmax
  rw [afT]
  apply y3Q G Z hτ hmax
  intro s hs y
  have ht : T - s ∈ Icc (T - iE) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact (abs_le.mp (hbound (T - s) ht y)).1
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ja M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem qc7
    (hL : an6 F T iE) (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) : SecondCountableTopology M := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : Qm (Qb ℝ (Fin n))
      (Qa (𝓡 n) : M → Type _) :=
    ⟨⟨(F.metric T).inner, (F.metric T).toContinuousRiemannianMetric.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : FiniteDimensional ℝ (Qa (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Qb ℝ (Fin n)))
  have hcont : Continuous (fun Z : Qa (𝓡 n) p ↦ G.gamma Z τ) := by
    apply continuous_iff_continuousAt.mpr
    intro Z
    exact (G.bwt.continuousOn.continuousAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ Z, hτ, hmax⟩)).comp
      (continuous_id.prodMk continuous_const).continuousAt
  have hsurj : Function.Surjective (fun Z : Qa (𝓡 n) p ↦ G.gamma Z τ) := by
    intro q
    obtain ⟨Z, hZ, _⟩ := f1K hL G q τ hτ hmax
    exact ⟨Z, hZ⟩
  let : TopologicalSpace.SeparableSpace M := hsurj.denseRange.separableSpace hcont
  exact UniformSpace.secondCountable_of_separable M
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ja M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem mjI
    (hL : an6 F T iE) (G : alj F T iE p)
    (Z : Qa (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hmin : aEx F T 0 τ (G.path Z τ hτ hmax)) :
    aat F T p (G.gamma Z τ) τ =
      G.toapa.action Z τ / (2 * Real.sqrt τ) := by
  apply le_antisymm (iE0 hL G Z τ hτ hmax)
  obtain ⟨path, hp, hq, _, uj⟩ :=
    hL.c0N τ hτ hmax.le p (G.gamma Z τ)
  have hcomp := hmin path
    (by rw [G.aFA, G.bfQ]; exact hp)
    (by rw [G.aFA]; exact hq)
  rw [G.aFA] at hcomp
  rw [uj]
  exact div_le_div_of_nonneg_right hcomp (by positivity)
set_option backward.isDefEq.respectTransparency false in
theorem y0B
    (hL : an6 F T iE) (G : alj F T iE p)
    (Z : Qa (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hmin : aEx F T 0 τ (G.path Z τ hτ hmax))
    (hl : Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun q ↦ aat F T p q τ)
      (G.gamma Z τ)) (W : Qa (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ aat F T p q τ) (G.gamma Z τ)
        (G.toapa.aGm Z τ W) =
      (F.metric (T - τ)).inner (G.gamma Z τ) (jV (G.gamma Z) τ)
        (G.toapa.aGm Z τ W) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have htime : (Z, τ) ∈ (univ : Set (Qa (𝓡 n) p)) ×ˢ Ioo 0 iE :=
    ⟨mem_univ _, hτ, hmax⟩
  have hE : Qh (𝓘(ℝ, Qa (𝓡 n) p)) (𝓡 n)
      (fun V ↦ G.gamma V τ) Z :=
    ((G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds htime)).comp Z
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hA : Qk ℝ (fun V ↦ G.toapa.action V τ) Z :=
    ((G.cSo.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds htime)).comp Z
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  let c : ℝ := (2 * Real.sqrt τ)⁻¹
  let cost : Qa (𝓡 n) p → ℝ :=
    fun V ↦ c * G.toapa.action V τ
  let pull : Qa (𝓡 n) p → ℝ := fun V ↦ aat F T p (G.gamma V τ) τ
  have aUe : Qk ℝ cost Z := hA.const_mul c
  have hpull : Qk ℝ pull Z := by
    exact (hl.comp (f := fun V ↦ G.gamma V τ) Z hE).differentiableAt
  have kS : cost Z = pull Z := by
    dsimp [cost, pull, c]
    rw [mjI hL G Z hτ hmax hmin,
      div_eq_mul_inv, mul_comm]
  have hlocal : IsLocalMin (cost - pull) Z := by
    apply Filter.Eventually.of_forall
    intro V
    have hle := iE0 hL G V τ hτ hmax
    change cost Z - pull Z ≤ cost V - pull V
    rw [kS, sub_self]
    apply sub_nonneg.mpr
    simpa only [cost, pull, c, div_eq_mul_inv, mul_comm] using hle
  have hderiv := hlocal.fderiv_eq_zero
  rw [fderiv_sub aUe hpull] at hderiv
  have heq : fderiv ℝ pull Z = fderiv ℝ cost Z := (sub_eq_zero.mp hderiv).symm
  have hchain : fderiv ℝ pull Z W =
      mvfderiv (𝓡 n) (fun q ↦ aat F T p q τ) (G.gamma Z τ)
        (G.toapa.aGm Z τ W) := by
    have h := mfderiv_comp_apply Z hl hE W
    rw [mfderiv_eq_fderiv] at h
    exact h
  rw [← hchain, heq]
  dsimp only [cost]
  rw [fderiv_const_mul hA c]
  simp only [smul_apply, smul_eq_mul]
  rw [G.iCt Z τ hτ hmax W]
  dsimp only [c]
  have hden : 2 * Real.sqrt τ ≠ 0 := by positivity
  field_simp
theorem iE2
    (hL : an6 F T iE) (G : alj F T iE p)
    (Z : Qa (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hmin : aEx F T 0 τ (G.path Z τ hτ hmax))
    (hl : Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun q ↦ aat F T p q τ)
      (G.gamma Z τ))
    (hsurj : Function.Surjective (G.toapa.aGm Z τ))
    (v : Qa (𝓡 n) (G.gamma Z τ)) :
    mvfderiv (𝓡 n) (fun q ↦ aat F T p q τ) (G.gamma Z τ) v =
      (F.metric (T - τ)).inner (G.gamma Z τ) (jV (G.gamma Z) τ) v := by
  obtain ⟨W, rfl⟩ := hsurj v
  exact y0B hL G Z hτ hmax hmin hl W
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
theorem y0e {f g : ℝ → ℝ} {s : ℝ}
    (hf : Qk ℝ f s) (hg : Qk ℝ g s)
    (heq : f s = g s) (hle : ∀ᶠ t in 𝓝 s, f t ≤ g t) :
    deriv f s = deriv g s := by
  have hmin : IsLocalMin (g - f) s := by
    filter_upwards [hle] with t ht
    simpa only [Pi.sub_apply, heq, sub_self] using sub_nonneg.mpr ht
  have hzero := hmin.deriv_eq_zero
  rw [deriv_sub hg hf] at hzero
  exact (sub_eq_zero.mp hzero).symm
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M]
theorem lNj {f : M → ℝ} {q : M}
    (hf : Qh (𝓡 n) (𝓘(ℝ, ℝ)) f q) (hmin : IsLocalMin f q) :
    mvfderiv (𝓡 n) f q = 0 := by
  have hmin' : IsLocalMin f ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) := by
    simpa only [extChartAt_to_inv] using hmin
  have lC := hmin'.comp_continuous (continuousAt_extChartAt_symm (I := 𝓡 n) q)
  rw [hf.mvfderiv]
  ext v
  change (fderivWithin ℝ (writtenInExtChartAt (𝓡 n) (𝓘(ℝ, ℝ)) q f)
    (Set.range (𝓡 n)) ((extChartAt (𝓡 n) q) q)) v = (0 : ℝ)
  simpa only [writtenInExtChartAt, extChartAt_self_eq, modelWithCornersSelf_coe,
    Function.id_comp, Set.range_id, fderivWithin_univ, zero_apply]
    using congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v)
      lC.fderiv_eq_zero
theorem y0f {f g : M → ℝ} {q : M}
    (hf : Qh (𝓡 n) (𝓘(ℝ, ℝ)) f q)
    (hg : Qh (𝓡 n) (𝓘(ℝ, ℝ)) g q)
    (heq : f q = g q) (hle : ∀ᶠ x in 𝓝 q, f x ≤ g x) :
    mvfderiv (𝓡 n) f q = mvfderiv (𝓡 n) g q := by
  have hmin : IsLocalMin (g - f) q := by
    filter_upwards [hle] with x hx
    simpa only [Pi.sub_apply, heq, sub_self] using sub_nonneg.mpr hx
  have hzero := lNj (hg.sub hf) hmin
  rw [mvfderiv_sub hg hf] at hzero
  exact (sub_eq_zero.mp hzero).symm
variable [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p q : M} {τ : ℝ}
theorem y0g (r : aZQ F T iE p q τ)
    (B : cKD F T p q τ) :
    deriv (fun s ↦ B.representative (q, s)) τ =
      deriv (fun s ↦ aat F T p q s) τ := by
  obtain ⟨d, hd⟩ := B.fUl_derivative
  have hdom : ∀ᶠ z : M × ℝ in 𝓝 (q, τ),
      aat F T p z.1 z.2 ≤ B.representative z :=
    Filter.eventually_of_mem (B.a5x.mem_nhds B.aCc) B.dominates
  exact (y0e (y0h r).differentiableAt
    hd.differentiableAt B.touches.symm
    ((continuous_const.prodMk continuous_id).continuousAt hdom)).symm
theorem y0i
    (r : aZQ F T iE p q τ)
    (B : cKD F T p q τ) :
    mvfderiv (𝓡 n) (fun x ↦ B.representative (x, τ)) q =
      mvfderiv (𝓡 n) (fun x ↦ aat F T p x τ) q := by
  have hdom : ∀ᶠ z : M × ℝ in 𝓝 (q, τ),
      aat F T p z.1 z.2 ≤ B.representative z :=
    Filter.eventually_of_mem (B.a5x.mem_nhds B.aCc) B.dominates
  exact (y0f
    ((iE1 r).mdifferentiableAt (by simp))
    (B.dSj.mdifferentiableAt (by simp)) B.touches.symm
    ((continuous_id.prodMk continuous_const).continuousAt hdom)).symm
theorem y0j (r : aZQ F T iE p q τ)
    (B : cKD F T p q τ) :
    aTL F T B.representative τ q =
      aTL F T (fun z ↦ aat F T p z.1 z.2) τ q := by
  unfold aTL
  rw [y0i r B]
theorem y0k [Ja M]
    (akk : aKl F T iE)
    (G : alj F T iE p)
    (z : M × ℝ) (hz : z ∈ Set.univ ×ˢ Set.Ioo 0 iE) :
    ∃ U : Set (M × ℝ), IsOpen U ∧ z ∈ U ∧
      U ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ U ∩ G.cBb,
        |deriv (fun s ↦ aat F T p w.1 s) w.2| ≤ C ∧
        aTL F T
          (fun y ↦ aat F T p y.1 y.2) w.2 w.1 ≤ C := by
  obtain ⟨N, b7c, hzN, fPW, C, hC, hbounds⟩ :=
    akk.j2v p z hz
  refine ⟨N, b7c, hzN, fPW, C, hC, ?_⟩
  intro w hw
  obtain ⟨B, htime, oD, _⟩ := hbounds w hw.1
  let r := G.cBc w hw.2
  rw [y0g r B] at htime
  rw [y0j r B] at oD
  exact ⟨htime, oD⟩
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ja M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y0c
    (hL : an6 F T iE) (G : alj F T iE p)
    (z : M × ℝ) (hz : z ∈ Set.univ ×ˢ Set.Ioo 0 iE) :
    LowerSemicontinuousAt (fun w : M × ℝ ↦ aat F T p w.1 w.2) z := by
  let : Jd M := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qa (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Qb ℝ (Fin n)))
  let : ProperSpace (Qa (𝓡 n) p) := FiniteDimensional.proper ℝ _
  obtain ⟨Q, bGq, hzQ, cPx⟩ := exists_compact_subset
    (isOpen_univ.prod isOpen_Ioo) hz
  obtain ⟨A, _hA, lYV⟩ := G.qc3 Q bGq cPx
  let I : Set ℝ := Prod.snd '' Q
  have dO9 : I ⊆ Set.Ioo 0 iE := by
    rintro s ⟨w, hw, rfl⟩
    exact (cPx hw).2
  let K : Set (Qa (𝓡 n) p × ℝ) := Metric.closedBall 0 A ×ˢ I
  have hK : Qx K :=
    (isCompact_closedBall (0 : Qa (𝓡 n) p) A).prod
      (bGq.image continuous_snd)
  have bMF : K ⊆ Set.univ ×ˢ Set.Ioo 0 iE :=
    fun _ hw ↦ ⟨Set.mem_univ _, dO9 hw.2⟩
  let endpoint : Qa (𝓡 n) p × ℝ → M × ℝ :=
    fun w ↦ (G.gamma w.1 w.2, w.2)
  let cost : Qa (𝓡 n) p × ℝ → ℝ :=
    fun w ↦ G.toapa.action w.1 w.2 / (2 * Real.sqrt w.2)
  have ao4 : Qn endpoint K :=
    (G.bwt.continuousOn.mono bMF).prodMk continuous_snd.continuousOn
  have aUe : Qn cost K := by
    apply (G.cSo.continuousOn.mono bMF).div
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_snd)).continuousOn
    intro w hw
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (bMF hw).2.1).ne'
  apply yZ8
    (mem_interior_iff_mem_nhds.mp hzQ) hK ao4 aUe
  · intro w hw
    have chQ := (cPx hw).2
    obtain ⟨Z, erH, iBd, gIi⟩ :=
      f1K hL G w.1 w.2 chQ.1 chQ.2
    have fLr : (F.metric T).cV p Z ≤ A :=
      lYV Z w.2 chQ.1 chQ.2 (by simpa only [erH] using hw) iBd
    have y0d : ‖Z‖ ≤ A := by
      rw [norm_eq_sqrt_real_inner]
      exact fLr
    refine ⟨(Z, w.2), ⟨?_, ⟨w, hw, rfl⟩⟩, ?_, gIi.symm⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using y0d
    · exact Prod.ext erH rfl
  · intro w hw j2u
    have htime := (bMF hw).2
    have hbound := iE0 hL G w.1 w.2 htime.1 htime.2
    have fO : G.gamma w.1 w.2 = z.1 := congrArg Prod.fst j2u
    have kJ : w.2 = z.2 := congrArg Prod.snd j2u
    change aat F T p z.1 z.2 ≤
      G.toapa.action w.1 w.2 / (2 * Real.sqrt w.2)
    rw [fO, kJ] at hbound
    simpa only [kJ] using hbound
theorem eXw
    (hL : an6 F T iE)
    (akk : aKl F T iE) (p : M) :
    Qn (fun z : M × ℝ ↦ aat F T p z.1 z.2)
      (Set.univ ×ˢ Set.Ioo 0 iE) := by
  obtain ⟨G⟩ := akk.euq p
  intro z hz
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨y0c hL G z hz,
      mjG akk hz.2.1 hz.2.2⟩
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem iEZ.yZU
    {J : Set ℝ} {F : bY n M J} {a b t : ℝ}
    (h : iEZ F (Icc a b)) (hJ : Ioo a b ⊆ J)
    (ht : t ∈ Ioo a b) (x : M) : (F.connection t).aF x = 0 := by
  obtain ⟨e, he⟩ := h
  have m5 (v w : Qa (𝓡 n) x) : (F.connection t).e4 x v w = 0 := by
    have hz : Qw (fun s ↦ (F.metric s).inner x v w) 0 (Ioo a b) t := by
      apply (hasDerivWithinAt_const t (Ioo a b)
        (inner ℝ (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))).congr
      · intro s hs
        exact he s ⟨hs.1.le, hs.2.le⟩ x v w
      · exact he t ⟨ht.1.le, ht.2.le⟩ x v w
    have hd : UniqueDiffWithinAt ℝ (Ioo a b) t := isOpen_Ioo.uniqueDiffWithinAt ht
    have hderiv := ((F.equation t (hJ ht) x v w).mono hJ).derivWithin hd
    rw [hz.derivWithin hd] at hderiv
    linarith
  simp only [aO.aF, m5, Finset.sum_const_zero]
theorem yZV
    [Qu M] [Jc M] [T3Space M]
    {F : bY n M (Iic 0)} {R τ : ℝ}
    (Q : dRc F 0 R) (hτ : 0 < τ) (hR : τ < R)
    (p x : M) (hscalar : 0 < (F.connection (-τ / 2)).aF x) :
    bjB F 0 p τ < bFY n := by
  apply lt_of_le_of_ne (Q.inm p τ hτ hR).2
  intro heq
  have hflat := Q.qcX p τ hτ hR heq
  have hz := hflat.yZU
    (by intro s hs; exact hs.2.le) (t := -τ / 2)
    (by constructor <;> linarith) x
  linarith
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def qes (G : alj F T iE p) (τ : ℝ)
    (hsource : (aym G τ).source = univ)
    (htarget : (aym G τ).target = univ) :
    Jj (𝓡 n) (𝓡 n) (Qb ℝ (Fin n)) M ∞ where
  toEquiv :=
    { toFun := aym G τ
      invFun := (aym G τ).symm
      left_inv := fun x ↦ (aym G τ).left_inv (hsource.symm ▸ mem_univ x)
      right_inv := fun q ↦ (aym G τ).right_inv (htarget.symm ▸ mem_univ q) }
  contMDiff_toFun := by
    apply contMDiffOn_univ.mp
    have h := mjO G τ
    rwa [hsource] at h
  contMDiff_invFun := by
    apply contMDiffOn_univ.mp
    have h := qdJ G τ
    rwa [htarget] at h
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Ja M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
  {p q : M} {τ : ℝ}
theorem y3j
    (akk : aKl F T iE)
    (r : aZQ F T iE p q τ) :
    (F.connection (T - τ)).laplacian (fun x ↦ aat F T p x τ) q ≤
      -deriv (fun s ↦ aat F T p q s) τ +
        ((n : ℝ) / 2 - aat F T p q τ) / τ := by
  have h := (akk.dFZ p q τ r).2.2.2.1
  rw [(gMr r).deriv_eq, mjJ r,
    r.cbo (q, τ) r.aCc] at h
  simpa only [cic, sub_eq_add_neg, add_comm] using
    (le_sub_iff_add_le').mpr h
theorem qd3
    (akk : aKl F T iE)
    (r : aZQ F T iE p q τ) (φ : M → ℝ) :
    let H := -deriv (fun s ↦ aat F T p q s) τ +
      ((n : ℝ) / 2 - aat F T p q τ) / τ
    f1J F T p τ φ q =
      φ q * H - aat F T p q τ * (F.connection (T - τ)).laplacian φ q ∧
    dVD F T p τ φ q =
      -2 * (φ q * H - aat F T p q τ * (F.connection (T - τ)).laplacian φ q) := by
  have ht := (akk.dFZ p q τ r).1
  have hg := (akk.dFZ p q τ r).2.1
  rw [(gMr r).deriv_eq,
    r.cbo (q, τ) r.aCc] at ht
  rw [j2y r, r.cbo (q, τ) r.aCc] at hg
  dsimp only
  simp only [f1J, dVD, ht, hg]
  constructor <;> ring
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def iF7 (D : aO g) (f : M → ℝ)
    (c : ℝ) (x : M) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ i, ∑ j, (D.e4 x (b i) (b j) + D.k8 f x (b i) (b j) -
    c * g.inner x (b i) (b j)) ^ 2
theorem zjH (D : aO g)
    {f : M → ℝ} (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (x : M) :
    D.iF7 f c x = 0 ↔
      ∀ u v : Qa (𝓡 n) x,
        D.e4 x u v + D.k8 f x u v - c * g.inner x u v = 0 := by
  classical
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let R := ∑ k, D.a3N x (b k) (b k)
  have hR (u v : Qa (𝓡 n) x) : R u v = D.e4 x u v := by
    simp only [R, LinearMap.sum_apply,
      bEt, e4, b]
  have hH (u v : Qa (𝓡 n) x) :
      D.k8 f x u v = g.inner x (D.connection (D.gradient f) x u) v :=
    D.aHf (hf x) u v
  constructor
  · intro h u v
    have dbG (i j : Fin (Module.finrank ℝ (Qa (𝓡 n) x))) :
        D.e4 x (b i) (b j) + D.k8 f x (b i) (b j) -
          c * g.inner x (b i) (b j) = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg
          (D.e4 x (b i) (b j) + D.k8 f x (b i) (b j) -
            c * g.inner x (b i) (b j)))).mp h i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg (D.e4 x (b i) (b j) + D.k8 f x (b i) (b j) -
          c * g.inner x (b i) (b j)))).mp hi j (Finset.mem_univ j))
    rw [← hR, hH, ← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j _
    have he := dbG j i
    rw [← hR, hH] at he
    linear_combination (b.repr v i * b.repr u j) * he
  · intro h
    simp only [iF7, h, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_const_zero]
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
section iCK
variable {M₃ : Type u} [Qc M₃]
  [Qd (Qb ℝ (Fin 3)) M₃]
  [Qe (𝓡 3) ∞ M₃] [Qu M₃] [Jc M₃]
  [T2Space M₃] [T3Space M₃] [SecondCountableTopology M₃]
  [Ja M₃]
structure mmo {P : Type u}
    [Qc P] [Qd (Qb ℝ (Fin 3)) P]
    [Qe (𝓡 3) ∞ P] where
  form : ∀ p : P,
    AlternatingMap ℝ (Qa (𝓡 3) p) ℝ (Fin 3)
  nonvanishing : ∀ p : P, ∃ u : Fin 3 → Qa (𝓡 3) p,
    form p u ≠ 0
  cuy : ∀ (X : Fin 3 → (∀ p : P, Qa (𝓡 3) p)),
    (∀ i, Qs (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, Qb ℝ (Fin 3))) ∞
      (fun p : P => Bundle.TotalSpace.mk'
        (Qb ℝ (Fin 3)) (E := fun x : P => Qa (𝓡 3) x)
        p (X i p))) →
    Qs (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p => form p (fun i => X i p))
structure bMS {P : Type u}
    [Qc P] [Qd (Qb ℝ (Fin 3)) P]
    [Qe (𝓡 3) ∞ P] where
  surface : Type u
  aFT : Qc surface
  a0Z : Qd (Qb ℝ (Fin 2)) surface
  a4F : Qe (𝓡 2) ∞ surface
  aEC :
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 2)) surface := a0Z
    letI : Qe (𝓡 2) ∞ surface := a4F
    Jj (𝓡 2) (𝓡 2) surface aZ ∞
  cC3 : ℝ → @RiemannianMetric 2 surface aFT
    a0Z a4F
  qhF : ∀ t, @aO 2 surface aFT
    a0Z a4F (cC3 t)
  zdn : ∀ t : ℝ, t < 0 →
    @aC7 2 surface aFT
      a0Z a4F (cC3 t) (qhF t)
  gKS : ∀ t : ℝ, t < 0 →
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 2)) surface := a0Z
    letI : Qe (𝓡 2) ∞ surface := a4F
    ∀ p : surface, ∀ u v : Qa (𝓡 2) p,
      (cC3 t).inner p u v = (-2 * t) * inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun x : surface => (aEC x).1) p u)
        (mfderiv (𝓡 2) (𝓡 3) (fun x : surface => (aEC x).1) p v)
  aUV :
    letI : Qc surface := aFT
    Qd (Qb ℝ (Fin 3)) (surface × ℝ)
  aZ7 :
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    Qe (𝓡 3) ∞ (surface × ℝ)
  dVy :
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 2)) surface := a0Z
    letI : Qe (𝓡 2) ∞ surface := a4F
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    Qs (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (id : surface × ℝ → surface × ℝ)
  eXP :
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 2)) surface := a0Z
    letI : Qe (𝓡 2) ∞ surface := a4F
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    Qs ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (id : surface × ℝ → surface × ℝ)
  bMR : ∀ _t : ℝ,
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    letI : Qe (𝓡 3) ∞ (surface × ℝ) := aZ7
    RiemannianMetric 3 (surface × ℝ)
  f0B : ∀ t : ℝ,
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    letI : Qe (𝓡 3) ∞ (surface × ℝ) := aZ7
    aO (bMR t)
  orientation :
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    letI : Qe (𝓡 3) ∞ (surface × ℝ) := aZ7
    mmo (P := surface × ℝ)
  cTS :
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    letI : Qe (𝓡 3) ∞ (surface × ℝ) := aZ7
    Jj (𝓡 3) (𝓡 3) P (surface × ℝ) ∞
  cKu : ∀ p : surface × ℝ,
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    letI : Qe (𝓡 3) ∞ (surface × ℝ) := aZ7
    Qa (𝓡 3) p → Qa (𝓡 2) p.1
  cTT : ∀ p : surface × ℝ,
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    letI : Qe (𝓡 3) ∞ (surface × ℝ) := aZ7
    Qa (𝓡 3) p → ℝ
  f0A :
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 2)) surface := a0Z
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    ∀ p : surface × ℝ, ∀ v : Qa (𝓡 3) p,
      cKu p v =
        mfderiv (𝓡 3) (𝓡 2) (Prod.fst : surface × ℝ → surface) p v
  gMW :
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    ∀ p : surface × ℝ, ∀ v : Qa (𝓡 3) p,
      cTT p v =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Prod.snd : surface × ℝ → ℝ) p v
  zdo : ∀ p : surface × ℝ,
    Function.Surjective (fun z ↦
      (cKu p z, cTT p z))
  kNY_formula : ∀ t : ℝ, t < 0 →
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    letI : Qe (𝓡 3) ∞ (surface × ℝ) := aZ7
    ∀ p : surface × ℝ, ∀ u v : Qa (𝓡 3) p,
      (bMR t).inner p u v =
          (cC3 t).inner p.1 (cKu p u)
          (cKu p v) +
        cTT p u * cTT p v
structure dFU {S : akq 3 M₃}
    (G : apL S) extends bMS (P := M₃) where
  jZF : ∀ t : ℝ, t < 0 →
    letI : Qc surface := aFT
    letI : Qd (Qb ℝ (Fin 3)) (surface × ℝ) := aUV
    letI : Qe (𝓡 3) ∞ (surface × ℝ) := aZ7
    ∀ p : M₃, ∀ u v : Qa (𝓡 3) p,
      (G.flow.metric t).inner p u v =
        (bMR t).inner (cTS p)
          (mfderiv (𝓡 3) (𝓡 3) cTS p u)
          (mfderiv (𝓡 3) (𝓡 3) cTS p v)
structure a3l {S : akq 3 M₃}
    (G : apL S) where
  cover : Type u
  a4E : Qc cover
  a61 : Qd (Qb ℝ (Fin 3)) cover
  a62 : Qe (𝓡 3) ∞ cover
  product :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    bMS (P := cover)
  involution :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    letI : Qc product.surface := product.aFT
    product.surface × ℝ → product.surface × ℝ
  fqg :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    letI : Qc product.surface := product.aFT
    Function.Involutive involution
  fSp :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    letI : Qc product.surface := product.aFT
    ∀ p, involution p ≠ p
  cmR :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    letI : Qc product.surface := product.aFT
    letI : Qd (Qb ℝ (Fin 3)) (product.surface × ℝ) :=
      product.aUV
    letI : Qe (𝓡 3) ∞ (product.surface × ℝ) := product.aZ7
    Qs (𝓡 3) (𝓡 3) ∞ involution
  fSq :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    letI : Qc product.surface := product.aFT
    letI : Qd (Qb ℝ (Fin 3)) (product.surface × ℝ) :=
      product.aUV
    letI : Qe (𝓡 3) ∞ (product.surface × ℝ) := product.aZ7
    ∀ t : ℝ, t < 0 → ∀ p : product.surface × ℝ,
      ∀ u v : Qa (𝓡 3) p,
        (product.bMR t).inner p u v =
          (product.bMR t).inner (involution p)
            (mfderiv (𝓡 3) (𝓡 3) involution p u)
            (mfderiv (𝓡 3) (𝓡 3) involution p v)
  aQD : Type u
  bAN : Qc aQD
  bF1 : Qd (Qb ℝ (Fin 3)) aQD
  bTy : Qe (𝓡 3) ∞ aQD
  quotient_map :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    letI : Qc product.surface := product.aFT
    letI : Qd (Qb ℝ (Fin 3)) (product.surface × ℝ) :=
      product.aUV
    letI : Qe (𝓡 3) ∞ (product.surface × ℝ) := product.aZ7
    product.surface × ℝ → aQD
  do7 :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    letI : Qc product.surface := product.aFT
    letI : Qd (Qb ℝ (Fin 3)) (product.surface × ℝ) :=
      product.aUV
    letI : Qe (𝓡 3) ∞ (product.surface × ℝ) := product.aZ7
    letI : Qc aQD := bAN
    letI : Qd (Qb ℝ (Fin 3)) aQD := bF1
    letI : Qe (𝓡 3) ∞ aQD := bTy
    Qs (𝓡 3) (𝓡 3) ∞ quotient_map
  eR3 :
    letI : Qc cover := a4E
    letI : Qc product.surface := product.aFT
    Function.Surjective quotient_map
  iB5 :
    letI : Qc cover := a4E
    letI : Qc product.surface := product.aFT
    ∀ p q, quotient_map p = quotient_map q ↔ q = p ∨ q = involution p
  mmp :
    @bY 3 aQD bAN bF1 bTy
      (Set.Iio 0)
  cgZ : ∀ _t : ℝ,
    @RiemannianMetric 3 aQD bAN bF1 bTy
  dDe : ∀ t : ℝ,
    @aO 3 aQD bAN bF1 bTy
      (cgZ t)
  zdp : ∀ t : ℝ, t < 0 →
    mmp.metric t = cgZ t
  zdq : ∀ t : ℝ, t < 0 →
    HEq (mmp.connection t) (dDe t)
  eWA :
    letI : Qc cover := a4E
    letI : Qd (Qb ℝ (Fin 3)) cover := a61
    letI : Qe (𝓡 3) ∞ cover := a62
    letI : Qc product.surface := product.aFT
    letI : Qd (Qb ℝ (Fin 3)) (product.surface × ℝ) :=
      product.aUV
    letI : Qe (𝓡 3) ∞ (product.surface × ℝ) := product.aZ7
    letI : Qc aQD := bAN
    letI : Qd (Qb ℝ (Fin 3)) aQD := bF1
    letI : Qe (𝓡 3) ∞ aQD := bTy
    ∀ t : ℝ, t < 0 → ∀ p : product.surface × ℝ,
      ∀ u v : Qa (𝓡 3) p,
        (product.bMR t).inner p u v =
          (cgZ t).inner (quotient_map p)
            (mfderiv (𝓡 3) (𝓡 3) quotient_map p u)
            (mfderiv (𝓡 3) (𝓡 3) quotient_map p v)
  f0z :
    letI : Qc aQD := bAN
    letI : Qd (Qb ℝ (Fin 3)) aQD := bF1
    letI : Qe (𝓡 3) ∞ aQD := bTy
    ∃ e : Jj (𝓡 3) (𝓡 3) M₃ aQD ∞, ∀ t : ℝ, t < 0 →
      ∀ p : M₃, ∀ u v : Qa (𝓡 3) p,
        (G.flow.metric t).inner p u v =
          (cgZ t).inner (e p)
            (mfderiv (𝓡 3) (𝓡 3) e p u)
            (mfderiv (𝓡 3) (𝓡 3) e p v)
end iCK
end PoincareMT
end
section
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
variable {n : ℕ} {E F : Type*}
  [Qg E] [Qi ℝ E]
  [Qg F] [Qi ℝ F]
  {Ω : Set (Qb ℝ (Fin n))}
theorem ax4.fderiv
    {f : ℕ → Qb ℝ (Fin n) → E}
    (hf : ax4 Ω f) :
    ax4 Ω (fun k => fderiv ℝ (f k)) := by
  intro K hK hKΩ m
  simpa only [norm_iteratedFDeriv_fderiv] using hf K hK hKΩ (m + 1)
theorem a2s.fderiv
    {f : ℕ → Qb ℝ (Fin n) → E}
    (hf : a2s Ω f) :
    a2s Ω (fun k => fderiv ℝ (f k)) := by
  intro K hK hKΩ
  filter_upwards [hf K hK hKΩ] with k ⟨U, hU, hKU, hk⟩
  exact ⟨U, hU, hKU, hk.fderiv_of_isOpen hU (by simp)⟩
theorem ax4.clm
    {f : ℕ → Qb ℝ (Fin n) → E}
    (hf : ax4 Ω f)
    (hs : a2s Ω f) (L : E →L[ℝ] F) :
    ax4 Ω (fun k x => L (f k x)) := by
  intro K hK hKΩ m
  obtain ⟨B, hB⟩ := hf K hK hKΩ m
  refine ⟨‖L‖ * B, ?_⟩
  filter_upwards [hB, hs K hK hKΩ] with k hk ⟨U, hU, hKU, hks⟩ x hx
  exact (L.norm_iteratedFDeriv_comp_left (hks.contDiffAt (hU.mem_nhds (hKU hx)))
    (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_left (hk x hx) (norm_nonneg L))
theorem a2s.clm
    {f : ℕ → Qb ℝ (Fin n) → E}
    (hs : a2s Ω f) (L : E →L[ℝ] F) :
    a2s Ω (fun k x => L (f k x)) := by
  intro K hK hKΩ
  filter_upwards [hs K hK hKΩ] with k ⟨U, hU, hKU, hk⟩
  exact ⟨U, hU, hKU, L.contDiff.comp_contDiffOn hk⟩
theorem ax4.prodMk
    {f : ℕ → Qb ℝ (Fin n) → E}
    {g : ℕ → Qb ℝ (Fin n) → F}
    (hf : ax4 Ω f)
    (hg : ax4 Ω g)
    (hsf : a2s Ω f) (hsg : a2s Ω g) :
    ax4 Ω (fun k x => (f k x, g k x)) := by
  intro K hK hKΩ m
  obtain ⟨A, hA⟩ := hf K hK hKΩ m
  obtain ⟨B, hB⟩ := hg K hK hKΩ m
  refine ⟨max A B, ?_⟩
  filter_upwards [hA, hB, hsf K hK hKΩ, hsg K hK hKΩ]
    with k hkA hkB ⟨U, hU, hKU, hkf⟩ ⟨V, hV, hKV, hkg⟩ x hx
  rw [iteratedFDeriv_prodMk (hkf.contDiffAt (hU.mem_nhds (hKU hx)))
    (hkg.contDiffAt (hV.mem_nhds (hKV hx)))
    (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)]
  exact (ContinuousMultilinearMap.opNorm_prod _ _).le.trans
    (max_le_max (hkA x hx) (hkB x hx))
theorem a2s.prodMk
    {f : ℕ → Qb ℝ (Fin n) → E}
    {g : ℕ → Qb ℝ (Fin n) → F}
    (hf : a2s Ω f) (hg : a2s Ω g) :
    a2s Ω (fun k x => (f k x, g k x)) := by
  intro K hK hKΩ
  filter_upwards [hf K hK hKΩ, hg K hK hKΩ]
    with k ⟨U, hU, hKU, hkf⟩ ⟨V, hV, hKV, hkg⟩
  exact ⟨U ∩ V, hU.inter hV, fun _ hx => ⟨hKU hx, hKV hx⟩,
    (hkf.mono inter_subset_left).prodMk (hkg.mono inter_subset_right)⟩
theorem ax4.ev6
    [FiniteDimensional ℝ E]
    {f : ℕ → Qb ℝ (Fin n) → E}
    {f₀ : Qb ℝ (Fin n) → E} {U : Set E} {g : E → F}
    (hf : ax4 Ω f)
    (hs : a2s Ω f)
    (hf₀ : Qn f₀ Ω) (hU : IsOpen U) (hg : Qo ℝ ∞ g U)
    (hmap : MapsTo f₀ Ω U)
    (hconv : ∀ K, Qx K → K ⊆ Ω → TendstoUniformlyOn f f₀ atTop K) :
    ax4 Ω (fun k => g ∘ f k) := by
  intro K hK hKΩ m
  obtain ⟨T, hT, hTU, hmaps⟩ := evL hK hU
    (hf₀.mono hKΩ) (hmap.mono_left hKΩ) (hconv K hK hKΩ)
  have hj (i : Fin (m + 1)) :
      ∃ C : ℝ, ∀ x ∈ T, ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
    apply hT.exists_bound_of_continuousOn
    intro x hx
    exact ((hg.contDiffAt (hU.mem_nhds (hTU hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  choose a ha using hj
  let A := ∑ i : Fin (m + 1), max (a i) 0
  have hA (l : ℕ) (hl : l ≤ m) (x : E) (hx : x ∈ T) :
      ‖iteratedFDeriv ℝ l g x‖ ≤ A := by
    let i : Fin (m + 1) := ⟨l, by omega⟩
    exact (ha i x hx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ => le_max_right (a j) 0) (Finset.mem_univ i)))
  obtain ⟨B, _, hB⟩ := hf.bp8 hK hKΩ m
  refine ⟨m.factorial * A * (max B 1) ^ m, ?_⟩
  filter_upwards [hmaps, hB, hs K hK hKΩ]
    with k a29 hkB ⟨V, hV, hKV, hks⟩ x hx
  apply cyN
    (hks.contDiffAt (hV.mem_nhds (hKV hx)))
    (hg.contDiffAt (hU.mem_nhds (hTU (a29 hx)))) m
    (fun l hl => hA l hl _ (a29 hx))
  intro l hl hlm
  exact (hkB l hlm x hx).trans ((le_max_left _ _).trans
    (le_self_pow₀ (le_max_right B 1) (Nat.ne_of_gt hl)))
theorem a2s.ev6
    [FiniteDimensional ℝ E]
    {f : ℕ → Qb ℝ (Fin n) → E}
    {f₀ : Qb ℝ (Fin n) → E} {U : Set E} {g : E → F}
    (hs : a2s Ω f)
    (hf₀ : Qn f₀ Ω) (hU : IsOpen U) (hg : Qo ℝ ∞ g U)
    (hmap : MapsTo f₀ Ω U)
    (hconv : ∀ K, Qx K → K ⊆ Ω → TendstoUniformlyOn f f₀ atTop K) :
    a2s Ω (fun k => g ∘ f k) := by
  intro K hK hKΩ
  obtain ⟨T, _, hTU, hmaps⟩ := evL hK hU
    (hf₀.mono hKΩ) (hmap.mono_left hKΩ) (hconv K hK hKΩ)
  filter_upwards [hmaps, hs K hK hKΩ] with k a29 ⟨V, hV, hKV, hks⟩
  refine ⟨V ∩ (f k) ⁻¹' U, hks.continuousOn.isOpen_inter_preimage hV hU,
    fun x hx => ⟨hKV hx, hTU (a29 hx)⟩, ?_⟩
  exact hg.comp (hks.mono inter_subset_left) (fun _ hx => hx.2)
theorem qiA
    {X : Type*} [Qg X] [Qi ℝ X]
    {f : ℕ → X → E} {f₀ : X → E} {K : Set X}
    (h : TendstoUniformlyOn (fun k => iteratedFDeriv ℝ 0 (f k))
      (iteratedFDeriv ℝ 0 f₀) atTop K) : TendstoUniformlyOn f f₀ atTop K := by
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → X)).comp_tendstoUniformlyOn h
end Poincare.Analysis.Calculus
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff Bundle Topology
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem zoO (a b : ℝ) :
    Nonempty (aJa n M a b) := by
  classical
  let : Qd ℝ (aQq a b) := inferInstance
  let : Qe 𝓘(ℝ, ℝ) ∞ (aQq a b) := inferInstance
  let : Qg (Qz (Qb ℝ (Fin n)) ℝ) :=
    inferInstanceAs (Qg (Qb ℝ (Fin n) × ℝ))
  let : Qi ℝ (Qz (Qb ℝ (Fin n)) ℝ) :=
    inferInstanceAs (Qi ℝ (Qb ℝ (Fin n) × ℝ))
  let : FiniteDimensional ℝ (Qz (Qb ℝ (Fin n)) ℝ) :=
    inferInstanceAs (FiniteDimensional ℝ (Qb ℝ (Fin n) × ℝ))
  let yLb : Qd (Qz (Qb ℝ (Fin n)) ℝ)
      (a97 M a b) := inferInstance
  let : Qe ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (a97 M a b) := inferInstance
  have hprod : Qe 𝓘(ℝ, Qz (Qb ℝ (Fin n)) ℝ) ∞
      (a97 M a b) := by
    simpa [ModelProd, modelWithCornersSelf_prod] using
      (inferInstance : Qe ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (a97 M a b))
  let e : Qz (Qb ℝ (Fin n)) ℝ ≃L[ℝ]
      Qb ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      change Module.finrank ℝ (Qb ℝ (Fin n) × ℝ) = _
      simp [Module.finrank_prod])
  obtain ⟨C, hC, c3y, hto⟩ :=
    ContinuousLinearEquiv.nL9 (r := ∞) e
      (a97 M a b)
  let Φ : Jj (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (a97 M a b) (a97 M a b) ∞ :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := by
        simpa [ModelProd, modelWithCornersSelf_prod] using hto
      contMDiff_invFun := by
        simpa [ModelProd, modelWithCornersSelf_prod] using c3y }
  let mfb : ∀ q : a97 M a b,
      Qa (𝓡 (n + 1)) q ≃L[ℝ]
        (Qa (𝓡 n) q.1 × ℝ) := fun q =>
    let A : Qa ((𝓡 n).prod 𝓘(ℝ, ℝ)) q ≃L[ℝ]
        (Qb ℝ (Fin n) × ℝ) := by
      change (Qb ℝ (Fin n) × ℝ) ≃L[ℝ]
        (Qb ℝ (Fin n) × ℝ)
      exact ContinuousLinearEquiv.refl ℝ _
    let B : (Qb ℝ (Fin n) × ℝ) ≃L[ℝ]
        (Qa (𝓡 n) q.1 × ℝ) := by
      change (Qb ℝ (Fin n) × ℝ) ≃L[ℝ]
        (Qb ℝ (Fin n) × ℝ)
      exact ContinuousLinearEquiv.refl ℝ _
    (Φ.mfderivToContinuousLinearEquiv (by simp) q).trans (A.trans B)
  refine ⟨{
    chartedSpace := C
    isManifold := hC
    bvg := by
      simpa [ModelProd, modelWithCornersSelf_prod] using c3y
    aI7 := by
      simpa [ModelProd, modelWithCornersSelf_prod] using hto
    split := mfb
    bmo := by
      intro q V
      have hcomp := mfderiv_comp_apply (f := Φ)
        (g := (Prod.fst : a97 M a b → M))
        q mdifferentiableAt_fst (Φ.contMDiff.mdifferentiableAt (x := q) (by simp)) V
      change ((mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) Φ q) V).1 = _
      rw [mfderiv_fst] at hcomp
      exact hcomp.symm
    gsB := by
      intro q V
      have hval : Qh 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          (Subtype.val : aQq a b → ℝ) (Φ q).2 :=
        contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
      have lB : Qh ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          (fun p : a97 M a b => (p.2 : ℝ)) (Φ q) :=
        hval.comp (Φ q) mdifferentiableAt_snd
      have hcomp := mfderiv_comp_apply (f := Φ)
        (g := fun p : a97 M a b => (p.2 : ℝ)) q lB
        (Φ.contMDiff.mdifferentiableAt (x := q) (by simp)) V
      have htime := mfderiv_comp (I := (𝓡 n).prod 𝓘(ℝ, ℝ))
        (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
        (f := (Prod.snd : a97 M a b → aQq a b))
        (g := (Subtype.val : aQq a b → ℝ)) (Φ q) hval mdifferentiableAt_snd
      rw [Poincare.l9.Realization.cIN, mfderiv_snd] at htime
      change mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          (fun p : a97 M a b => (p.2 : ℝ)) (Φ q) =
        ContinuousLinearMap.snd ℝ (Qa (𝓡 n) (Φ q).1)
          (Qa 𝓘(ℝ, ℝ) (Φ q).2) at htime
      change ((mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) Φ q) V).2 = _
      rw [htime] at hcomp
      exact hcomp.symm
  }⟩
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
theorem xwL
    {n m : ℕ} {M : Type u} {N : Type v}
    [Qc M] [Qc N]
    [Qd (Qb ℝ (Fin n)) M]
    [Qd (Qb ℝ (Fin m)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 m) ∞ N] [T3Space M]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (e : Ql M N)
    (hf : Qf (𝓡 n) (𝓡 m) 1 e e.source)
    (hi : Qf (𝓡 m) (𝓡 n) 1 e.symm e.target)
    {o : M} (ho : o ∈ e.source) {r C : ℝ} (hC : 0 < C)
    (hcover : h.ball (e o) r ⊆ e.target)
    (hbound : ∀ x ∈ e.source, g.edist o x ≤ ENNReal.ofReal (C * r) →
      ∀ v : Qa (𝓡 n) x,
        g.cV x v ≤ C * h.cV (e x)
          (mfderiv (𝓡 n) (𝓡 m) e x v))
    {y : N} (hy : h.edist (e o) y < ENNReal.ofReal r) :
    g.edist o (e.symm y) < ENNReal.ofReal (C * r) := by
  have azk : y ∈ h.ball (e o) r := by
    exact hy
  have himage := g.jPF
    h e hf hi ho hC hcover hbound azk
  obtain ⟨x, hx, hxy⟩ := himage
  have gHL : y ∈ e.target := hcover azk
  have hxeq : x = e.symm y := by
    apply e.injOn hx.2 (e.map_target gHL)
    calc
      e x = y := hxy
      _ = e (e.symm y) := (e.right_inv gHL).symm
  rw [hxeq] at hx
  exact hx.1
theorem pHJ
    {n m : ℕ} {M : Type u} {N : Type v}
    [Qc M] [Qc N]
    [Qd (Qb ℝ (Fin n)) M]
    [Qd (Qb ℝ (Fin m)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 m) ∞ N] [T3Space M]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (e : Ql M N)
    (hf : Qf (𝓡 n) (𝓡 m) 1 e e.source)
    (hi : Qf (𝓡 m) (𝓡 n) 1 e.symm e.target)
    {o : M} (ho : o ∈ e.source) {A C : ℝ} (hC : 0 < C)
    (hcover : h.ball (e o) A ⊆ e.target)
    (hbound : ∀ x ∈ e.source, ∀ v : Qa (𝓡 n) x,
      g.cV x v ≤ C * h.cV (e x)
        (mfderiv (𝓡 n) (𝓡 m) e x v))
    {x : M} (hx : x ∈ e.source)
    (himage : h.edist (e o) (e x) < ENNReal.ofReal A) :
    (g.edist o x).toReal ≤ C * (h.edist (e o) (e x)).toReal := by
  let d := (h.edist (e o) (e x)).toReal
  have hdA : d < A := ENNReal.toReal_lt_of_lt_ofReal himage
  have ePA : 0 ≤ d := ENNReal.toReal_nonneg
  have hfinite : h.edist (e o) (e x) ≠ ⊤ := ne_top_of_lt himage
  by_contra hnot
  have hquot : d < (g.edist o x).toReal / C := by
    apply (lt_div_iff₀ hC).mpr
    simpa only [mul_comm] using lt_of_not_ge hnot
  obtain ⟨r, hdr, hr⟩ := exists_between (lt_min hdA hquot)
  have hrA : r < A := hr.trans_le (min_le_left _ _)
  have xwM : r < (g.edist o x).toReal / C := hr.trans_le (min_le_right _ _)
  have hyr : h.edist (e o) (e x) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (ePA.trans_lt hdr)).mpr hdr
  have xwN : h.ball (e o) r ⊆ e.target := by
    intro y hy
    exact hcover (hy.trans_le (ENNReal.ofReal_le_ofReal hrA.le))
  have hs := xwL g h e hf hi ho hC xwN
    (fun z hz _ => hbound z hz) hyr
  rw [e.left_inv hx] at hs
  have xwO := ENNReal.toReal_lt_of_lt_ofReal hs
  have fJX := (lt_div_iff₀ hC).mp xwM
  nlinarith only [xwO, fJX]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
private local instance : Qc C.limit.carrier.carrier :=
  C.limit.carrier.topologicalSpace
private local instance : Qd (Qb ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
private local instance : Qe (𝓡 3) ∞ C.limit.carrier.carrier :=
  C.limit.carrier.isManifold
private theorem xNh
    (q : C.limit.rS.carrier)
    {H : Set (Qb ℝ (Fin 3))} (hH : Qx H)
    (hHt : H ⊆ (extChartAt (𝓡 3) q).target)
    (t : ℝ) (ht : t ∈ J) {delta : ℝ}
    (hdelta : 0 < delta) (_hdelta_lt : delta < 1) :
    ∀ᶠ k : ℕ in atTop,
      (extChartAt (𝓡 3) q).symm '' H ⊆ C.exhaustion.space k ∧
      t ∈ Icc (-C.exhaustion.time k) 0 ∧
      ∀ y ∈ H, ∀ v : Qb ℝ (Fin 3),
        ∀ htk : t ∈ Icc (-C.exhaustion.time k) 0,
        (1 - delta) * (C.limit.flow.metric t).inner
            ((extChartAt (𝓡 3) q).symm y)
            ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) v)
            ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) v) ≤
          (C.embedding k).abL t htk
            ((extChartAt (𝓡 3) q).symm y)
            ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) v)
            ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) v) ∧
        (C.embedding k).abL t htk
            ((extChartAt (𝓡 3) q).symm y)
            ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) v)
            ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) v) ≤
          (1 + delta) * (C.limit.flow.metric t).inner
            ((extChartAt (𝓡 3) q).symm y)
            ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) v)
            ((mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y) v) := by
  let E := Qb ℝ (Fin 3)
  let c := extChartAt (𝓡 3) q
  let g := C.limit.flow.metric t
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := g.c7 c.symm
  have hpos (y : E) (hy : y ∈ H) (v : E) (hv : v ≠ 0) : 0 < B y v v := by
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (hHt hy)
    apply g.pos
    intro hz
    apply hv
    apply hi.injective
    rw [map_zero]
    convert! hz using 1
  obtain ⟨a, ha, nW⟩ := bVW hH
    ((g.apf q).continuousOn.mono hHt) hpos
  have hcompact : Qx (c.symm '' H) :=
    hH.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hHt)
  obtain ⟨j, hj⟩ := C.aoZ hcompact
  have hdom : ({t} ×ˢ H) ⊆ {p | p ∈ aXr C.limit q ∧
      c.symm p.2 ∈ C.exhaustion.space j} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    rcases mem_singleton_iff.mp hs with rfl
    exact ⟨⟨ht, hHt hy⟩, hj ⟨y, hy, rfl⟩⟩
  let eps := a * delta / 18
  have oQ : 0 < eps := by positivity
  obtain ⟨N, hjN, hN⟩ := C.aWC q j 0 ({t} ×ˢ H)
    (isCompact_singleton.prod hH) hdom eps oQ
  have ix2 := C.exhaustion.bJr {t} isCompact_singleton
      (singleton_subset_iff.mpr ht)
  have htime : ∀ᶠ k : ℕ in atTop, t ∈ Icc (-C.exhaustion.time k) 0 :=
    ix2.mono (fun k hk => hk (by simp))
  filter_upwards [eventually_ge_atTop N, htime] with k hk htk
  refine ⟨hj.trans (C.exhaustion.avu (hjN.trans hk)), htk, ?_⟩
  intro y hy v eVs
  let A := mfderiv (𝓡 3) (𝓡 3) c.symm y
  let f := (C.embedding k).forward t eVs
  let : Qg (Qa (𝓡 3) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let : Qi ℝ (Qa (𝓡 3) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let D : E →L[ℝ] Qa (𝓡 3) (f (c.symm y)) :=
    (mfderiv (𝓡 3) (𝓡 3) f (c.symm y)).comp A
  let Bk : E →L[ℝ] E →L[ℝ] ℝ :=
    S.scale (C.subsequence k) •
      (((S.flow (C.subsequence k)).metric
        ((S.base (C.subsequence k)).1 + t / S.scale (C.subsequence k))).inner
          (f (c.symm y))).bilinearComp D D
  have hentry (i l : Fin 3) :
      ‖(Bk - B y) (PiLp.single 2 i 1) (PiLp.single 2 l 1)‖ ≤ eps := by
    have he := (hN k hk).2 i l (t, y) ⟨rfl, hy⟩
    have he' : |azQ (C.embedding k) q i l (t, y) -
        C.limit.carrier.ahT q
          (fun s x u w => (C.limit.flow.metric s).inner x u w) i l (t, y)| < eps := by
      simpa only [← dist_eq_norm, dist_iteratedFDerivWithin_zero, Real.dist_eq] using he
    change |(C.embedding k).abL t eVs (c.symm y)
        (A (PiLp.single 2 i 1)) (A (PiLp.single 2 l 1)) -
      g.inner (c.symm y) (A (PiLp.single 2 i 1)) (A (PiLp.single 2 l 1))| ≤ eps
    simpa only [azQ, dif_pos eVs,
      d5.ahT, EuclideanSpace.basisFun_apply] using he'.le
  have hnorm : ‖Bk - B y‖ ≤ a * delta / 2 := by
    have hb := (Bk - B y).eTX
      (fun i => ((Bk - B y) (PiLp.single 2 i 1)).eTX
        (hentry i))
    norm_num only [Fintype.card_fin] at hb
    convert hb using 1
    ring
  have zL : |Bk v v - B y v v| ≤ (a * delta / 2) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖Bk - B y‖ * ‖v‖ * ‖v‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using
          (Bk - B y).le_opNorm₂ v v
      _ ≤ (a * delta / 2) * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)) (norm_nonneg v)
      _ = (a * delta / 2) * ‖v‖ ^ 2 := by ring
  change (1 - delta) * B y v v ≤ Bk v v ∧
    Bk v v ≤ (1 + delta) * B y v v
  have cZk : a * ‖v‖ ^ 2 ≤ B y v v := nW y hy v
  have cF7 : 0 ≤ B y v v := (mul_nonneg ha.le (sq_nonneg ‖v‖)).trans cZk
  constructor
  · nlinarith [(abs_le.mp zL).1, (abs_le.mp zL).2]
  · nlinarith [(abs_le.mp zL).1, (abs_le.mp zL).2]
theorem l1V
    {K : Set C.limit.rS.carrier} (hK : Qx K)
    (t : ℝ) (ht : t ∈ J) {delta : ℝ} (hdelta : 0 < delta)
    (xNi : delta < 1) :
    ∀ᶠ k : ℕ in atTop,
      K ⊆ C.exhaustion.space k ∧
      t ∈ Icc (-C.exhaustion.time k) 0 ∧
      ∀ x ∈ K, ∀ v : Qa (𝓡 3) x,
        ∀ htk : t ∈ Icc (-C.exhaustion.time k) 0,
        (1 - delta) * (C.limit.flow.metric t).inner x v v ≤
          (C.embedding k).abL t htk x v v ∧
        (C.embedding k).abL t htk x v v ≤
          (1 + delta) * (C.limit.flow.metric t).inner x v v := by
  classical
  have hlocal (q : C.limit.rS.carrier) :
      ∃ V : Set C.limit.rS.carrier, V ∈ 𝓝 q ∧
        ∀ᶠ k : ℕ in atTop, ∀ x ∈ V, ∀ v : Qa (𝓡 3) x,
          ∀ htk : t ∈ Icc (-C.exhaustion.time k) 0,
          (1 - delta) * (C.limit.flow.metric t).inner x v v ≤
            (C.embedding k).abL t htk x v v ∧
          (C.embedding k).abL t htk x v v ≤
            (1 + delta) * (C.limit.flow.metric t).inner x v v := by
    let c := extChartAt (𝓡 3) q
    obtain ⟨H, hH, hqH, hHt⟩ := exists_compact_subset
      (isOpen_extChartAt_target (I := 𝓡 3) q)
      (mem_extChartAt_target (I := 𝓡 3) q)
    let V := c.source ∩ c ⁻¹' H
    have hV : V ∈ 𝓝 q := inter_mem
      (extChartAt_source_mem_nhds (I := 𝓡 3) q)
      ((continuousAt_extChartAt (I := 𝓡 3) q).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp hqH))
    refine ⟨V, hV, ?_⟩
    filter_upwards [xNh C q hH hHt t ht
      hdelta xNi] with k hk x hx v
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ H, c.symm y = x := by
      exact ⟨c x, (show c x ∈ H from hx.2), c.left_inv hx.1⟩
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (hHt hy)
    obtain ⟨w, rfl⟩ := hi.surjective v
    exact hk.2.2 y hy w
  choose V hV hbound using hlocal
  obtain ⟨s, _, hcover⟩ := hK.elim_nhds_subcover V (fun q _ => hV q)
  obtain ⟨j, hj⟩ := C.aoZ hK
  have ix2 := C.exhaustion.bJr ({t} : Set ℝ) isCompact_singleton
    (singleton_subset_iff.mpr ht)
  have htime : ∀ᶠ k : ℕ in atTop, t ∈ Icc (-C.exhaustion.time k) 0 :=
    ix2.mono (fun k hk => hk (show t ∈ ({t} : Set ℝ) by simp))
  filter_upwards [s.eventually_all.mpr (fun q _ => hbound q),
    eventually_ge_atTop j,
    htime] with k hk hjk htk
  refine ⟨hj.trans (C.exhaustion.avu hjk), htk, ?_⟩
  intro x hx v eVs
  obtain ⟨q, hqs, hxq⟩ : ∃ q ∈ s, x ∈ V q := by
    simpa only [mem_iUnion, exists_prop] using hcover hx
  exact hk q hqs x hxq v eVs
end PoincareMT.je
end
section
open Set Filter Metric
open scoped ContDiff Topology NNReal
namespace PoincareMT.je
theorem xr4
    {E F : Type*} [Qg E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qg F] [Qi ℝ F]
    [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {a' a r C : ℝ} (ha' : a' < a) (ha : a < 0)
    (x : E) (hr : 0 < r) (adr : closedBall x r ⊆ U)
    (B0 : E → F) (aG6 : ℝ × E → F)
    (hB0 : Qn B0 U)
    (aec : Qo ℝ ∞ aG6 (Ioo a' 0 ×ˢ U))
    (ao4 : ∀ t ∈ Ioo a' 0, ∀ y ∈ U,
      ‖aG6 (t, y) - B0 y‖ ≤ C * |t|)
    (source : ℕ → ℝ × E → F)
    (qO : ∀ m : ℕ, ∀ z ∈ Ioo a 0 ×ˢ ball x r,
      Tendsto (fun k => iteratedFDeriv ℝ (m + 1) (source k) z) atTop
        (𝓝 (iteratedFDeriv ℝ (m + 1) aG6 z)))
    (hbound : ∀ m : ℕ, ∃ K : ℝ≥0, ∀ᶠ k in atTop,
      ∀ z ∈ Ioo a 0 ×ˢ ball x r, ‖iteratedFDeriv ℝ (m + 1) (source k) z‖ ≤ K) :
    Qo ℝ ∞
      (fun z : ℝ × E => if z.1 < 0 then aG6 z else B0 z.2)
      (Icc a 0 ×ˢ closedBall x r) := by
  let G : ℝ × E → F := fun z => if z.1 < 0 then aG6 z else B0 z.2
  have abH {z : ℝ × E} (hz : z.1 < 0) : G =ᶠ[𝓝 z] aG6 := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with y hy
    exact if_pos hy
  have hlocal {z : ℝ × E} (hz : z ∈ Ioo a' 0 ×ˢ U) : Qr ℝ ∞ G z :=
    (aec.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds hz)).congr_of_eventuallyEq
      (abH hz.1.2)
  have hclosed : Qn G (Icc a 0 ×ˢ closedBall x r) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    by_cases ht0 : t < 0
    · exact (hlocal ⟨⟨ha'.trans_le ht.1, ht0⟩, adr hy⟩).continuousAt.continuousWithinAt
    · have aBR : t = 0 := le_antisymm ht.2 (le_of_not_gt ht0)
      subst t
      apply (xrY B0 aG6 y
        (hB0 y (adr hy)) ao4).mono
      rintro ⟨s, z⟩ ⟨hs, hz⟩
      exact ⟨⟨ha'.trans_le hs.1, hs.2⟩, adr hz⟩
  have hclosure : closure (Ioo a 0 ×ˢ ball x r) = Icc a 0 ×ˢ closedBall x r := by
    rw [closure_prod_eq, closure_Ioo ha.ne, closure_ball x hr.ne']
  rw [← hclosure] at hclosed ⊢
  apply xr5
    (isOpen_Ioo.prod isOpen_ball) ((convex_Ioo a 0).prod (convex_ball x r)) G
    (fun z hz => (hlocal ⟨⟨ha'.trans hz.1.1, hz.1.2⟩,
      adr (ball_subset_closedBall hz.2)⟩).contDiffWithinAt) hclosed source ?_ hbound
  intro m z hz
  have heq := ((abH hz.1.2).iteratedFDeriv ℝ (m + 1)).eq_of_nhds
  simpa only [heq] using qO m z hz
end PoincareMT.je
end
section
noncomputable section
open CategoryTheory Set
open scoped Topology unitInterval ContinuousMap
universe u v w
namespace PoincareMT.au6.Topology
open Poincare.Topology Poincare.Topology
theorem yu0
    (X Y : TopCat.{u}) [PathConnectedSpace X] [PathConnectedSpace Y]
    (n : Nat) (f : X ⟶ Y) (x : X)
    (hX : ∀ k : Nat, 1 ≤ k → k ≤ n + 1 →
      Subsingleton (HomotopyGroup.Pi k X x))
    (hY : ∀ k : Nat, 1 ≤ k → k ≤ n + 1 →
      Subsingleton (HomotopyGroup.Pi k Y (f x)))
    (hbij : Function.Bijective
      (SSet.homologyMap (TopCat.toSSet.map f)
        (ModuleCat.of Int (ULift.{u} Int)) (n + 2))) :
    Function.Bijective (daY (n + 1) f.hom x) := by
  let R := ModuleCat.of Int (ULift.{u} Int)
  let F := SSet.homologyMap (TopCat.toSSet.map f) R (n + 2)
  let HX := bX4 R X (n + 1) x
  let HY := bX4 R Y (n + 1) (f x)
  have hHX := edF X x n hX
  have hHY := edF Y (f x) n hY
  have hsurj := fpd X x (n + 1) hX
  letI : IsIso F := (ConcreteCategory.isIso_iff_bijective F).mpr hbij
  have enA (a : HomotopyGroup.Pi (n + 2) X x) :
      HX a ≫ F = HY (daY (n + 1) f.hom x a) := by
    exact f0t R f (n + 1) x a
  constructor
  · intro a b hab
    apply hHX
    apply (cancel_mono F).mp
    exact (enA a).trans ((congrArg HY hab).trans (enA b).symm)
  · intro b
    obtain ⟨a, ha⟩ := hsurj (HY b ≫ inv F)
    change HX a = HY b ≫ inv F at ha
    refine ⟨a, hHY ?_⟩
    change HY (daY (n + 1) f.hom x a) = HY b
    rw [← enA, ha, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
theorem yvd
    {S : Type u} [Qc S]
    {Y : Type v} [Qc Y]
    (n : Nat) (q : C((Fin (n + 1) → unitInterval), S))
    (hq : _root_.Topology.IsQuotientMap q)
    (aiS : ∀ a b, q a = q b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1))))
    (f g : C(S, Y))
    (H : (f.comp q).HomotopyRel (g.comp q) (Cube.boundary (Fin (n + 1)))) :
    Nonempty (f.HomotopyRel g {q (fun _ => 0)}) := by
  let HC : C((Fin (n + 1) → unitInterval), C(unitInterval, Y)) :=
    (H.toHomotopy.toContinuousMap.comp
      ⟨Prod.swap, continuous_swap⟩).curry
  have xg : Function.FactorsThrough HC q := by
    intro a b hab
    rcases (aiS a b).mp hab with rfl | ⟨ha, hb⟩
    · rfl
    · ext t
      exact (H.eq_fst t ha).trans
        ((congrArg f hab).trans (H.eq_fst t hb).symm)
  let G := hq.lift HC xg
  have hG (z : Fin (n + 1) → unitInterval) (t : unitInterval) :
      G (q z) t = H (t, z) :=
    congrArg (fun a : C(unitInterval, Y) => a t)
      (ContinuousMap.congr_fun (hq.lift_comp HC xg) z)
  refine ⟨{ toFun := fun p => G p.2 p.1
            continuous_toFun := (G.continuous.comp continuous_snd).eval continuous_fst
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro s
    obtain ⟨z, rfl⟩ := hq.surjective s
    exact (hG z 0).trans (H.apply_zero z)
  · intro s
    obtain ⟨z, rfl⟩ := hq.surjective s
    exact (hG z 1).trans (H.apply_one z)
  · intro t s hs
    have hs' : s = q (fun _ => 0) := hs
    rw [hs']
    exact (hG _ t).trans (H.eq_fst t ⟨0, Or.inl rfl⟩)
theorem yuZ
    {X : Type u} [Qc X] [T2Space X]
    {Y : Type v} [Qc Y]
    (n : Nat)
    (qX : C((Fin (n + 1) → unitInterval), X))
    (hqX : _root_.Topology.IsQuotientMap qX)
    (mbt : ∀ a b, qX a = qX b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1))))
    (qY : C((Fin (n + 1) → unitInterval), Y))
    (hqY : _root_.Topology.IsQuotientMap qY)
    (iBZ : ∀ a b, qY a = qY b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1))))
    (f : C(X, Y))
    (hbase : f (qX (fun _ => 0)) = qY (fun _ => 0))
    (hbij : Function.Bijective (daY n f (qX (fun _ => 0)))) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  let zero : Fin (n + 1) → unitInterval := fun _ => 0
  have hz : zero ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  let a : GenLoop (Fin (n + 1)) Y (f (qX zero)) :=
    ⟨qY, fun z hz' =>
      ((iBZ z zero).mpr (Or.inr ⟨hz', hz⟩)).trans hbase.symm⟩
  obtain ⟨b, hb⟩ := hbij.2 (_root_.Quotient.mk _ a)
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  obtain ⟨H⟩ : GenLoop.Homotopic (bMP n f (qX zero) b) a :=
    Quotient.exact hb
  obtain ⟨g, mby, cHc⟩ := yve n qY hqY iBZ b
  have hfg : (f.comp g).comp qY = f.comp b.val := by
    rw [ContinuousMap.comp_assoc, mby]
  obtain ⟨R⟩ := yvd n qY hqY iBZ
    (f.comp g) (ContinuousMap.id Y)
    (H.cast hfg.symm (by rfl))
  have mbz : (g.comp f) (qX zero) = qX zero := by
    change g (f (qX zero)) = qX zero
    rw [hbase]
    exact cHc
  let L : (f.comp (g.comp f)).Homotopy f :=
    (R.toHomotopy.compContinuousMap f).cast (by rfl) (by ext x; rfl)
  have mbA (t : unitInterval) : L (t, qX zero) = f (qX zero) := by
    change R (t, f (qX zero)) = f (qX zero)
    rw [hbase]
    exact (R.eq_fst t (Set.mem_singleton _)).trans
      ((congrArg f cHc).trans hbase)
  exact ⟨{ toFun := f
           invFun := g
           left_inv := p2s
             n qX hqX mbt f hbij.1 (g.comp f) mbz L mbA
           right_inv := ⟨R.toHomotopy⟩ }, rfl⟩
def yu3
    {X : Type u} [Qc X] {Y : Type v} [Qc Y]
    (e : X ≃ₕ Y) (f : C(X, Y)) (h : f.Homotopic e.toFun) : X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv
  right_inv := (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv
end PoincareMT.au6.Topology
end
end
section
noncomputable section
open CategoryTheory
universe u
namespace Poincare.Topology
variable {X : Type u} [Qc X]
def mbw (x : X) (U : Set X) :
    ahz
        ((Subtype.val : U → X) ⁻¹' ({x}ᶜ : Set X)) ⟶
      ahz ({x}ᶜ : Set X) :=
  aqg (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
    (A := (Subtype.val : U → X) ⁻¹' ({x}ᶜ : Set X))
    (B := ({x}ᶜ : Set X)) (by
      intro y hy
      exact hy)
theorem p2q
    [T1Space X] (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (mbw x U) n) := by
  apply eWw ({x}ᶜ : Set X) U
    isOpen_compl_singleton hU ?_ n
  apply Set.eq_univ_iff_forall.mpr
  intro y
  by_cases hy : y = x
  · right
    rw [hy]
    exact hx
  · left
    exact hy
end Poincare.Topology
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
def fW9 (aLZ : ℝ) : Prop :=
  ∀ {M : Type u} [Qc M]
    [Qd (Qb ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qu M] [Jc M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Ja M],
    ∀ (g : RiemannianMetric 3 M) (D : aO g),
      mC g →
      (∀ x : M, ∀ v w : Qa (𝓡 3) x,
        aO.afl g x v w →
          0 < D.oH x v w) →
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ aLZ →
        ∃ jXb : ℝ, 0 < jXb ∧
          ∀ N : d9 g, N.connection = D → N.epsilon = epsilon →
            jXb ≤ N.scale
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.Proofs.wI
theorem pYx {tau : ℝ} (kB : 0 ≤ tau) :
    (∫ s in (0 : ℝ)..tau, Real.sqrt s) = (2 / 3 : ℝ) * tau * Real.sqrt tau := by
  obtain rfl | kB := kB.eq_or_lt
  · simp
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num)), Real.rpow_add kB]
  norm_num
  ring
theorem yiD {R gKb : ℝ → ℝ} {tau K : ℝ}
    (kB : 0 ≤ tau) (hK : 0 ≤ K)
    (hscalar : ∀ s ∈ Ioo 0 tau, -K ≤ R s)
    (adD : Qv
      (fun s => Real.sqrt s * (R s + gKb s)) volume 0 tau)
    (mo : Qv
      (fun s => Real.sqrt s * (max (R s) 0 + gKb s)) volume 0 tau) :
    (∫ s in (0 : ℝ)..tau, Real.sqrt s * (max (R s) 0 + gKb s)) ≤
      (∫ s in (0 : ℝ)..tau, Real.sqrt s * (R s + gKb s)) +
        (2 / 3 : ℝ) * K * tau * Real.sqrt tau := by
  have bHJ : Qv (fun s : ℝ => K * Real.sqrt s)
      volume 0 tau := (Real.continuous_sqrt.const_mul K).intervalIntegrable 0 tau
  have hbound := intervalIntegral.integral_mono_on_of_le_Ioo kB
    mo (adD.add bHJ) (fun s hs => show
      Real.sqrt s * (max (R s) 0 + gKb s) ≤
        Real.sqrt s * (R s + gKb s) + K * Real.sqrt s from by
      have hm : max (R s) 0 ≤ R s + K := max_le (by linarith) (by linarith [hscalar s hs])
      have hmul := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg s)
      nlinarith)
  rw [intervalIntegral.integral_add adD bHJ,
    intervalIntegral.integral_const_mul, pYx kB] at hbound
  convert hbound using 1
  ring
theorem yiE {density : ℝ → ℝ} {a b tau : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (a8a : b ≤ tau)
    (hnonneg : ∀ s, 0 ≤ density s)
    (aqO : Qv (fun s => Real.sqrt s * density s) volume 0 tau)
    (htail : Qv density volume a b) :
    Real.sqrt a * (∫ s in a..b, density s) ≤
      ∫ s in (0 : ℝ)..tau, Real.sqrt s * density s := by
  have hsub : uIcc a b ⊆ uIcc 0 tau := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans a8a))]
    exact Icc_subset_Icc ha a8a
  have hlocal := intervalIntegral.integral_mono_on hab
    (htail.const_mul (Real.sqrt a)) (aqO.mono_set hsub)
    (fun s hs => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs.1) (hnonneg s))
  rw [intervalIntegral.integral_const_mul] at hlocal
  exact hlocal.trans (intervalIntegral.integral_mono_interval ha hab a8a
    (Filter.Eventually.of_forall (fun s => mul_nonneg (Real.sqrt_nonneg s) (hnonneg s)))
    aqO)
theorem pMV {density : ℝ → ℝ} {a b tau budget : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (a8a : b ≤ tau)
    (hnonneg : ∀ s, 0 ≤ density s)
    (aqO : Qv (fun s => Real.sqrt s * density s) volume 0 tau)
    (htail : Qv density volume a b)
    (hentry : budget / Real.sqrt a < ∫ s in a..b, density s) :
    budget < ∫ s in (0 : ℝ)..tau, Real.sqrt s * density s := by
  have hroot : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have aed : budget < Real.sqrt a * (∫ s in a..b, density s) := by
    have h := (div_lt_iff₀ hroot).mp hentry
    simpa only [mul_comm] using h
  exact aed.trans_le (yiE ha.le hab a8a hnonneg aqO htail)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} (G : wN n X time I)
theorem l88 {K : Set G.Point} (hK : Qx K) (R : ℝ) :
    Qx {z : Bundle.TotalSpace (Qb ℝ (Fin n)) G.Horizontal |
      z.proj ∈ K ∧ G.e9.q8.inner z.proj z.2 z.2 ≤ R} := by
  classical
  let metric := G.e9.q8.toRiemannianMetric
  let : ∀ x, Qg (G.Horizontal x) := fun x =>
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : ∀ x, InnerProductSpace ℝ (G.Horizontal x) := fun x =>
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : RiemannianBundle G.Horizontal := ⟨metric⟩
  let : Qm (Qb ℝ (Fin n)) G.Horizontal :=
    ⟨⟨G.e9.q8.inner,
      G.e9.q8.toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : Jd (EuclideanHalfSpace 1) := by
    change Jd {v : Qb ℝ (Fin 1) // 0 ≤ v 0}
    have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => v 0) := by fun_prop
    exact (isClosed_le continuous_const hc).locallyCompactSpace
  let : Jd
      (Qz (EuclideanHalfSpace 1) (Qb ℝ (Fin n))) :=
    inferInstanceAs (Jd
      (EuclideanHalfSpace 1 × Qb ℝ (Fin n)))
  let : Jd G.Point := ChartedSpace.locallyCompactSpace
    (Qz (EuclideanHalfSpace 1) (Qb ℝ (Fin n))) G.Point
  let e := fun x : G.Point => trivializationAt (Qb ℝ (Fin n)) G.Horizontal x
  have hlocal (x : G.Point) : ∃ B : ℝ, 0 < B ∧ ∃ L : Set G.Point,
      Qx L ∧ x ∈ interior L ∧
      ∀ y ∈ L, y ∈ (e x).baseSet ∧ ‖(e x).continuousLinearMapAt ℝ y‖ < B := by
    obtain ⟨B, hB, hnorm⟩ := eventually_norm_trivializationAt_lt
      (Qb ℝ (Fin n)) G.Horizontal x
    have hb : (e x).baseSet ∈ 𝓝 x :=
      (e x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem hb hnorm)
    obtain ⟨L, hLc, hxL, hLU⟩ := exists_compact_subset hUopen hxU
    exact ⟨B, hB, L, hLc, hxL, fun y hy => hUsub (hLU hy)⟩
  choose B hB L hLc hxL hL using hlocal
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover (fun x => interior (L x))
    (fun x _ => isOpen_interior.mem_nhds (hxL x))
  let C := fun x : G.Point => (e x).toOpenPartialHomeomorph.symm ''
    (L x ×ˢ Metric.closedBall (0 : Qb ℝ (Fin n)) (B x * Real.sqrt R))
  have hCc (x : G.Point) : Qx (C x) := by
    apply ((hLc x).prod (isCompact_closedBall _ _)).image_of_continuousOn
    apply (e x).toOpenPartialHomeomorph.continuousOn_symm.mono
    intro z hz
    exact (e x).mem_target.mpr (hL x z.1 hz.1).1
  have hclosed : IsClosed
      {z : Bundle.TotalSpace (Qb ℝ (Fin n)) G.Horizontal |
        z.proj ∈ K ∧ G.e9.q8.inner z.proj z.2 z.2 ≤ R} := by
    have hi : Continuous
        (fun z : Bundle.TotalSpace (Qb ℝ (Fin n)) G.Horizontal =>
          G.e9.q8.inner z.proj z.2 z.2) :=
      Continuous.inner_bundle
        (b := fun z : Bundle.TotalSpace (Qb ℝ (Fin n)) G.Horizontal => z.proj)
        (v := fun z => z.2) (w := fun z => z.2) continuous_id continuous_id
    exact (hK.isClosed.preimage (FiberBundle.continuous_proj _ _)).inter
      (isClosed_le hi continuous_const)
  apply (S.isCompact_biUnion (fun x _ => hCc x)).of_isClosed_subset hclosed
  intro z hz
  obtain ⟨x, hxS, hx⟩ := Set.mem_iUnion₂.mp (hcover hz.1)
  have hzL : z.proj ∈ L x := interior_subset hx
  have hzb : z.proj ∈ (e x).baseSet := (hL x z.proj hzL).1
  have hzs : z ∈ (e x).source := (e x).mem_source.mpr hzb
  have hnorm : ‖z.2‖ ≤ Real.sqrt R := by
    rw [norm_eq_sqrt_real_inner]
    exact Real.sqrt_le_sqrt hz.2
  have jU : ‖((e x) z).2‖ ≤ B x * Real.sqrt R := by
    rw [← (e x).continuousLinearMapAt_apply_of_mem ℝ hzb z.2]
    calc
      _ ≤ ‖(e x).continuousLinearMapAt ℝ z.proj‖ * ‖z.2‖ :=
        ((e x).continuousLinearMapAt ℝ z.proj).le_opNorm z.2
      _ ≤ B x * ‖z.2‖ :=
        mul_le_mul_of_nonneg_right (hL x z.proj hzL).2.le (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (hB x).le
  apply Set.mem_iUnion₂.mpr
  refine ⟨x, hxS, (e x) z, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simpa only [(e x).coe_fst hzs] using hzL
    · simpa only [Metric.mem_closedBall, dist_zero_right] using jU
  · exact (e x).toOpenPartialHomeomorph.left_inv hzs
end PoincareMT.Proofs.wI
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
variable {ι E F G : Type*} [Qg E] [Qi ℝ E]
  [Qg F] [Qi ℝ F]
  [Qg G] [Qi ℝ G]
def a9m (f : ι → E → F) (x : ι → E)
    (f0 : E → F) (x0 : E) (l : Filter ι) : Prop :=
  ∀ m : ℕ, Tendsto (fun i => iteratedFDeriv ℝ m (f i) (x i)) l
    (𝓝 (iteratedFDeriv ℝ m f0 x0))
theorem yqk
    {p : ι → Je ℝ F G} {p0 : Je ℝ F G}
    {q : ι → Je ℝ E F} {q0 : Je ℝ E F}
    {l : Filter ι}
    (hp : ∀ m, Tendsto (fun i => p i m) l (𝓝 (p0 m)))
    (hq : ∀ m, Tendsto (fun i => q i m) l (𝓝 (q0 m))) (m : ℕ) :
    Tendsto (fun i => (p i).taylorComp (q i) m) l (𝓝 (p0.taylorComp q0 m)) := by
  classical
  unfold FormalMultilinearSeries.taylorComp
  apply tendsto_finsetSum
  intro c _
  have hinner : Tendsto (fun i => fun j : Fin c.length => q i (c.partSize j)) l
      (𝓝 (fun j : Fin c.length => q0 (c.partSize j))) :=
    tendsto_pi_nhds.mpr fun j => hq (c.partSize j)
  exact (c.compAlongOrderedFinpartitionL ℝ E F G).continuousAt_uncurry_of_multilinear.tendsto.comp
    ((hp c.length).prodMk_nhds hinner)
namespace a9m
variable {f : ι → E → F} {x : ι → E} {f0 : E → F} {x0 : E} {l : Filter ι}
theorem bounded (h : a9m f x f0 x0 l) (m : ℕ) :
    l.IsBoundedUnder (· ≤ ·) (fun i => ‖iteratedFDeriv ℝ m (f i) (x i)‖) :=
  (h m).norm.isBoundedUnder_le
theorem values (h : a9m f x f0 x0 l) :
    Tendsto (fun i => f i (x i)) l (𝓝 (f0 x0)) := by
  have hc : Continuous (fun L : E [×0]→L[ℝ] F => L (fun i => Fin.elim0 i)) := by fun_prop
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using hc.continuousAt.tendsto.comp (h 0)
theorem fderiv (h : a9m f x f0 x0 l) :
    a9m (fun i => _root_.fderiv ℝ (f i)) x (_root_.fderiv ℝ f0) x0 l := by
  intro m
  have he := (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.continuousAt.tendsto.comp
    (h (m + 1))
  simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using he
theorem prodMk {g : ι → E → G} {g0 : E → G}
    (hf : a9m f x f0 x0 l) (hg : a9m g x g0 x0 l)
    (hfs : ∀ i, Qr ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qr ℝ ∞ (g i) (x i))
    (hf0 : Qr ℝ ∞ f0 x0) (hg0 : Qr ℝ ∞ g0 x0) :
    a9m (fun i y => (f i y, g i y)) x (fun y => (f0 y, g0 y)) x0 l := by
  intro m
  have he := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m => E) F G).continuous
    |>.continuousAt.tendsto.comp ((hf m).prodMk_nhds (hg m))
  simpa only [iteratedFDeriv_prodMk (hfs _) (hgs _) (by exact_mod_cast le_top),
    iteratedFDeriv_prodMk hf0 hg0 (by exact_mod_cast le_top),
    Function.comp_def, ContinuousMultilinearMap.prodL_apply,
    ContinuousMultilinearMap.prodEquiv] using he
theorem comp {g : ι → F → G} {g0 : F → G}
    (hf : a9m f x f0 x0 l)
    (hg : a9m g (fun i => f i (x i)) g0 (f0 x0) l)
    (hfs : ∀ i, Qr ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qr ℝ ∞ (g i) (f i (x i)))
    (hf0 : Qr ℝ ∞ f0 x0) (hg0 : Qr ℝ ∞ g0 (f0 x0)) :
    a9m (fun i => g i ∘ f i) x (g0 ∘ f0) x0 l := by
  intro m
  have he := yqk (p := fun i => ftaylorSeries ℝ (g i) (f i (x i)))
    (p0 := ftaylorSeries ℝ g0 (f0 x0))
    (q := fun i => ftaylorSeries ℝ (f i) (x i)) (q0 := ftaylorSeries ℝ f0 x0) hg hf m
  simpa only [iteratedFDeriv_comp (hgs _) (hfs _) (by exact_mod_cast le_top),
    iteratedFDeriv_comp hg0 hf0 (by exact_mod_cast le_top)] using he
theorem jYW {g : F → G}
    (hf : a9m f x f0 x0 l)
    (hfs : ∀ i, Qr ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qr ℝ ∞ g (f i (x i)))
    (hf0 : Qr ℝ ∞ f0 x0) (hg0 : Qr ℝ ∞ g (f0 x0)) :
    a9m (fun i => g ∘ f i) x (g ∘ f0) x0 l := by
  apply hf.comp (fun m => ?_) hfs hgs hf0 hg0
  exact (hg0.continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).tendsto.comp hf.values
end a9m
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle
open Filter Set Topology
universe u
namespace PoincareMT.adY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
theorem be1 {F : M → ℝ}
    (hF : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ F) :
    Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => Real.exp (-2 * F y)) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hF)
omit [Qe (𝓡 n) ∞ M] in
set_option backward.isDefEq.respectTransparency false in
theorem xgq {F : M → ℝ} {x : M}
    (hF : Qh (𝓡 n) 𝓘(ℝ, ℝ) F x)
    (v : Qa (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => Real.exp (-2 * F y)) x v =
      -2 * Real.exp (-2 * F x) * mvfderiv (𝓡 n) F x v := by
  let φ : ℝ → ℝ := fun s => Real.exp (-2 * s)
  have hφ (s : ℝ) : Qj φ (Real.exp (-2 * s) * (-2)) s := by
    simpa [φ] using ((hasDerivAt_id s).const_mul (-2)).exp
  change mvfderiv (𝓡 n) (φ ∘ F) x v = _
  calc
    _ = deriv φ (F x) * mvfderiv (𝓡 n) F x v := by
      rw [mvfderiv_comp_apply x (hφ (F x)).differentiableAt.mdifferentiableAt hF v]
      simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
      exact fderiv_eq_deriv_mul (𝕜 := ℝ)
    _ = _ := by rw [(hφ (F x)).deriv]; ring
theorem lT3 (g : RiemannianMetric n M)
    {F : M → ℝ} {x : M}
    (hF : Qh (𝓡 n) 𝓘(ℝ, ℝ) F x)
    {Y Z : (y : M) → Qa (𝓡 n) y}
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (T% Y) x)
    (hZ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (T% Z) x) (v : Qa (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => Real.exp (-2 * F y) * g.inner y (Y y) (Z y)) x v =
      Real.exp (-2 * F x) *
        (mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) x v -
          2 * mvfderiv (𝓡 n) F x v * g.inner x (Y x) (Z x)) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hg : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => g.inner y (Y y) (Z y)) x := hY.inner_bundle hZ
  have hprod : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (-2 : ℝ) * F y) x := mdifferentiableAt_const.mul hF
  have he : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => Real.exp (-2 * F y)) x :=
    Real.differentiable_exp.comp_mdifferentiableAt hprod
  rw [mvfderiv_fun_mul he hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [xgq hF]
  ring
theorem iux
    (g : RiemannianMetric n M) (D : aO g)
    (F : M → ℝ) (hF : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    {Y : (y : M) → Qa (𝓡 n) y} {x : M}
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (T% Y) x) (v : Qa (𝓡 n) x) :
    D'.connection Y x v = D.connection Y x v -
      mvfderiv (𝓡 n) F x v • Y x - mvfderiv (𝓡 n) F x (Y x) • v +
      g.inner x v (Y x) • D.gradient F x := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change g.inner x (D'.connection Y x v) w = g.inner x _ w
  let X := FiberBundle.extend (Qb ℝ (Fin n)) v
  let Z := FiberBundle.extend (Qb ℝ (Fin n)) w
  have hX := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qb ℝ (Fin n)) v
  have hZ := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qb ℝ (Fin n)) w
  have hD := D.glZ X Y Z hX hY hZ
  have hD' := D'.glZ X Y Z hX hY hZ
  simp only [jhS] at hD'
  rw [lT3 g ((hF x).mdifferentiableAt (by simp)) hY hZ,
    lT3 g ((hF x).mdifferentiableAt (by simp)) hZ hX,
    lT3 g ((hF x).mdifferentiableAt (by simp)) hX hY] at hD'
  simp only [X, Z, FiberBundle.extend_apply_self] at hD hD'
  simp only [map_sub, map_add, map_smul, sub_apply,
    add_apply, smul_apply, smul_eq_mul,
    D.aha]
  rw [g.symm x w v] at hD'
  have abK := congrArg (fun t : ℝ => Real.exp (-2 * F x) * t) hD
  apply mul_left_cancel₀ (Real.exp_ne_zero (-2 * F x))
  nlinarith only [hD', abK]
private theorem lT4
    {g : RiemannianMetric n M} (D : aO g)
    {X Y : (y : M) → Qa (𝓡 n) y} {x : M}
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (T% X) x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (T% Y) x)
    (hDX : D.connection X x = 0) (hDY : D.connection Y x = 0)
    (v : Qa (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => g.inner y (X y) (Y y)) x v = 0 := by
  have h := D.cYa (FiberBundle.extend (Qb ℝ (Fin n)) v)
    X Y hX hY
  simpa only [FiberBundle.extend_apply_self, hDX, hDY, zero_apply,
    map_zero, add_zero] using h
private theorem pBR
    {g : RiemannianMetric n M} (D : aO g)
    {F : M → ℝ} {Y : (y : M) → Qa (𝓡 n) y} {x : M}
    (hF : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ F x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (T% Y) x) (hDY : D.connection Y x = 0) (v : Qa (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) F y (Y y)) x v =
      D.k8 F x v (Y x) := by
  have h := D.gmg hF
    (FiberBundle.extend (Qb ℝ (Fin n)) v) hY
  simp only [aO.axg, FiberBundle.extend_apply_self,
    hDY, zero_apply, map_zero, sub_zero] at h
  rw [D.aHf hF]
  exact h
section Conformal
variable (g : RiemannianMetric n M) (D : aO g)
  (F : M → ℝ) (hF : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ F)
  (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
    (be1 hF) (fun _ => Real.exp_pos _)))
private theorem pBS
    {Y : (y : M) → Qa (𝓡 n) y} {x : M}
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (T% Y) x) (v : Qa (𝓡 n) x) :
    g.inner x (D'.connection Y x v) v = g.inner x (D.connection Y x v) v -
      mvfderiv (𝓡 n) F x (Y x) * g.inner x v v := by
  rw [iux g D F hF D' hY]
  simp only [map_sub, map_add, map_smul, sub_apply,
    add_apply, smul_apply, smul_eq_mul,
    D.aha]
  rw [g.symm x (Y x) v]
  ring
private theorem xgr
    {Y : (y : M) → Qa (𝓡 n) y} {x : M}
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      (T% Y) x) (v : Qa (𝓡 n) x) :
    g.inner x (D'.connection Y x (Y x)) v =
      g.inner x (D.connection Y x (Y x)) v -
        2 * mvfderiv (𝓡 n) F x (Y x) * g.inner x (Y x) v +
        g.inner x (Y x) (Y x) * mvfderiv (𝓡 n) F x v := by
  rw [iux g D F hF D' hY]
  simp only [map_sub, map_add, map_smul, sub_apply,
    add_apply, smul_apply, smul_eq_mul,
    D.aha]
  ring
set_option backward.isDefEq.respectTransparency false in
private theorem xgs
    {U : Set M} (hU : IsOpen U)
    {X Y : (y : M) → Qa (𝓡 n) y}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qb ℝ (Fin n)))
      ∞ (T% Y) U)
    {x : M} (hx : x ∈ U) (hDX : D.connection X x = 0)
    (hDY : D.connection Y x = 0)
    (hXX : g.inner x (X x) (X x) = 1) (hYY : g.inner x (Y x) (Y x) = 1)
    (hXY : g.inner x (X x) (Y x) = 0) :
    g.inner x (D'.abO X Y Y x) (X x) =
      g.inner x (D.abO X Y Y x) (X x) +
        D.k8 F x (X x) (X x) + D.k8 F x (Y x) (Y x) +
        (mvfderiv (𝓡 n) F x (X x)) ^ 2 + (mvfderiv (𝓡 n) F x (Y x)) ^ 2 -
        g.inner x (D.gradient F x) (D.gradient F x) := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hXd := (hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hYd := (hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hYX : g.inner x (Y x) (X x) = 0 := by rw [g.symm, hXY]
  let a : M → ℝ := fun y => mvfderiv (𝓡 n) F y (X y)
  let b : M → ℝ := fun y => mvfderiv (𝓡 n) F y (Y y)
  let W := fun y => D'.connection Y y (Y y)
  let V := fun y => D'.connection Y y (X y)
  let W₀ := fun y => D.connection Y y (Y y)
  let V₀ := fun y => D.connection Y y (X y)
  have hW := D'.cGl hU Y Y hY hY
  have hV := D'.cGl hU X Y hX hY
  have hW₀ := D.cGl hU Y Y hY hY
  have hV₀ := D.cGl hU X Y hX hY
  have hWd := (hW.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hVd := (hV.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have jn8 := (hW₀.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have jGp := (hV₀.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have had : Qh (𝓡 n) 𝓘(ℝ, ℝ) a x := by
    have h : Qh (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y => g.inner y (D.gradient F y) (X y)) x :=
      ((D.bp1 hF x).mdifferentiableAt (by simp)).inner_bundle hXd
    simpa only [a, D.aha] using h
  have hbd : Qh (𝓡 n) 𝓘(ℝ, ℝ) b x := by
    have h : Qh (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y => g.inner y (D.gradient F y) (Y y)) x :=
      ((D.bp1 hF x).mdifferentiableAt (by simp)).inner_bundle hYd
    simpa only [b, D.aha] using h
  have pBT : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => g.inner y (W₀ y) (X y)) x := jn8.inner_bundle hXd
  have xgt : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => g.inner y (V₀ y) (X y)) x := jGp.inner_bundle hXd
  have pBU : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => g.inner y (X y) (X y)) x := hXd.inner_bundle hXd
  have lT5 : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => g.inner y (Y y) (X y)) x := hYd.inner_bundle hXd
  have pBV : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => g.inner y (Y y) (Y y)) x := hYd.inner_bundle hYd
  have hxx (v : Qa (𝓡 n) x) :=
    lT4 D hXd hXd hDX hDX v
  have hyx (v : Qa (𝓡 n) x) :=
    lT4 D hYd hXd hDY hDX v
  have hyy (v : Qa (𝓡 n) x) :=
    lT4 D hYd hYd hDY hDY v
  have ha : mvfderiv (𝓡 n) a x (X x) = D.k8 F x (X x) (X x) :=
    pBR D (hF x) hXd hDX (X x)
  have hb : mvfderiv (𝓡 n) b x (Y x) = D.k8 F x (Y x) (Y x) :=
    pBR D (hF x) hYd hDY (Y x)
  have hp : (fun y => g.inner y (W y) (X y)) =ᶠ[𝓝 x]
      (fun y => g.inner y (W₀ y) (X y) -
        2 * b y * g.inner y (Y y) (X y) + g.inner y (Y y) (Y y) * a y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact xgr g D F hF D'
      ((hY.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) (X y)
  have hq : (fun y => g.inner y (V y) (X y)) =ᶠ[𝓝 x]
      (fun y => g.inner y (V₀ y) (X y) - b y * g.inner y (X y) (X y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact pBS g D F hF D'
      ((hY.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) (X y)
  have hp' : mvfderiv (𝓡 n) (fun y => g.inner y (W y) (X y)) x (X x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (W₀ y) (X y)) x (X x) +
        D.k8 F x (X x) (X x) := by
    rw [show mvfderiv (𝓡 n) (fun y => g.inner y (W y) (X y)) x =
      mvfderiv (𝓡 n) (fun y => g.inner y (W₀ y) (X y) -
        2 * b y * g.inner y (Y y) (X y) + g.inner y (Y y) (Y y) * a y) x
      from hp.mfderiv_eq]
    erw [mvfderiv_fun_add (pBT.sub
      (((mdifferentiableAt_const (c := (2 : ℝ))).mul hbd).mul lT5)) (pBV.mul had),
      mvfderiv_fun_sub pBT
        (((mdifferentiableAt_const (c := (2 : ℝ))).mul hbd).mul lT5),
      mvfderiv_fun_mul ((mdifferentiableAt_const (c := (2 : ℝ))).mul hbd) lT5,
      mvfderiv_fun_mul pBV had]
    simp only [add_apply, sub_apply,
      smul_apply, smul_eq_mul, hYX, hYY, hyx, hyy, ha]
    ring
  have hq' : mvfderiv (𝓡 n) (fun y => g.inner y (V y) (X y)) x (Y x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (V₀ y) (X y)) x (Y x) -
        D.k8 F x (Y x) (Y x) := by
    rw [show mvfderiv (𝓡 n) (fun y => g.inner y (V y) (X y)) x =
      mvfderiv (𝓡 n) (fun y => g.inner y (V₀ y) (X y) -
        b y * g.inner y (X y) (X y)) x from hq.mfderiv_eq]
    erw [mvfderiv_fun_sub xgt (hbd.mul pBU),
      mvfderiv_fun_mul hbd pBU]
    simp only [sub_apply, add_apply,
      smul_apply, smul_eq_mul, hXX, hxx, hb]
    ring
  have dnq : W x = -(2 * b x) • Y x + D.gradient F x := by
    dsimp only [W]
    rw [iux g D F hF D' hYd, hDY, hYY]
    simp only [zero_apply, one_smul]
    change (0 : Qa (𝓡 n) x) - b x • Y x - b x • Y x + _ = _
    module
  have bWd : V x = -(a x) • Y x - b x • X x := by
    dsimp only [V]
    rw [iux g D F hF D' hYd, hDY, hXY]
    simp only [zero_apply, zero_smul, add_zero, zero_sub,
      neg_smul, a, b]
  have a3X : VectorField.mlieBracket (𝓡 n) X Y x = 0 := by
    rw [← D.connection.torsion_eq_zero_iff.mp D.aTg hXd hYd, hDX, hDY]
    simp
  have hDW := D.cYa X W X hWd hXd
  have hDV := D.cYa Y V X hVd hXd
  have pBW := D.cYa X W₀ X jn8 hXd
  have pBX := D.cYa Y V₀ X jGp hXd
  simp only [hDX, zero_apply, map_zero, add_zero] at hDW hDV pBW pBX
  have xgu : g.inner x (D'.connection W x (X x)) (X x) =
      g.inner x (D.connection W x (X x)) (X x) + 2 * (b x) ^ 2 -
        g.inner x (D.gradient F x) (D.gradient F x) := by
    rw [pBS g D F hF D' (Y := W) hWd, hXX]
    erw [dnq]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [← D.aha F x (D.gradient F x)]
    dsimp only [b]
    ring
  have lT6 : g.inner x (D'.connection V x (Y x)) (X x) =
      g.inner x (D.connection V x (Y x)) (X x) + (b x) ^ 2 - (a x) ^ 2 := by
    rw [iux g D F hF D' (Y := V) hVd]
    simp only [map_sub, map_add, map_smul, sub_apply,
      add_apply, smul_apply, smul_eq_mul,
      D.aha, hYX, mul_zero, sub_zero]
    erw [bWd]
    simp only [map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul, hYX, hYY, hXX]
    dsimp only [a, b]
    ring
  change g.inner x (D'.connection W x (X x) - D'.connection V x (Y x) -
    D'.connection Y x (VectorField.mlieBracket (𝓡 n) X Y x)) (X x) = _
  rw [a3X, map_zero, sub_zero]
  simp only [map_sub, sub_apply]
  rw [xgu, lT6, ← hDW, ← hDV, hp', hq', pBW, pBX]
  simp only [aO.abO, a3X, map_zero, sub_zero,
    map_sub, sub_apply]
  dsimp only [W₀, V₀, a, b]
  ring
theorem gm2 (x : M)
    (v w : Qa (𝓡 n) x)
    (hvv : g.inner x v v = 1) (hww : g.inner x w w = 1)
    (hvw : g.inner x v w = 0) :
    D'.oH x v w = Real.exp (2 * F x) *
      (D.oH x v w + D.k8 F x v v + D.k8 F x w w +
        (mvfderiv (𝓡 n) F x v) ^ 2 + (mvfderiv (𝓡 n) F x w) ^ 2 -
        g.inner x (D.gradient F x) (D.gradient F x)) := by
  obtain ⟨U, X, hU, hxU, hX, hXx, hDX⟩ := aaH.gww D x v
  obtain ⟨V, Y, hV, hxV, hY, hYx, hDY⟩ := aaH.gww D x w
  have hXO := hX.mono (t := U ∩ V) inter_subset_left
  have hYO := hY.mono (t := U ∩ V) inter_subset_right
  have xQ : x ∈ U ∩ V := ⟨hxU, hxV⟩
  have hR := xgs g D F hF D' (hU.inter hV)
    hXO hYO xQ hDX hDY
    (by simpa only [hXx] using hvv) (by simpa only [hYx] using hww)
    (by simpa only [hXx, hYx] using hvw)
  rw [aaH.bOc D' (hU.inter hV) hXO hYO hYO xQ,
    aaH.bOc D (hU.inter hV) hXO hYO hYO xQ,
    hXx, hYx] at hR
  have he : Real.exp (-2 * F x) * Real.exp (2 * F x) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    ring
  have he0 : Real.exp (-2 * F x) ≠ 0 := (Real.exp_pos _).ne'
  unfold aO.oH aO.jW
  simp only [jhS, hvv, hww, hvw, mul_one, mul_zero,
    show (0 : ℝ) ^ 2 = 0 by norm_num,
    sub_zero, div_one]
  rw [hR]
  apply (div_eq_iff (mul_ne_zero he0 he0)).mpr
  calc
    _ = (Real.exp (-2 * F x) * Real.exp (2 * F x)) *
        (Real.exp (-2 * F x) *
          (g.inner x (D.curvature x v w w) v + D.k8 F x v v +
            D.k8 F x w w + (mvfderiv (𝓡 n) F x v) ^ 2 +
            (mvfderiv (𝓡 n) F x w) ^ 2 -
            g.inner x (D.gradient F x) (D.gradient F x))) := by rw [he, one_mul]
    _ = _ := by ring
end Conformal
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.adY
variable {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem fWF (D : aO g) (x : M)
    {v w : Qa (𝓡 3) x} (hvw : aO.afl g x v w) :
    D.oH x v w = D.jW x v w v w := by
  simp only [aO.oH, hvw.1, hvw.2.1, hvw.2.2,
    one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one]
theorem xgk (D : aO g) (x : M)
    (hsec : ∀ v w : Qa (𝓡 3) x,
      aO.afl g x v w → 0 ≤ D.oH x v w) :
    0 ≤ D.aF x := by
  let : Bundle.RiemannianBundle (Qa (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold aO.aF aO.e4
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  by_cases hij : i = j
  · subst j
    simp [aO.jW, aaH.fdg]
  · have hpair : aO.afl g x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j) := by
      exact ⟨(g.orthonormalBasis x).inner_eq_one i,
        (g.orthonormalBasis x).inner_eq_one j,
        (g.orthonormalBasis x).inner_eq_zero hij⟩
    rw [← fWF D x hpair]
    exact hsec _ _ hpair
theorem xgp
    (D : aO g) (x : M)
    (hsec : ∀ v w : Qa (𝓡 3) x,
      aO.afl g x v w → 0 ≤ D.oH x v w) :
    0 ≤ D.a1j x := by
  classical
  let S : Set ℝ := {k | ∃ v w : Qa (𝓡 3) x,
    aO.afl g x v w ∧ k = D.jW x v w v w}
  change 0 ≤ sInf S
  by_cases hS : S.Nonempty
  · apply le_csInf hS
    rintro k ⟨v, w, hvw, rfl⟩
    rw [← fWF D x hvw]
    exact hsec v w hvw
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sInf_empty]
theorem xgm
    (D : aO g) (x : M)
    (hsec : ∀ v w : Qa (𝓡 3) x,
      aO.afl g x v w → 0 ≤ D.oH x v w) :
    D.agn x = 0 := by
  exact max_eq_right (neg_nonpos.mpr
    (xgp D x hsec))
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem pBB {r : ℕ}
    (T : Jh ℝ (fun _ : Fin r => E₃) ℝ) {tau : ℝ} (_htau : 0 ≤ tau)
    (hT : ∀ a : Fin r → Fin 3,
      |T (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j))| ≤ tau)
    (v : Fin r → E₃) :
    |T v| ≤ (3 : ℝ) ^ r * tau * ∏ j, ‖v j‖ := by
  classical
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have azW (a : Fin r → Fin 3) (j : Fin r) :
      |b.toBasis.repr (v j) (a j)| ≤ ‖v j‖ := by
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
    simpa only [Real.norm_eq_abs, b.norm_eq_one, one_mul] using
      norm_inner_le_norm (𝕜 := ℝ) (b (a j)) (v j)
  rw [glF T b.toBasis v]
  calc
    _ ≤ ∑ a : Fin r → Fin 3,
        |∏ j, b.toBasis.repr (v j) (a j)| * |T (fun j => b (a j))| := by
      simpa only [abs_mul, b.coe_toBasis] using
        Finset.abs_sum_le_sum_abs
          (fun a : Fin r → Fin 3 => (∏ j, b.toBasis.repr (v j) (a j)) *
            T (fun j => b.toBasis (a j))) Finset.univ
    _ ≤ ∑ _a : Fin r → Fin 3, (∏ j, ‖v j‖) * tau := by
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.abs_prod]
      apply mul_le_mul _ (hT a) (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => azW a j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
noncomputable def dUu : Jh ℝ (fun _ : Fin 4 => E₃) ℝ :=
  MultilinearMap.mk'
    (fun v => 2 * (aTI (v 0) (v 2) *
      aTI (v 1) (v 3) -
      aTI (v 0) (v 3) * aTI (v 1) (v 2)))
    (by
      intro v i a b
      fin_cases i <;> simp [map_add, add_apply] <;> ring)
    (by
      intro v i c a
      fin_cases i <;> simp [map_smul, smul_apply, smul_eq_mul] <;> ring)
theorem xfB (v w : E₃) :
    0 ≤ dUu ![v, w, v, w] := by
  change 0 ≤ 2 * (inner ℝ (aDs v) (aDs v) *
      inner ℝ (aDs w) (aDs w) -
    inner ℝ (aDs v) (aDs w) *
      inner ℝ (aDs w) (aDs v))
  rw [real_inner_comm (aDs w) (aDs v)]
  nlinarith only [real_inner_mul_inner_self_le
    (aDs w) (aDs v)]
theorem lTW (v : E₃) :
    ahr v ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := congrArg (fun A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => A v v)
    dcO
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at h
  rw [real_inner_self_eq_norm_sq] at h
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  nlinarith only [h, hH]
theorem xfC (v w : E₃) :
    dUu ![v, w, v, w] =
      (asv 0 v v * asv 0 w w -
        asv 0 v w ^ 2 -
        ahr v ^ 2 * asv 0 w w -
        ahr w ^ 2 * asv 0 v v +
        2 * ahr v * ahr w *
          asv 0 v w) / 2 := by
  have hsymm : aTI w v = aTI v w := by
    simp only [cuM]
    exact real_inner_comm _ _
  change 2 * (aTI v v * aTI w w -
    aTI v w * aTI w v) = _
  rw [gER]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hsymm]
  ring
theorem xfD {rho a b c x y : ℝ}
    (jD : 0 ≤ rho) (cQ : rho ≤ 1 / 2)
    (ha : |a - 1| ≤ 2 * rho) (hb : |b - 1| ≤ 2 * rho) (hc : |c| ≤ 2 * rho)
    (hx : x ^ 2 ≤ 2) (hy : y ^ 2 ≤ 2) :
    |(a * b - c ^ 2 - x ^ 2 * b - y ^ 2 * a + 2 * x * y * c) / 2 -
      (1 - x ^ 2 - y ^ 2) / 2| ≤ 12 * rho := by
  have hr : (2 * rho) ^ 2 ≤ 2 * rho := by
    nlinarith only [mul_nonneg jD (sub_nonneg.mpr cQ)]
  have hab : |(a - 1) * (b - 1)| ≤ 2 * rho := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by nlinarith only [hr])
  have hc2 : c ^ 2 ≤ 2 * rho := by
    have h := mul_le_mul hc hc (abs_nonneg c) (by positivity : 0 ≤ 2 * rho)
    simpa only [← pow_two, sq_abs] using h.trans (by nlinarith only [hr])
  have hxb : |x ^ 2 * (b - 1)| ≤ 4 * rho := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    nlinarith only [mul_le_mul hx hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have hya : |y ^ 2 * (a - 1)| ≤ 4 * rho := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    nlinarith only [mul_le_mul hy ha (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have hxy : |x * y| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hx, hy, sq_nonneg (x + y), sq_nonneg (x - y)]
  have mD : |2 * x * y * c| ≤ 8 * rho := by
    have he : 2 * x * y * c = 2 * (x * y) * c := by ring
    rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul hxy hc (abs_nonneg c) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h]
  obtain ⟨haL, haU⟩ := abs_le.mp ha
  obtain ⟨hbL, hbU⟩ := abs_le.mp hb
  obtain ⟨c2i, iuv⟩ := abs_le.mp hab
  obtain ⟨xfE, xfF⟩ := abs_le.mp hxb
  obtain ⟨xfG, xfH⟩ := abs_le.mp hya
  obtain ⟨jR3, lTX⟩ := abs_le.mp mD
  apply abs_le.mpr
  constructor <;> nlinarith only [haL, haU, hbL, hbU, c2i, iuv,
    xfE, xfF, xfG, xfH, jR3, lTX, hc2, sq_nonneg c]
theorem pBC
    (A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ) {rho : ℝ} (cQ : rho ≤ 1 / 2)
    (hA : ‖A - asv 0‖ ≤ rho) {v : E₃} (hv : A v v = 1) :
    ‖v‖ ^ 2 ≤ 2 := by
  have he : |A v v - asv 0 v v| ≤ rho * ‖v‖ * ‖v‖ := by
    exact ((A - asv 0).le_opNorm₂ v v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
        (norm_nonneg v))
  rw [hv] at he
  have hlo := (abs_le.mp he).1
  have hbound := fTf v
  have hr := mul_le_mul_of_nonneg_right cQ (sq_nonneg ‖v‖)
  nlinarith only [hlo, hbound, hr]
theorem xfh
    (A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ)
    (T : Jh ℝ (fun _ : Fin 4 => E₃) ℝ)
    {rho tau : ℝ} (jD : 0 ≤ rho) (cQ : rho ≤ 1 / 2) (kB : 0 ≤ tau)
    (hA : ‖A - asv 0‖ ≤ rho)
    (hT : ∀ a : Fin 4 → Fin 3,
      |(T - dUu) (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j))| ≤ tau)
    (v w : E₃) (hvv : A v v = 1) (hww : A w w = 1) (hvw : A v w = 0) :
    -324 * tau ≤ T ![v, w, v, w] ∧
      |T ![v, w, v, w] -
        (1 - ahr v ^ 2 - ahr w ^ 2) / 2| ≤
          324 * tau + 12 * rho := by
  have hnv := pBC A cQ hA hvv
  have hnw := pBC A cQ hA hww
  have hprod : ‖v‖ * ‖w‖ ≤ 2 := by
    nlinarith only [hnv, hnw, sq_nonneg (‖v‖ - ‖w‖)]
  have he (u z : E₃) :
      |asv 0 u z - A u z| ≤ rho * ‖u‖ * ‖z‖ := by
    have h := ((A - asv 0).le_opNorm₂ u z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg u))
        (norm_nonneg z))
    simpa only [sub_apply, Real.norm_eq_abs, abs_sub_comm] using h
  have ha : |asv 0 v v - 1| ≤ 2 * rho := by
    have h := he v v
    rw [hvv] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hnv jD]
  have hb : |asv 0 w w - 1| ≤ 2 * rho := by
    have h := he w w
    rw [hww] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hnw jD]
  have hc : |asv 0 v w| ≤ 2 * rho := by
    have h := he v w
    rw [hvw, sub_zero] at h
    nlinarith only [h, mul_le_mul_of_nonneg_left hprod jD]
  have hm := xfD jD cQ ha hb hc
    ((lTW v).trans hnv)
    ((lTW w).trans hnw)
  rw [← xfC] at hm
  have hdiff : |T ![v, w, v, w] - dUu ![v, w, v, w]| ≤
      324 * tau := by
    have h := pBB (T - dUu)
      kB hT ![v, w, v, w]
    have h4 : ‖v‖ * ‖w‖ * ‖v‖ * ‖w‖ ≤ 4 := by
      nlinarith only [mul_le_mul hprod hprod
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Fin.prod_univ_four] at h
    change |T ![v, w, v, w] - dUu ![v, w, v, w]| ≤
      81 * tau * (‖v‖ * ‖w‖ * ‖v‖ * ‖w‖) at h
    nlinarith only [h, mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 81 * tau)]
  constructor
  · have h := (abs_le.mp hdiff).1
    linarith only [h, xfB v w]
  · calc
      _ ≤ |T ![v, w, v, w] - dUu ![v, w, v, w]| +
          |dUu ![v, w, v, w] -
            (1 - ahr v ^ 2 - ahr w ^ 2) / 2| :=
        abs_sub_le _ _ _
      _ ≤ _ := add_le_add hdiff hm
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
variable {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem b6y (N : d9 g) (z : amy)
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.cO z ∈ N.carrier := by
  let w : axX N.epsilon := (z.1, ⟨z.2, hz.2⟩)
  rw [← N.cO_eq w]
  exact (N.coordinate w).property
theorem bPV (N : d9 g) (z : amy)
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.dD (N.cO z) = z := by
  let w : axX N.epsilon := (z.1, ⟨z.2, hz.2⟩)
  rw [← N.cO_eq w]
  exact N.dD_left w
theorem bk7 (N : d9 g) {x : M} (hx : x ∈ N.carrier) :
    N.cO (N.dD x) = x := by
  have h := congrArg Subtype.val (N.dD_right x hx)
  rw [N.cO_eq] at h
  exact h
theorem cSZ (N : d9 g)
    {z : amy}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO z :=
  (N.acz z hz).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
theorem dEf (N : d9 g) {x : M} (hx : x ∈ N.carrier) :
    Qq (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ N.dD x :=
  (N.afX x hx).contMDiffAt (N.rO.mem_nhds hx)
theorem jOe (N : d9 g) (a b : ℝ) :
    N.region a b ⊆ N.carrier := fun _ hx => hx.1
theorem bXK (N : d9 g) (a b : ℝ) :
    IsOpen (N.region a b) := by
  change IsOpen (N.carrier ∩ (fun x => (N.dD x).2) ⁻¹' Set.Ioo a b)
  exact N.afX.continuousOn.snd.isOpen_inter_preimage
    N.rO isOpen_Ioo
theorem b2a (N : d9 g) {x : M} :
    x ∈ N.lK ↔ x ∈ N.carrier ∧ (N.dD x).2 = 0 := by
  constructor
  · intro hx
    have hmem := N.abQ hx
    rw [N.amF] at hx
    rcases hx with ⟨⟨theta, s⟩, hs, rfl⟩
    have hs0 : s = 0 := hs.2
    subst s
    refine ⟨hmem, ?_⟩
    rw [bPV N _ ⟨Set.mem_univ _, by
      constructor <;> linarith [inv_pos.mpr N.epsilon_pos]⟩]
  · rintro ⟨hx, hs⟩
    rw [N.amF]
    exact ⟨N.dD x, ⟨Set.mem_univ _, hs⟩, bk7 N hx⟩
theorem gGW (N : d9 g) {x : M} :
    x ∈ N.region (-N.epsilon⁻¹) 0 ∪ N.lK ↔
      x ∈ N.carrier ∧ (N.dD x).2 ≤ 0 := by
  rw [Set.mem_union, b2a]
  constructor
  · rintro (hx | hx)
    · exact ⟨hx.1, hx.2.2.le⟩
    · exact ⟨hx.1, hx.2.le⟩
  · rintro ⟨hx, hs⟩
    rcases hs.lt_or_eq with hs | hs
    · exact Or.inl ⟨hx, (N.aa3 x hx).2.1, hs⟩
    · exact Or.inr ⟨hx, hs⟩
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure pn7 (g₀ : k5) where
  constants : agd
  profile : gGM g₀ constants
  xeM : 100 * constants.q < constants.C₀
  operation : ∀ {M : Type u} [Qc M]
    [Qd (Qb ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qu M] [Jc M]
    [T2Space M] [T3Space M] [SecondCountableTopology M],
    ∀ {g : RiemannianMetric 3 M}
      (I : aPV constants g),
        Nonempty (aCQ g₀ I)
end PoincareMT
end
section
namespace PoincareMT.adY
noncomputable def at7 (r : ℝ) : cZ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![r, 0, 0]
noncomputable def ahs (i : Fin 3) : cZ :=
  EuclideanSpace.single i 1
def c2K : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, -1, 0; 0, 0, -1], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
    · rw [Matrix.det_fin_three]
      change (1 : ℝ) * (-1) * (-1) - 1 * 0 * 0 - 0 * 0 * (-1) +
        0 * 0 * 0 + 0 * 0 * 0 - 0 * (-1) * 0 = 1
      norm_num⟩
def dqs : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
    · rw [Matrix.det_fin_three]
      change (1 : ℝ) * 0 * 0 - 1 * (-1) * 1 - 0 * 0 * 0 +
        0 * (-1) * 0 + 0 * 0 * 1 - 0 * 0 * 0 = 1
      norm_num⟩
theorem pDo (r : ℝ) : aav c2K (at7 r) =
    at7 r := by
  ext i
  fin_cases i <;>
    simp [aav, c2K, at7, dotProduct,
      Fin.sum_univ_succ]
theorem pDp (r : ℝ) : aav dqs (at7 r) =
    at7 r := by
  ext i
  fin_cases i <;>
    simp [aav, dqs, at7, dotProduct,
      Fin.sum_univ_succ]
theorem pDq : aav c2K (ahs 0) =
    ahs 0 := by
  ext i
  fin_cases i <;>
    simp [aav, c2K, ahs, EuclideanSpace.single,
      dotProduct]
theorem xi3 : aav c2K (ahs 1) =
    -ahs 1 := by
  ext i
  fin_cases i <;>
    simp [aav, c2K, ahs, EuclideanSpace.single,
      dotProduct]
theorem xi4 : aav c2K (ahs 2) =
    -ahs 2 := by
  ext i
  fin_cases i <;>
    simp [aav, c2K, ahs, EuclideanSpace.single,
      dotProduct]
theorem pDr : aav dqs (ahs 1) =
    ahs 2 := by
  ext i
  fin_cases i <;>
    simp [aav, dqs, ahs, EuclideanSpace.single,
      dotProduct]
theorem xi5 : aav dqs (ahs 2) =
    -ahs 1 := by
  ext i
  fin_cases i <;>
    simp [aav, dqs, ahs, EuclideanSpace.single,
      dotProduct]
theorem gG1 (g₀ : k5) (r : ℝ) :
    g₀.metric.inner (at7 r) (ahs 0) (ahs 1) = 0 := by
  have h := g₀.apb c2K (at7 r) (ahs 0) (ahs 1)
  simp only [cJG] at h
  change g₀.metric.inner (aav c2K (at7 r))
      (aav c2K (ahs 0))
      (aav c2K (ahs 1)) = _ at h
  rw [pDo, pDq, xi3] at h
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ :=
    g₀.metric.inner (at7 r)
  change B (ahs 0) (-ahs 1) = B (ahs 0) (ahs 1) at h
  rw [map_neg] at h
  change B (ahs 0) (ahs 1) = 0
  linarith
theorem xi6 (g₀ : k5) (r : ℝ) :
    g₀.metric.inner (at7 r) (ahs 0) (ahs 2) = 0 := by
  have h := g₀.apb c2K (at7 r) (ahs 0) (ahs 2)
  simp only [cJG] at h
  change g₀.metric.inner (aav c2K (at7 r))
      (aav c2K (ahs 0))
      (aav c2K (ahs 2)) = _ at h
  rw [pDo, pDq, xi4] at h
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ :=
    g₀.metric.inner (at7 r)
  change B (ahs 0) (-ahs 2) = B (ahs 0) (ahs 2) at h
  rw [map_neg] at h
  change B (ahs 0) (ahs 2) = 0
  linarith
theorem jSu (g₀ : k5) (r : ℝ) :
    g₀.metric.inner (at7 r) (ahs 1) (ahs 2) = 0 := by
  have h := g₀.apb dqs (at7 r) (ahs 1) (ahs 2)
  simp only [cJG] at h
  change g₀.metric.inner (aav dqs (at7 r))
      (aav dqs (ahs 1))
      (aav dqs (ahs 2)) = _ at h
  rw [pDp, pDr, xi5] at h
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ :=
    g₀.metric.inner (at7 r)
  change B (ahs 2) (-ahs 1) = B (ahs 1) (ahs 2) at h
  rw [map_neg] at h
  have hsymm : B (ahs 2) (ahs 1) = B (ahs 1) (ahs 2) :=
    g₀.metric.symm _ _ _
  rw [hsymm] at h
  change B (ahs 1) (ahs 2) = 0
  linarith
theorem jSt (g₀ : k5) (r : ℝ) :
    g₀.metric.inner (at7 r) (ahs 1) (ahs 1) =
      g₀.metric.inner (at7 r) (ahs 2) (ahs 2) := by
  have h := g₀.apb dqs (at7 r) (ahs 1) (ahs 1)
  simp only [cJG] at h
  change g₀.metric.inner (aav dqs (at7 r))
      (aav dqs (ahs 1))
      (aav dqs (ahs 1)) = _ at h
  rw [pDp, pDr] at h
  exact h.symm
end PoincareMT.adY
end
section
open Set
open scoped Manifold ContDiff
universe u v w
namespace PoincareMT.M32
theorem xUj
    {M : Type u} {L : Type v} {X : Type w}
    [Qc M] [Qc L] [Qc X]
    [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qu M] [Jc M] [T2Space M] [T3Space M] [T2Space L]
    {gM : RiemannianMetric 3 M} (C : nJ gM)
    (E : Ql L M) (hC : C.carrier ⊆ E.target)
    (dQ : (X × ℝ) ≃ₜ L) (H : X → ℝ) (hH : Continuous H)
    (fq : ∀ y ∈ C.aa4,
      (dQ.symm (E.symm y)).2 = H ((dQ.symm (E.symm y)).1)) : False := by
  have lP : C.vQ ⊆ E.target := by
    intro y hy
    rw [C.al8] at hy
    exact hC hy.1
  obtain ⟨hcompact, _, hint, cW⟩ :=
    xUk E C.aCB lP
  have hnonempty : (interior (E.symm '' C.vQ)).Nonempty := by
    rw [hint, ← C.ar6]
    exact C.aA1.image E.symm
  let e : (univ : Set L) ≃ₜ X × ℝ := (Homeomorph.Set.univ L).trans dQ.symm
  apply xUl isOpen_univ (subset_univ _)
    e H hH hnonempty ?_ hcompact
  rintro z ⟨y, hy, rfl⟩
  change (dQ.symm y.val).2 = H ((dQ.symm y.val).1)
  change y.val ∈ frontier (E.symm '' C.vQ) at hy
  rw [cW, C.aFw] at hy
  obtain ⟨a, ha, hea⟩ := hy
  rw [← hea]
  exact fq a ha
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem l3g
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ)
    (hzero : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0)
    (x : G.limit.carrier.carrier) :
    (G.embedding k).aaF 0 hzero x =
      (⟨(S.base (G.subsequence k)).1, aYe G k x⟩ :
        (S.flow (G.subsequence k)).point) := by
  have hcast {F : uO.{u}} {C : Type u}
      [Qc C] {a b : ℝ}
      (e : Ql C (F.slice a).carrier) (h : a = b) (z : C) :
      (⟨a, e z⟩ : F.point) = ⟨b, (h ▸ e) z⟩ := by
    cases h
    rfl
  let e : Ql G.limit.rS.carrier
      ((S.flow (G.subsequence k)).slice
        ((S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k))).carrier := {
    toFun := (G.embedding k).forward 0 hzero
    invFun := (G.embedding k).inverse 0 hzero
    source := G.exhaustion.space k
    target := (G.embedding k).forward 0 hzero '' G.exhaustion.space k
    map_source' := fun z hz => mem_image_of_mem _ hz
    map_target' := by
      rintro z ⟨y, hy, rfl⟩
      rw [(G.embedding k).tA 0 hzero hy]
      exact hy
    left_inv' := (G.embedding k).tA 0 hzero
    right_inv' := (G.embedding k).z7 0 hzero
    open_source := G.exhaustion.ak0 k
    open_target := dU5 (G.embedding k)
      (G.exhaustion.ak0 k) 0 hzero
    continuousOn_toFun := ((G.embedding k).aa6 0 hzero).continuousOn
    continuousOn_invFun := ((G.embedding k).yF 0 hzero).continuousOn }
  exact hcast e (by simp) x
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M32
variable {M : Type u} [Qc M]
  [Qd (Qb ℝ (Fin 3)) M]
theorem xSQ {U S₀ S₁ : Set M}
    (h : at2 U S₀ S₁) :
    ∃ F : ℝ × aZ → M,
      Qs (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ F ∧
      (∀ t : ℝ, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => F (t, q))) ∧
      (∀ t : ℝ, range (fun q => F (t, q)) ⊆ U) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ q, F (t, q) = F (0, q)) ∧
      (∀ t : ℝ, 1 ≤ t → ∀ q, F (t, q) = F (1, q)) ∧
      range (fun q => F (0, q)) = S₀ ∧ range (fun q => F (1, q)) = S₁ := by
  obtain ⟨H, hH, aQ8, hzero, hone⟩ := h
  let F : ℝ × aZ → M := fun z => H (Real.smoothTransition z.1, z.2)
  have htime (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨F, ?_, (fun t => (aQ8 _ (htime t)).1),
    (fun t => (aQ8 _ (htime t)).2), ?_, ?_, ?_, ?_⟩
  · exact hH.comp_contMDiff
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      (fun z => ⟨htime z.1, mem_univ _⟩)
  · intro t ht q
    simp only [F, Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero]
  · intro t ht q
    simp only [F, Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]
  · simpa only [F, Real.smoothTransition.zero] using hzero
  · simpa only [F, Real.smoothTransition.one] using hone
end PoincareMT.M32
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
private theorem xSW
    {P Y : Type*} [Qc P] [CompactSpace P]
    [Qc Y] [T2Space Y] {F : ℝ × P → Y}
    (hF : Continuous F) (hinj : ∀ t, Function.Injective (fun q => F (t, q))) :
    Topology.IsClosedEmbedding (fun z : ℝ × P => (z.1, F z)) := by
  apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_fst.prodMk hF)
  · rintro ⟨t, q⟩ ⟨s, r⟩ he
    have hts : t = s := congrArg Prod.fst he
    subst s
    exact Prod.ext rfl (hinj t (congrArg Prod.snd he))
  · intro C hC
    let D : Set ((ℝ × Y) × P) :=
      {z | (z.1.1, z.2) ∈ C ∧ F (z.1.1, z.2) = z.1.2}
    have hD : IsClosed D :=
      (hC.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        (isClosed_eq (hF.comp (continuous_fst.fst.prodMk continuous_snd))
          continuous_fst.snd)
    have himage : Prod.fst '' D = (fun z : ℝ × P => (z.1, F z)) '' C := by
      ext z
      constructor
      · rintro ⟨⟨z, q⟩, ⟨hz, he⟩, rfl⟩
        exact ⟨(z.1, q), hz, Prod.ext rfl he⟩
      · rintro ⟨⟨t, q⟩, hq, rfl⟩
        exact ⟨((t, F (t, q)), q), ⟨hq, rfl⟩, rfl⟩
    rw [← himage]
    exact isClosedMap_fst_of_compactSpace D hD
private theorem kFM
    {E : Type*} [Qg E] [Qi ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : Qo ℝ ∞ f U) {p : E} (hp : p ∈ U)
    (hbij : Function.Bijective (fderiv ℝ f p)) :
    ∃ Q : Ql E E,
      p ∈ Q.source ∧ Q.source ⊆ U ∧ (Q : E → E) = f ∧
      Qo ℝ ∞ Q Q.source ∧ Qo ℝ ∞ Q.symm Q.target := by
  have hfp := hf.contDiffAt (hU.mem_nhds hp)
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ f p)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hd : Ji f A.toContinuousLinearMap p :=
    (hfp.differentiableAt (by simp)).hasFDerivAt
  have hu : ∀ᶠ z in 𝓝 p, IsUnit (fderiv ℝ f z) :=
    (hfp.continuousAt_fderiv (by simp)).eventually
      (Units.isOpen.mem_nhds (ContinuousLinearMap.isUnit_iff_bijective.mpr hbij))
  obtain ⟨W, hWU, hW, hpW⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hp) hu)
  let Q := (hfp.toOpenPartialHomeomorph f hd (by simp)).restr W
  have hQf : (Q : E → E) = f := rfl
  have hQW : Q.source ⊆ W := fun _ hz => interior_subset hz.2
  refine ⟨Q, ?_, fun z hz => (hWU (hQW hz)).1, hQf, ?_, ?_⟩
  · exact ⟨hfp.mem_toOpenPartialHomeomorph_source hd (by simp),
      by simpa only [hW.interior_eq] using hpW⟩
  · exact hf.mono (fun z hz => (hWU (hQW hz)).1)
  · intro y hy
    have hz := hQW (Q.symm.map_source hy)
    have hF := hf.contDiffAt (hU.mem_nhds (hWU hz).1)
    have hb := ContinuousLinearMap.isUnit_iff_bijective.mp (hWU hz).2
    let B := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (Q.symm y))
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
    have hDF : Ji Q B.toContinuousLinearMap (Q.symm y) :=
      (hF.differentiableAt (by simp)).hasFDerivAt
    exact (Q.contDiffAt_symm hy hDF hF).contDiffWithinAt
private theorem kFN
    {E : Type*} [Qg E] [Qi ℝ E] [CompleteSpace E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {f : ℝ × E → E}
    (hf : Qo ℝ ∞ f U) {s : ℝ} {p : E} (hp : (s, p) ∈ U)
    (hi : ∀ᶠ y in 𝓝 p, f (s, y) = y) :
    ∃ Q : Ql (ℝ × E) (ℝ × E),
      (s, p) ∈ Q.source ∧ Q.source ⊆ U ∧
      (Q : ℝ × E → ℝ × E) = (fun z => (z.1, f z)) ∧
      Qo ℝ ∞ Q Q.source ∧ Qo ℝ ∞ Q.symm Q.target := by
  let F : ℝ × E → ℝ × E := fun z => (z.1, f z)
  have hF : Qo ℝ ∞ F U := contDiff_fst.contDiffOn.prodMk hf
  have hFd := (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  let A := fderiv ℝ F (s, p)
  have hfst (z : ℝ × E) : (A z).1 = z.1 := by
    have h := hFd.hasFDerivAt.fst.unique (hasFDerivAt_fst (p := (s, p)))
    exact congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L z) h
  have aJ1 (v : E) : A (0, v) = (0, v) := by
    have hin : Ji (fun y : E => (s, y))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) p :=
      (hasFDerivAt_const s p).prodMk (hasFDerivAt_id p)
    have heq : (fun y => F (s, y)) =ᶠ[𝓝 p] (fun y => (s, y)) :=
      hi.mono (fun y hy => Prod.ext rfl hy)
    have h := (hFd.hasFDerivAt.comp p hin).unique
      (hin.congr_of_eventuallyEq heq)
    exact congrArg (fun L : E →L[ℝ] (ℝ × E) => L v) h
  have hshape (r : ℝ) (v : E) : A (r, v) = (r, (A (r, 0)).2 + v) := by
    have hz : (r, v) = (r, 0) + (0, v) := by simp
    rw [hz, map_add, aJ1]
    exact Prod.ext (by simpa using hfst (r, 0)) rfl
  have hbij : Function.Bijective A := by
    constructor
    · rintro ⟨r, v⟩ ⟨t, w⟩ he
      have hrt : r = t := by simpa only [hfst] using congrArg Prod.fst he
      subst t
      rw [hshape r v, hshape r w] at he
      exact Prod.ext rfl (add_left_cancel (congrArg Prod.snd he))
    · rintro ⟨r, v⟩
      exact ⟨(r, v - (A (r, 0)).2), by rw [hshape]; simp⟩
  exact kFM hU hF hp hbij
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qb ℝ (Fin 3)) M]
theorem xSS
    {F : ℝ × aZ → M}
    (hF : Qs (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ F)
    (aQ8 : ∀ t, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => F (t, q)))
    {U : Set M} (hU : IsOpen U) (hFU : ∀ t, range (fun q => F (t, q)) ⊆ U)
    (s : ℝ) (q₀ : aZ) :
    ∃ (W : Set (ℝ × M)) (r : ℝ × M → aZ),
      IsOpen W ∧ (s, F (s, q₀)) ∈ W ∧ W ⊆ univ ×ˢ U ∧
      Qf (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 2) ∞ r W ∧
      ∀ t q, (t, F (t, q)) ∈ W → r (t, F (t, q)) = q := by
  let h := (aQ8 s).isImmersion.isImmersionAt q₀
  let a := h.domChart
  let b := h.codChart
  let L := h.equiv
  let E := Qb ℝ (Fin 3)
  have hai : Qf (𝓡 2) (𝓡 2) ∞ a.symm a.target :=
    contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
  have hb : Qf (𝓡 3) (𝓡 3) ∞ b b.source :=
    contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hq₀ : q₀ ∈ a.source := h.mem_domChart_source
  have pPA : F (s, q₀) ∈ b.source := h.mem_codChart_source
  have lC (z : Qb ℝ (Fin 2)) (hz : z ∈ a.target) :
      b (F (s, a.symm z)) = L (z, 0) := by
    exact h.writtenInCharts (by simpa using hz)
  let y₀ : E := b (F (s, q₀))
  have hy₀ : y₀ = L (a q₀, 0) := by
    simpa only [a.left_inv hq₀] using lC (a q₀) (a.map_source hq₀)
  let D₀ : Set (ℝ × E) := {z | (L.symm z.2).1 ∈ a.target}
  let κ : ℝ × E → ℝ × aZ := fun z => (z.1, a.symm (L.symm z.2).1)
  have r8 : ContDiff ℝ ∞ (fun z : ℝ × E => (L.symm z.2).1) :=
    (L.symm.contDiff.comp contDiff_snd).fst
  have hD₀ : IsOpen D₀ := a.open_target.preimage r8.continuous
  have hκ : Qf 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ κ D₀ := by
    exact contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hai.comp r8.contMDiff.contMDiffOn (fun z hz => hz))
  have hFK : Qf 𝓘(ℝ, ℝ × E) (𝓡 3) ∞ (F ∘ κ) D₀ :=
    hF.comp_contMDiffOn hκ
  let D := D₀ ∩ (F ∘ κ) ⁻¹' b.source
  have hD : IsOpen D := hFK.continuousOn.isOpen_inter_preimage hD₀ b.open_source
  let φ : ℝ × E → E := fun z => b (F (κ z)) + L (0, (L.symm z.2).2)
  have hφ : Qo ℝ ∞ φ D := by
    apply ((hb.comp (hFK.mono inter_subset_left) (fun z hz => hz.2)).contDiffOn).add
    exact (L.contDiff.comp
      (contDiff_const.prodMk (L.symm.contDiff.comp contDiff_snd).snd)).contDiffOn
  have hsD : (s, y₀) ∈ D := by
    constructor
    · change (L.symm y₀).1 ∈ a.target
      rw [hy₀, L.symm_apply_apply]
      exact a.map_source hq₀
    · change F (s, a.symm (L.symm y₀).1) ∈ b.source
      rw [hy₀, L.symm_apply_apply, a.left_inv hq₀]
      exact pPA
  have hi : ∀ᶠ y in 𝓝 y₀, φ (s, y) = y := by
    have iJ : ∀ᶠ y in 𝓝 y₀, (s, y) ∈ D :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hD.mem_nhds hsD)
    filter_upwards [iJ] with y hy
    change b (F (s, a.symm (L.symm y).1)) + L (0, (L.symm y).2) = y
    rw [lC _ hy.1, ← map_add]
    simpa only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] using L.apply_symm_apply y
  obtain ⟨Q, hsQ, hQD, hQφ, _, hQi⟩ :=
    kFN hD hφ hsD hi
  have xSX : (s, y₀) ∈ Q.target := by
    simpa only [hQφ, hi.self_of_nhds] using Q.map_source hsQ
  let j : ℝ × aZ → ℝ × M := fun z => (z.1, F z)
  have hj : Topology.IsClosedEmbedding j :=
    xSW hF.continuous (fun t => (aQ8 t).isEmbedding.injective)
  let η : ℝ × aZ → ℝ × E := fun z => (z.1, L (a z.2, 0))
  let A : Set (ℝ × aZ) := univ ×ˢ a.source
  have hA : IsOpen A := isOpen_univ.prod a.open_source
  have hη : Qn η A :=
    continuous_fst.continuousOn.prodMk
      (L.continuous.comp_continuousOn
        ((a.continuousOn.comp continuous_snd.continuousOn (fun z hz => hz.2)).prodMk
          continuous_const.continuousOn))
  let O := A ∩ η ⁻¹' Q.source
  have hO : IsOpen O := hη.isOpen_inter_preimage hA Q.open_source
  have hsO : (s, q₀) ∈ O := by
    refine ⟨⟨mem_univ _, hq₀⟩, ?_⟩
    change (s, L (a q₀, 0)) ∈ Q.source
    rwa [← hy₀]
  have htrace (z : ℝ × aZ) (hz : z ∈ O) :
      Q (η z) = (z.1, b (F z)) := by
    rw [hQφ]
    change (z.1, b (F (z.1, a.symm (L.symm (L (a z.2, 0))).1)) +
      L (0, (L.symm (L (a z.2, 0))).2)) = (z.1, b (F z))
    simp only [L.symm_apply_apply, a.left_inv hz.1.2, Prod.mk.eta]
    change (z.1, b (F z) + L 0) = (z.1, b (F z))
    rw [map_zero, add_zero]
  let W₀ : Set (ℝ × M) := (j '' Oᶜ)ᶜ
  have hW₀ : IsOpen W₀ := (hj.isClosedMap _ hO.isClosed_compl).isOpen_compl
  have jVN : j (s, q₀) ∈ W₀ := by
    rintro ⟨z, hz, he⟩
    exact hz (hj.injective he ▸ hsO)
  let C : Set (ℝ × M) := univ ×ˢ b.source
  let χ : ℝ × M → ℝ × E := fun z => (z.1, b z.2)
  have hC : IsOpen C := isOpen_univ.prod b.open_source
  have hχ : Qf (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E) ∞ χ C :=
    contMDiff_fst.contMDiffOn.prodMk_space
      (hb.comp contMDiff_snd.contMDiffOn (fun z hz => hz.2))
  let W := W₀ ∩ (univ ×ˢ U) ∩ (C ∩ χ ⁻¹' Q.target)
  have hW : IsOpen W :=
    (hW₀.inter (isOpen_univ.prod hU)).inter
      (hχ.continuousOn.isOpen_inter_preimage hC Q.open_target)
  let r : ℝ × M → aZ := fun z => a.symm (L.symm (Q.symm (χ z)).2).1
  have hvalue (z : ℝ × M) (hz : z ∈ W) :
      (L.symm (Q.symm (χ z)).2).1 ∈ a.target :=
    (hQD (Q.symm.map_source hz.2.2)).1
  have hrec : Qo ℝ ∞
      (fun z : ℝ × E => (L.symm (Q.symm z).2).1) Q.target :=
    (L.symm.contDiff.comp_contDiffOn hQi.snd).fst
  refine ⟨W, r, hW, ?_, fun z hz => hz.1.2, ?_, ?_⟩
  · exact ⟨⟨jVN, ⟨mem_univ _, hFU s ⟨q₀, rfl⟩⟩⟩,
      ⟨⟨mem_univ _, pPA⟩, xSX⟩⟩
  · exact hai.comp
      (hrec.contMDiffOn.comp (hχ.mono (fun z (hz : z ∈ W) => hz.2.1))
        (fun z hz => hz.2.2)) hvalue
  · intro t q hz
    have htq : (t, q) ∈ O := by
      by_contra hn
      exact hz.1.1 ⟨(t, q), hn, rfl⟩
    have hleft : Q.symm (χ (t, F (t, q))) = η (t, q) := by
      change Q.symm (t, b (F (t, q))) = η (t, q)
      rw [← htrace (t, q) htq]
      exact Q.left_inv htq.2
    change a.symm (L.symm (Q.symm (χ (t, F (t, q)))).2).1 = q
    rw [hleft]
    change a.symm (L.symm (L (a q, 0))).1 = q
    rw [L.symm_apply_apply]
    exact a.left_inv htq.1.2
end PoincareMT.M32
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M32
theorem l3Z {X Y : Type u}
    [Qc X] [Qc Y] (e : X ≃ₜ Y) (y : Y) :
    e ⁻¹' connectedComponent y = connectedComponent (e.symm y) := by
  simpa only [connectedComponentIn_univ, e.image_symm, preimage_univ] using
    e.symm.image_connectedComponentIn (s := univ) (x := y) (mem_univ y)
variable {M N : Type u}
  [Qc M] [Qd (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qu M] [Jc M]
  [Qc N] [Qd (Qb ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ N] [T3Space N] [Qu N] [Jc N]
  (e : Jj (𝓡 3) (𝓡 3) M N ∞)
noncomputable def xXP {kind : bkU}
    {p : akp} {U : Set N} (K : aRl kind p U) :
    aRl kind p (e ⁻¹' U) where
  model := K.model
  az6 := K.az6
  aEV := K.aEV
  aKT := K.aKT
  aXi := K.aXi
  aZO := K.aZO
  forward := K.forward ∘ e
  inverse := e.symm ∘ K.inverse
  auh := fun y => by simpa using K.auh y
  tA := fun x hx => by
    dsimp only [Function.comp_apply]
    rw [K.tA (e x) hx, e.symm_apply_apply]
  z7 := fun y => by
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply, K.z7]
  aa6 := by
    let := K.az6
    let := K.aEV
    exact K.aa6.comp e.contMDiff.contMDiffOn (fun _ hx => hx)
  yF := by
    let := K.az6
    let := K.aEV
    exact e.symm.contMDiff.comp_contMDiffOn K.yF
noncomputable def xXQ {kind : bay}
    {U : Set N} (K : bvX kind U) :
    bvX kind (e ⁻¹' U) where
  model := K.model
  az6 := K.az6
  aEV := K.aEV
  aKT := K.aKT
  aXi := K.aXi
  aZO := K.aZO
  forward := e.symm ∘ K.forward
  inverse := K.inverse ∘ e
  cBp := fun y => by simpa using K.cBp y
  tA := fun x hx => by
    dsimp only [Function.comp_apply]
    rw [K.tA (e x) hx, e.symm_apply_apply]
  z7 := fun y => by
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply, K.z7]
  aa6 := by
    let := K.az6
    let := K.aEV
    exact e.symm.contMDiff.comp K.aa6
  yF := by
    let := K.az6
    let := K.aEV
    exact K.yF.comp e.contMDiff.contMDiffOn (fun _ hx => hx)
noncomputable def pRh {kind : bay}
    {U : Set N} (K : aDp kind U) :
    aDp kind (e ⁻¹' U) where
  model := K.model
  homeomorph := by
    letI := K.model.bXs
    exact (e.toHomeomorph.sets rfl).trans K.homeomorph
  connected := e.toHomeomorph.isConnected_preimage.mpr K.connected
  compact := e.toHomeomorph.isCompact_preimage.mpr K.compact
  component := by
    obtain ⟨x, hx⟩ := K.component
    exact ⟨e.symm x, by rw [hx]; exact l3Z e.toHomeomorph x⟩
  bI9 := xXQ e K.bI9
  dS0 := by
    obtain ⟨f, hf⟩ := K.dS0
    exact ⟨f, fun x => hf ⟨e x, x.property⟩⟩
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
def bf3 (s : ℝ) (z : amy) : amy :=
  (z.1, s - z.2)
theorem lQA (s : ℝ) :
    Qs ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (bf3 s) :=
  contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
set_option backward.isDefEq.respectTransparency false in
theorem w0E (s : ℝ) (z : amy)
    (v : Qa ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (bf3 s) z v = (v.1, -v.2) := by
  have hs : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : amy => s - q.2) z :=
    mdifferentiableAt_const.sub mdifferentiableAt_snd
  have hd : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : amy => s - q.2) z =
        -mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd z := by
    change mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((fun _ : amy => s) - Prod.snd) z =
        -mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) Prod.snd z
    rw [mvfderiv_sub mdifferentiableAt_const mdifferentiableAt_snd,
      mvfderiv_const, zero_sub]
  erw [bf3, mfderiv_prodMk mdifferentiableAt_fst hs,
    hd, mfderiv_fst, mfderiv_snd]
  rfl
theorem w0F (s t : ℝ) (z : amy)
    (v w : Qa ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    cST t (bf3 s z) (v.1, -v.2) (w.1, -w.2) =
      cST t z v w := by
  unfold cST bf3
  dsimp only
  rw [neg_mul_neg]
variable {g : RiemannianMetric 3 cZ}
def cB3 (e : ahQ g) (s : ℝ)
    (x : cZ) : cZ :=
  e.coordinate (bf3 s (e.inverse x))
theorem fV3 (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 ≤ z.2) :
    cB3 e s (e.coordinate z) = e.coordinate (z.1, s - z.2) := by
  rw [cB3, e.aZ1 ⟨mem_univ _, hz⟩]
  rfl
theorem w0z (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 ≤ z.2) (hsz : 0 ≤ s - z.2) :
    cB3 e s (cB3 e s (e.coordinate z)) = e.coordinate z := by
  rw [fV3 e s hz, fV3 e s hsz]
  simp
theorem w0A (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 < z.2) (hsz : 0 < s - z.2) :
    Qq (𝓡 3) (𝓡 3) ∞ (cB3 e s) (e.coordinate z) := by
  have hleft : e.inverse (e.coordinate z) = z :=
    e.aZ1 ⟨mem_univ _, hz.le⟩
  have hc : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e.coordinate
      (bf3 s (e.inverse (e.coordinate z))) := by
    rw [hleft]
    exact dp6 e hsz
  have ht : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (bf3 s) (e.inverse (e.coordinate z)) :=
    (lQA s).contMDiffAt
  exact hc.comp (e.coordinate z) (ht.comp (e.coordinate z) (fVO e hz))
set_option backward.isDefEq.respectTransparency false in
theorem pw0 (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 < z.2) (hsz : 0 < s - z.2)
    (u : Qa (𝓡 3) (e.coordinate z)) :
    let v := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u
    mfderiv (𝓡 3) (𝓡 3) (cB3 e s) (e.coordinate z) u =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate (z.1, s - z.2) (v.1, -v.2) := by
  dsimp only
  have hleft : e.inverse (e.coordinate z) = z :=
    e.aZ1 ⟨mem_univ _, hz.le⟩
  have hi := (fVO e hz).mdifferentiableAt (by simp)
  have hs := (lQA s).mdifferentiable (by simp)
  have hc : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate
      (bf3 s (e.inverse (e.coordinate z))) := by
    rw [hleft]
    exact (dp6 e hsz).mdifferentiableAt (by simp)
  change mfderiv (𝓡 3) (𝓡 3)
    (e.coordinate ∘ (bf3 s ∘ e.inverse)) (e.coordinate z) u = _
  have ht : Qh (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (bf3 s ∘ e.inverse) (e.coordinate z) :=
    (hs (e.inverse (e.coordinate z))).comp (e.coordinate z) hi
  erw [mfderiv_comp (e.coordinate z) hc ht,
    mfderiv_comp (e.coordinate z) (hs (e.inverse (e.coordinate z))) hi]
  change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate
    (bf3 s (e.inverse (e.coordinate z)))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (bf3 s) (e.inverse (e.coordinate z))
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u)) = _
  erw [w0E]
  congr 2
  exact congrArg (bf3 s) hleft
set_option backward.isDefEq.respectTransparency false in
theorem w0G (e : ahQ g) (s : ℝ)
    {z : amy} (hz : 0 < z.2) (hsz : 0 < s - z.2)
    (u v : Qa (𝓡 3) (e.coordinate z)) :
    g.inner (e.coordinate z) u v =
      g.inner (cB3 e s (e.coordinate z))
        (mfderiv (𝓡 3) (𝓡 3) (cB3 e s) (e.coordinate z) u)
        (mfderiv (𝓡 3) (𝓡 3) (cB3 e s) (e.coordinate z) v) := by
  erw [fV3 e s hz.le,
    pw0 e s hz hsz, pw0 e s hz hsz,
    e.amg _ hsz.le, pw1 e hz]
  exact (w0F s 0 z _ _).symm
end PoincareMT.nD
end
section
open scoped Manifold ContDiff Bundle Topology
open Set Filter
namespace PoincareMT.nD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wZM {ι : Type*} (T : ι → ℝ)
    (F : (i : ι) → bY n M (Ico 0 (T i))) (i0 : ι)
    (lV : ∀ i j : ι, EqOn (F i).metric (F j).metric
      (Ico 0 (T i) ∩ Ico 0 (T j)))
    {S : ℝ} (hS : 0 < S) (hcover : ∀ t ∈ Ico 0 S, ∃ i : ι, t ∈ Ico 0 (T i)) :
    ∃ G : bY n M (Ico 0 S), ∀ i : ι,
      EqOn G.metric (F i).metric (Ico 0 S ∩ Ico 0 (T i)) := by
  classical
  let index : ℝ → ι := fun t => if h : ∃ i : ι, t ∈ Ico 0 (T i) then h.choose else i0
  have hindex {t : ℝ} (ht : t ∈ Ico 0 S) : t ∈ Ico 0 (T (index t)) := by
    dsimp [index]
    rw [dif_pos (hcover t ht)]
    exact (hcover t ht).choose_spec
  let g : ℝ → RiemannianMetric n M := fun t => (F (index t)).metric t
  let D : (t : ℝ) → aO (g t) := fun t => (F (index t)).connection t
  have hmatch (i : ι) : EqOn g (F i).metric (Ico 0 S ∩ Ico 0 (T i)) := by
    intro t ht
    exact lV (index t) i ⟨hindex ht.1, ht.2⟩
  have hne : (Ico 0 S).Nontrivial := by
    refine ⟨0, ⟨le_rfl, hS⟩, S / 2, ⟨by linarith, by linarith⟩, ?_⟩
    linarith
  have hloc : ∀ t ∈ Ico 0 S, ∃ K : Set ℝ, ∃ G : bY n M K,
      t ∈ K ∧ K ∈ 𝓝[Ico 0 S] t ∧ g =ᶠ[𝓝[Ico 0 S] t] G.metric := by
    intro t ht
    obtain ⟨i, hi⟩ := hcover t ht
    have hK : Ico 0 (T i) ∈ 𝓝[Ico 0 S] t := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hi.2)] with s hs hs'
      exact ⟨hs.1, hs'⟩
    refine ⟨Ico 0 (T i), F i, hi, hK, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hK] with s hs hsK
    exact hmatch i ⟨hs, hsK⟩
  exact ⟨ptl (Ico 0 S) g D ordConnected_Ico hne hloc, hmatch⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators Bundle
namespace PoincareMT.RiemannianMetric
theorem ptB
    {n k : ℕ} {M : Type*} [Qc M]
    [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (T : r6 n M k)
    (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qa (𝓡 n) x))
    (hT : ∃ A : Jh ℝ (fun _ : Fin k => Qa (𝓡 n) x) ℝ,
      ∀ v, T x v = A v) :
    cqX (Matrix.of (fun i j => g.inner x (b i) (b j)))
      (fun I : Fin k → ι => T x (fun j => b (I j))) = g.acp T x := by
  let : Bundle.RiemannianBundle (Qa (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hT
  have h := ocW A b (g.orthonormalBasis x)
  unfold acp
  simp_rw [hA]
  exact h
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (laplacian_nonpos_of_isLocalMax)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (lhS)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (cf3)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (cmH)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety (homothety_volume_image)
end PoincareMT.M13
end
